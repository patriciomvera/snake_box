import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s34075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 999903581552459926) (lf 123157382692916) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548467) (lf 1080969471202017344) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 9076861010750892507148) (lf 8389369933) (lf 8389369933))) (node (node (lf 13490135177) (lf 3244337) (lf 13490135177) (lf 13490135177)) (node (lf 1044931881714614408) (lf 7822131139562495524888) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14295834757) (lf 738675560569667598) (lf 14295834757) (lf 14295834757)) (node (lf 7852564517) (lf 7969732112650693017622) (lf 7852564517) (lf 7852564517))) (node (node (lf 46731190542357) (lf 3195235) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 7379508363183486566428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747535) (lf 1044931880975925296) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590573) (lf 7969930278730879074340) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143619751945) (lf 112160387203096) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424645268) (lf 1080958476085739564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917878962176150) (lf 7674674271766769500168) (lf 999917878962176150) (lf 999917878962176150)) (lf 139104664330421))) (node (node (node (lf 1335443) (lf 3457291) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 117660629778496) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 8855446071655795523656) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 7969732108252646506510) (lf 6510338079) (lf 6510338079))) (node (node (lf 42334217805837) (lf 3391803) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350181) (lf 6715425574329711493144) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 1044920335634071572) (lf 5973352521) (lf 5973352521)) (node (lf 7449927719) (lf 1044925280483049504) (lf 7449927719) (lf 7449927719))) (node (node (lf 6641530511650192507012) (lf 3375485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849709) (lf 1080949679992717340) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396644407632502292552) (lf 1107999867945271376) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040911023) (lf 9076861030542101807152) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094462601) (lf 116558702215196) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 9297978763947629002798) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 5460875833932270125068) (lf 5973385289) (lf 5973385289)) (lf 7986913385))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 138552156323916) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 85221278220296) (lf 4362592311) (lf 4362592311)) (node (lf 6510223393) (lf 828743699054985236) (lf 6510223393) (lf 6510223393))) (node (node (lf 918828892453707908) (lf 3359055) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577741) (lf 7896071238244798824472) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668971721) (lf 101163324604448) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145161) (lf 1062963868517138464) (lf 16175145161) (lf 16175145161))) (node (node (lf 87421443301523) (lf 13691543628) (lf 87421443301523) (lf 87421443301523)) (node (lf 16308936883) (lf 819741998834958366) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 5239505895649074839560) (lf 14430150867) (lf 14430150867)) (node (lf 7583965233) (lf 9003056057440805912656) (lf 7583965233) (lf 7583965233))) (node (node (lf 1286299) (lf 131951999451166) (lf 1286299) (lf 1286299)) (node (lf 9076653868811560468630) (lf 9297978767246163886132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905638552) (lf 747674506507845644) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 860217))) (node (node (node (lf 11208302727) (lf 3227941) (lf 11208302727) (lf 11208302727)) (node (lf 11879637129) (lf 5829873772398985314328) (lf 11879637129) (lf 11879637129)) (node (lf 1581121) (lf 738675560435449868) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 8707908119275567382548) (lf 1925349) (lf 1925349))) (node (node (lf 95668115988614) (lf 3539287) (lf 95668115988614) (lf 95668115988614)) (node (lf 61026184060943) (lf 8855446045267516456984) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 1062939682415673380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 7674593222366639472676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6715326495144419672198) (lf 1008911880586788928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593337364) (lf 6641611587432091074604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832803989) (lf 6789068426640514777096) (lf 14832803989) (lf 14832803989)) (lf 16577896691)) (node (node (lf 846763051944411276) (lf 105564793733166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526455) (lf 864791189248278582) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 8560036924712169029644) (lf 1810635) (lf 1810635)) (lf 16510730462)))) (node (node (node (node (lf 90119) (lf 3293443) (lf 90119) (lf 90119)) (node (lf 53328528793629) (lf 109963377180726) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564843) (lf 9298113881832055013440) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 6051207674188580175886) (lf 15101305037) (lf 15101305037))) (node (node (lf 80396297311661228071944203) (lf 3424565) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 6420241640352802766872) (lf 3154485291) (lf 3154485291)) (node (lf 116561924391044) (lf 828740405016592398) (lf 116561924391044) (lf 116561924391044)) (node (lf 15638241445) (lf 7969741119849947774998) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980840614172431630340) (lf 3309929) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781505959233624260750) (lf 7379562406379015110684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449731087) (lf 1107982275759226928) (lf 7449731087) (lf 7449731087)) (node (lf 8855504637150434525356) (lf 9002947946860493013028) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 48929945329673) (lf 123155503644696) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772698647) (lf 7084360467899201519662) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 7969930263337716285448) (lf 1777753) (lf 1777753)) (lf 1135041812513849524))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 112163608428616) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 8855401037858544992332) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 9002803819577788989454) (lf 15101321431) (lf 15101321431))) (node (node (lf 9887797121271134789636) (lf 3350935) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 33538124849165) (lf 7822230218754297856024) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286921) (lf 738675561106538518) (lf 5973286921) (lf 5973286921)) (node (lf 16040927463) (lf 1071947978161569824) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957683957892) (lf 3506557) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460909) (lf 6641602572536254922782) (lf 12953460909) (lf 12953460909)) (node (lf 12396716473473078755400) (lf 1108004265991782488) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211049) (lf 9002983986652628320312) (lf 7584211049) (lf 7584211049))) (node (node (lf 119307280490633) (lf 138548935098396) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802102669463) (lf 7896071250339426730030) (lf 135802102669463) (lf 135802102669463)) (node (lf 103971162662587912732344344) (lf 7969633027961332547596) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 974937))) (node (node (node (lf 1006706695) (lf 3473693) (lf 1006706695) (lf 1006706695)) (node (lf 11745419399) (lf 16107044942) (lf 11745419399) (lf 11745419399)) (node (lf 4228309023) (lf 828747552714588168) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 1098959680723746836) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 43433863536651) (lf 3539279) (lf 43433863536651) (lf 43433863536651)) (node (lf 6936768500368374268044) (lf 900803493592891416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874766045320) (lf 130852286480416) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040960235) (lf 1071975465952673824) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985504407) (lf 16107044899) (lf 100615985504407) (lf 100615985504407)) (node (lf 8929043885775664726162) (lf 864777995108745246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 6124949611188743929864) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 8781695132953935151192) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 3825655861) (lf 8855301945472603127860) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 1062926485121400844) (lf 778333) (lf 778333)) (lf 1024123))) (node (node (node (lf 747680011046158471) (lf 3211559) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 15637733513) (lf 6715317487938654404632) (lf 15637733513) (lf 15637733513)) (node (lf 4362543137) (lf 828747552983023628) (lf 4362543137) (lf 4362543137)) (node (lf 1990887) (lf 738672804677025814) (lf 1990887) (lf 1990887))) (node (node (lf 3422724115) (lf 3391835) (lf 3422724115) (lf 3422724115)) (node (lf 91276186993368266130636814) (lf 7379409283991684235292) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906480331) (lf 792724804284579878) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091627) (lf 7674638258362913259556) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7896026205551489900678) (lf 112161125417036) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 134702591025331) (lf 7527082324569524437036) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401683) (lf 8707538817509052563464) (lf 5973401683) (lf 5973401683)) (lf 16577880243)) (node (node (lf 8117414155484147122316) (lf 116559910174766) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288703129) (lf 963870381587415094) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 7969786150348663422988) (lf 1826971) (lf 1826971)) (lf 135255903944894)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 35736342732825) (lf 117659958689846) (lf 35736342732825) (lf 35736342732825)) (node (lf 1400987) (lf 9298167925027583557696) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 972855590743441422) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476787339) (lf 3359031) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 7822194189957278826520) (lf 15772000427) (lf 15772000427)) (node (lf 5839118409) (lf 1062934733740933134) (lf 5839118409) (lf 5839118409)) (node (lf 2007269) (lf 8560226081394077073430) (lf 2007269) (lf 2007269))) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 7896071240443822080028) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412365) (lf 1044936279022436408) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 9003056033251550101540) (lf 1957999) (lf 1957999))) (node (node (lf 48932092911641) (lf 94568469331996) (lf 48932092911641) (lf 48932092911641)) (node (lf 65424633159703) (lf 8855247898978539700270) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 8560262102494514708488) (lf 48934106603545) (lf 48934106603545)) (lf 7986667575))) (node (node (node (lf 2483200005) (lf 3424531) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599370608674) (lf 123158724870216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12685058221) (lf 9298239994716249522262) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 8560262105793049591822) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049477) (lf 3162439) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 819738700300075032) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874249) (lf 972862741730230294) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1071953475719790624) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836387863) (lf 10940022812) (lf 47830836387863) (lf 47830836387863)) (node (lf 1080969475564880044) (lf 783713201815928862) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353737) (lf 1108013062084804712) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 9076843020541638803512) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972861642219094152) (lf 100066161770526) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642742935) (lf 9298059828740921819182) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 666609712812425228) (lf 123709622509769) (lf 123709622509769)) (lf 7986683961))) (node (node (node (lf 1543626759) (lf 3408159) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 131955623329876) (lf 15503515783) (lf 15503515783)) (node (lf 12953575583) (lf 1062934733338279944) (lf 12953575583) (lf 12953575583)) (node (lf 123709958062288) (lf 9002749779680795328532) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9961593105863866925062) (lf 3391829) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8707709974640019669132) (lf 8855337958876459368472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214667) (lf 135250333057056) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 1099005860212703264) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782161559) (lf 900803493189935128) (lf 118209782161559) (lf 118209782161559)) (node (lf 29140480991253) (lf 8855337962174994251806) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368595) (lf 8559919828922833928200) (lf 14564368595) (lf 14564368595)) (node (lf 132507057856689) (lf 9076861052532334362712) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 51129505521677) (lf 11543363628) (lf 51129505521677) (lf 51129505521677)) (node (lf 35737953542169) (lf 9298059832039456702516) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 6493992581253686394892) (lf 778315) (lf 778315)) (lf 139104597410012))) (node (node (node (lf 1188989884648439812) (lf 3326247) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637880997) (lf 8855139800492854706200) (lf 15637880997) (lf 15637880997)) (node (lf 869299194305118384) (lf 1062934733606715404) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 1044917583901622294) (lf 1990819) (lf 1990819))) (node (node (lf 12013707411) (lf 3539291) (lf 12013707411) (lf 12013707411)) (node (lf 97318524477583) (lf 6641602571436743295004) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513101) (lf 1044926383417786406) (lf 15906513101) (lf 15906513101)) (node (lf 139104127639725) (lf 9002803831672416895012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13745439023113) (lf 85772107743256) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702591025317) (lf 7527136367765052981292) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667543) (lf 1044909887320227848) (lf 7986667543) (lf 7986667543)) (lf 8389566517)) (node (node (lf 86441664234464075638292494) (lf 138550143057966) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516157) (lf 900825483825446976) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 8560117989505461846028) (lf 1810525) (lf 1810525)) (lf 8389533793)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 10625612834976808796184) (lf 109964048269376) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362575917) (lf 9298113886230101524552) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 6125057700878335901710) (lf 16980353181) (lf 16980353181))) (node (node (lf 24740957888523) (lf 3178809) (lf 24740957888523) (lf 24740957888523)) (node (lf 1417261) (lf 7379481339386699038744) (lf 1417261) (lf 1417261)) (node (lf 1468229558850879494) (lf 738675560972320788) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 7449944167) (lf 792723697592205344) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369155863667154990) (lf 8265042150715703230492) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 53331750395977) (lf 1044949473161969744) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 9076861025044543668262) (lf 16175194347) (lf 16175194347))) (node (node (lf 84628054252200188107194376) (lf 105563585773596) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 93696104730989123407757334) (lf 819750794927980590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106505241) (lf 9003056017858387312648) (lf 48934106505241) (lf 48934106505241)) (lf 16577781943))) (node (node (node (lf 1122437) (lf 3162391) (lf 1122437) (lf 1122437)) (node (lf 11611185285) (lf 116561923440716) (lf 11611185285) (lf 11611185285)) (node (lf 16980091053) (lf 698134917183275016) (lf 16980091053) (lf 16980091053)) (node (lf 53332555735073) (lf 6051207677487115059220) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 918820095354028164) (lf 3342663) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130303739125925) (lf 7379562404179991855128) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399305) (lf 1107970730551590934) (lf 14027399305) (lf 14027399305)) (node (lf 13282160193960349040712) (lf 1098979471933243424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47832447049751) (lf 12080930868) (lf 47832447049751) (lf 47832447049751)) (node (lf 7717953587) (lf 8855247890182446678046) (lf 7717953587) (lf 7717953587)) (node (lf 1728595) (lf 1108015261108060268) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 8560262142076933308496) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269787) (lf 10603839518) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 963865983540903982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493337) (lf 9002677717688710758412) (lf 123709622493337) (lf 123709622493337)) (lf 7852597337))) (node (node (node (lf 188423) (lf 3522847) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 138552827412566) (lf 12416508069) (lf 12416508069)) (node (lf 1564855) (lf 698136016963354636) (lf 1564855) (lf 1564855)) (node (lf 827427) (lf 9002839851673342902292) (lf 827427) (lf 827427))) (node (node (lf 783713206178758790) (lf 3359063) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189349391) (lf 1080947480969461784) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 828752501791981604) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1108016358136594464) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100615985488007) (lf 89620667285532) (lf 100615985488007) (lf 100615985488007)) (node (lf 64325255864357) (lf 1080950779504345118) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 7969633025762309292040) (lf 121510599237781) (lf 121510599237781)) (node (lf 8892402629997261095088) (lf 9076897090125446414440) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 85837127663781805736280076) (lf 131952938975276) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11511056563710617616408) (lf 1135006070466002996) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 679963) (lf 8560027917512914272268) (lf 679963) (lf 679963)) (lf 1139544861982818492))) (node (node (node (lf 10268778631) (lf 3457327) (lf 10268778631) (lf 10268778631)) (node (lf 15637815433) (lf 7084261376612771282968) (lf 15637815433) (lf 15637815433)) (node (lf 106115490054320) (lf 698139315632504846) (lf 106115490054320) (lf 106115490054320)) (node (lf 7852597349) (lf 6125057705276382412822) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384971407) (lf 7527055294175667142684) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832738445) (lf 828759098861748272) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091597) (lf 8707691955289546227748) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 48930482233367) (lf 98966247473176) (lf 48930482233367) (lf 48930482233367)) (node (lf 9002857885867424759972) (lf 900814488709169196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 7674584199774221926408) (lf 122610110881943) (lf 122610110881943)) (lf 139104664576181)) (node (node (lf 105014031999119) (lf 112162266251316) (lf 105014031999119) (lf 105014031999119)) (node (lf 1007679) (lf 8855355995265201438784) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 8560262104693537964044) (lf 6510321693) (lf 6510321693)) (lf 925761))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 90117) (lf 90117)) (node (lf 999903581552459918) (lf 131953475846196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548459) (lf 1135012667535769664) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 6051198666989325418510) (lf 6241755165) (lf 6241755165))) (node (node (lf 900803497552822404) (lf 3309873) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1044936279761125512) (lf 7895918115857467949080) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15369576581) (lf 747682759824424974) (lf 15369576581) (lf 15369576581)) (node (lf 15906709733) (lf 8560027923010472411158) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 3309923) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781442908838841073806) (lf 7084369465202851627036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465167) (lf 1062946279485440048) (lf 5436465167) (lf 5436465167)) (node (lf 139104127393965) (lf 8560226089090658467876) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31338296188949) (lf 10201186328) (lf 31338296188949) (lf 31338296188949)) (node (lf 1499191) (lf 8855392013067104190508) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 7969822176946659196936) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 134705544077493))) (node (node (node (lf 729663413244969092) (lf 3490059) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 319523) (lf 123158187999296) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 9298167929425630068808) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 8560027918612425900046) (lf 6376054863) (lf 6376054863))) (node (node (lf 9887652997285959254020) (lf 3440955) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941055082509) (lf 7084360455804573614104) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 1062934734143586324) (lf 7047094345) (lf 7047094345)) (node (lf 974951) (lf 1098968476816801824) (lf 974951) (lf 974951))) (node (node (lf 7822122132367603810436) (lf 3391869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460911) (lf 1134992876326469660) (lf 12953460911) (lf 12953460911)) (node (lf 12396716465226540220488) (lf 1044953871208480856) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1080995317913796782) (lf 7969930289725995352120) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 119307280507017) (lf 117658213859356) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505339063) (lf 7527136368864564609070) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385241) (lf 5534662810227242549260) (lf 5973385241) (lf 5973385241)) (lf 7986913369))) (node (node (node (lf 1220741) (lf 3375389) (lf 1220741) (lf 1220741)) (node (lf 10847144907794593103878) (lf 14227767374) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592303) (lf 738675560167014408) (lf 4362592303) (lf 4362592303)) (node (lf 106389051217826615441096736) (lf 972858889278324756) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 1171471) (lf 3408207) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 8265006119719660945432) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013001) (lf 118757658394656) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110461640) (lf 1098992666072973344) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 100615582834835) (lf 1335374) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 8855256897381701435422) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 5460866824533992112136) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107241) (lf 9003074071839315427408) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302683) (lf 138549069316126) (lf 1302683) (lf 1302683)) (node (lf 1515577) (lf 7527136372163099492404) (lf 1515577) (lf 1515577)) (node (lf 977398781112287384) (lf 792710503452639244) (lf 977398781112287384) (lf 977398781112287384)) (lf 729145))) (node (node (node (lf 10134610055) (lf 3260709) (lf 10134610055) (lf 10134610055)) (node (lf 15637815463) (lf 6346382606463792283672) (lf 15637815463) (lf 15637815463)) (node (lf 35738221944865) (lf 747682759690207244) (lf 35738221944865) (lf 35738221944865)) (node (lf 1990885) (lf 9003056024455457079316) (lf 1990885) (lf 1990885))) (node (node (lf 783713206178758790) (lf 3178841) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 25841409253391) (lf 9298239960631389061144) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432139) (lf 1071946881670430756) (lf 14027432139) (lf 14027432139)) (node (lf 110016382146554406048989228) (lf 7969741127546529169444) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7895918115861830975622) (lf 1080969474624847936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593222676) (lf 6715398563727063498796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443416725) (lf 7969660047360073564168) (lf 16443416725) (lf 16443416725)) (lf 16443662547)) (node (node (lf 990878240020267148) (lf 109962840309806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719513) (lf 8265006136212335362102) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 8707610877302113878028) (lf 1810587) (lf 1810587)) (lf 16510730430)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 35736342749209) (lf 112162400469046) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564827) (lf 8855401031261475225664) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 7969669057857863204878) (lf 16980386013) (lf 16980386013))) (node (node (lf 9597722763) (lf 3473717) (lf 9597722763) (lf 9597722763)) (node (lf 3154468875) (lf 6641602569237720039448) (lf 3154468875) (lf 3154468875)) (node (lf 125358017413252) (lf 936833944174329870) (lf 125358017413252) (lf 125358017413252)) (node (lf 16443613413) (lf 7674638250666331865110) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657363) (lf 3342697) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 7527136358968959959068) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 936849882931986459) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368015970476) (lf 9076734923155465437220) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 48932092846101) (lf 131951596797976) (lf 48932092846101) (lf 48932092846101)) (node (lf 65424767508519) (lf 7379508373079091216430) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 8560226073697495678984) (lf 53332287348821) (lf 53332287348821)) (lf 1103514964915290292))) (node (node (node (lf 2483101701) (lf 3293453) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 13422411848) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 9298239989218691383372) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 8560117990604973473806) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049483) (lf 3375425) (lf 95118293049483) (lf 95118293049483)) (node (lf 59927477723173) (lf 9297969744653746339864) (lf 59927477723173) (lf 59927477723173)) (node (lf 7047028745) (lf 747682760361295894) (lf 7047028745) (lf 7047028745)) (node (lf 16577798375) (lf 1107976775717404704) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957885309060) (lf 3539325) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686381) (lf 7084324430306089467934) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 1062977065811017832) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 9076770962947600744504) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119309428007061) (lf 94568603549726) (lf 119309428007061) (lf 119309428007061)) (node (lf 100617327796375) (lf 8855301942174068244526) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 8559928838321111941132) (lf 123709622509781) (lf 123709622509781)) (lf 974905))) (node (node (node (lf 1543577607) (lf 3490077) (lf 1543577607) (lf 1543577607)) (node (lf 15503581351) (lf 16912449614) (lf 15503581351) (lf 15503581351)) (node (lf 4228243487) (lf 936833943771676680) (lf 4228243487) (lf 4228243487)) (node (lf 1013431976714764496) (lf 1107966880112705556) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 43433863667727) (lf 3178833) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488486564) (lf 7822320290746845429784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 134148203479067) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1098997064119549984) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171548823) (lf 16107462768) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 7896071241543333707806) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731860) (lf 6493884492663606050824) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507192074417) (lf 9003056061838852423768) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143888187405) (lf 105564659515436) (lf 18143888187405) (lf 18143888187405)) (node (lf 35737953558553) (lf 9298023803242437673012) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 1071933684510359564) (lf 761939) (lf 761939)) (lf 2072701))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 12416589989) (lf 7084252369413516525592) (lf 12416589989) (lf 12416589989)) (node (lf 4362477601) (lf 936833944040112140) (lf 4362477601) (lf 4362477601)) (node (lf 1892515) (lf 828744798566613014) (lf 1892515) (lf 1892515))) (node (node (lf 5570207763) (lf 3440987) (lf 5570207763) (lf 5570207763)) (node (lf 91277957943850287122169870) (lf 711654508266242076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980237) (lf 828753601303609382) (lf 13758980237) (lf 13758980237)) (node (lf 132507057873101) (lf 7969786163542802956324) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7896026205551422750854) (lf 1080987066810892384) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702322573461) (lf 8855247897879028072492) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986683991) (lf 828737101985218568) (lf 7986683991) (lf 7986683991)) (lf 1108019665060905138)) (node (node (lf 1302559) (lf 117659421818926) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 1080963973643878454) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 8560081960708442816524) (lf 1728667) (lf 1728667)) (lf 1024113)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 123157516910646) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295240175770) (lf 9298239982621621616704) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832803997) (lf 1044913185855111182) (lf 14832803997) (lf 14832803997))) (node (node (lf 13624270987) (lf 3408183) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 8855211858086892765208) (lf 11745452171) (lf 11745452171)) (node (lf 6912925775) (lf 1071941932995690510) (lf 6912925775) (lf 6912925775)) (node (lf 16443547813) (lf 8781623039076013375510) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446957) (lf 8855301932278463594524) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 1062950677531951160) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856700463) (lf 9076843009546522525732) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 48932092846089) (lf 95667980976156) (lf 48932092846089) (lf 48932092846089)) (node (lf 93694038668630720082395158) (lf 9297969756748374245422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348809) (lf 8707836055084459556872) (lf 53332287348809) (lf 53332287348809)) (lf 16577880279))) (node (node (node (lf 9463472261) (lf 3490067) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 131954818023496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12685058205) (lf 9298240000213807661152) (lf 12685058205) (lf 12685058205)) (node (lf 1826975) (lf 9002983963562884136974) (lf 1826975) (lf 1826975))) (node (node (lf 112710479093893) (lf 3227975) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 7822239225953552613400) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745161) (lf 1044920335768289302) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1107982273275625504) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447000599) (lf 10940039198) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 9297942726354516951070) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 1071986464089030764) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129722695761) (lf 9003074058645175894072) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850667668) (lf 105563719991326) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802505322663) (lf 7822338317239982850094) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 6051198665889813790732) (lf 123709622509721) (lf 123709622509721)) (lf 958569))) (node (node (node (lf 2617368583) (lf 3440927) (lf 2617368583) (lf 2617368583)) (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581247) (lf 1071941932593037320) (lf 1581247) (lf 1581247)) (node (lf 123709823844560) (lf 9002803822876323872788) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9961593105864873598982) (lf 3424597) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8707709976289488437388) (lf 9298059816646293913624) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 135248185573408) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458493610) (lf 1108013059601661984) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985488019) (lf 900809545872900120) (lf 100615985488019) (lf 100615985488019)) (node (lf 64324987412517) (lf 9298059819944828796958) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 8707493781512778776584) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507057660081) (lf 9076897081329353392216) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 85835946946058649289785356) (lf 116559775957036) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362543157) (lf 7822338320538517733428) (lf 4362543157) (lf 4362543157)) (node (lf 1007711) (lf 6789140486433576091660) (lf 1007711) (lf 1007711)) (lf 139104597409980))) (node (node (node (lf 9740205143286557491204) (lf 3375405) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637717129) (lf 9297861658262689251352) (lf 15637717129) (lf 15637717129)) (node (lf 106115624304824) (lf 1071941932861472780) (lf 106115624304824) (lf 106115624304824)) (node (lf 1089999768121016482) (lf 1062931982679539734) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221927) (lf 7379472334386467536924) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432077) (lf 1062940781927301158) (lf 14027432077) (lf 14027432077)) (node (lf 139104396091621) (lf 7674674287159932289060) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 31337759301653) (lf 86871619387416) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702591025301) (lf 8855301941074556616748) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1062924286098145288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7852433461)) (node (node (lf 86441664369572614550798358) (lf 100067638165556) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499763) (lf 918839882334961728) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 9002839847275296391180) (lf 6510321749) (lf 6510321749)) (lf 8389533761)))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 1335431) (lf 1335431)) (node (lf 10625756950164884652056) (lf 112163071557696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362575901) (lf 8265105225299742343240) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 6493992582353198022670) (lf 1826911) (lf 1826911))) (node (node (lf 42333143932939) (lf 3277113) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055131685) (lf 783709903281045528) (lf 26941055131685) (lf 26941055131685)) (node (lf 1468229559387750406) (lf 747682760227078164) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 860263) (lf 828752495148040224) (lf 860263) (lf 860263))) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (node (lf 1369155863667154988) (lf 9298059818845317169180) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62127843418185) (lf 1062963871671484496) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 8560262124484747264048) (lf 16175194343) (lf 16175194343))) (node (node (lf 84122774184073) (lf 109961632350236) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730988573316399126) (lf 7822239238048180518958) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401625) (lf 8781713103371979554824) (lf 5973401625) (lf 5973401625)) (lf 16577650871))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 117661435084876) (lf 15369347237) (lf 15369347237)) (node (lf 16980091037) (lf 698136016694919176) (lf 16980091037) (lf 16980091037)) (node (lf 6510288977) (lf 8707538824106122330132) (lf 6510288977) (lf 6510288977))) (node (node (lf 918828891447050372) (lf 3375437) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739125901) (lf 7527136356769936703512) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638143177) (lf 90170355646496) (lf 15638143177) (lf 15638143177)) (node (lf 16175145191) (lf 1107986671322202144) (lf 16175145191) (lf 16175145191))) (node (node (lf 84022336846697872777953286) (lf 12886237248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405331) (lf 9297969747952281223198) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 1108015258960576620) (lf 5839167571) (lf 5839167571)) (node (lf 7584161873) (lf 8707836094666878156880) (lf 7584161873) (lf 7584161873))) (node (node (lf 237595) (lf 116558836432926) (lf 237595) (lf 237595)) (node (lf 9076653869361651925142) (lf 8855392014166615818286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307448473) (lf 9076464693983683182604) (lf 119311307448473) (lf 119311307448473)) (lf 7852597305))) (node (node (node (lf 319495) (lf 3244321) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 131956428636256) (lf 11208532105) (lf 11208532105)) (node (lf 12819226783) (lf 698139315498287116) (lf 12819226783) (lf 12819226783)) (node (lf 876647) (lf 8707800032884510294036) (lf 876647) (lf 876647))) (node (node (lf 86871016292486) (lf 3408215) (lf 86871016292486) (lf 86871016292486)) (node (lf 34637904994343) (lf 7896161310237346398232) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928820162573) (lf 936838892849070116) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 1108019656671526944) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118208171532423) (lf 774708756708950046) (lf 118208171532423) (lf 118208171532423)) (node (lf 64325255864341) (lf 8855392005370522796062) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443449557) (lf 8707502788712033533960) (lf 16443449557) (lf 16443449557)) (node (lf 1085498367650955440) (lf 9076870070726705397868) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85837127663780156267462668) (lf 138550008840236) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 9298239976024551850036) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 8707601870102859120652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16577847519))) (node (node (node (lf 13490004103) (lf 3506479) (lf 13490004103) (lf 13490004103)) (node (lf 15637880969) (lf 7379409281792660979736) (lf 15637880969) (lf 15637880969)) (node (lf 14295867593) (lf 698140415144149006) (lf 14295867593) (lf 14295867593)) (node (lf 7047258149) (lf 6493992586751244533782) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 8855220867485170778140) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 828759096714264624) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091565) (lf 8781478931584518651940) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 31337759301641) (lf 100065759117336) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002857885867424759956) (lf 8855337969871575646252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 8707601867903835865096) (lf 135804250415255) (lf 135804250415255)) (lf 134706483601589)) (node (node (lf 122606218043535) (lf 12080234548) (lf 122606218043535) (lf 122606218043535)) (node (lf 417835) (lf 9298077853035035983936) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 9002983962463372509196) (lf 6241820749) (lf 6241820749)) (lf 794689))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 18144022470681) (lf 138550545711156) (lf 18144022470681) (lf 18144022470681)) (node (lf 1548443) (lf 7896161332227578953792) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 9002677718788222386190) (lf 8389369885) (lf 8389369885))) (node (node (lf 1138699) (lf 3375413) (lf 1138699) (lf 1138699)) (node (lf 1044936280432230536) (lf 8855148807692109463576) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14295867525) (lf 792718756098211854) (lf 14295867525) (lf 14295867525)) (node (lf 16443580645) (lf 9002749780780306956310) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801187861) (lf 3178857) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651726) (lf 819740899323330588) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5302214671) (lf 1071953478740197424) (lf 5302214671) (lf 5302214671)) (node (lf 9298240007368016167116) (lf 8707800041680603316260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 48930482233365) (lf 116558433779736) (lf 48930482233365) (lf 48930482233365)) (node (lf 31339772796967) (lf 8855401020266358947884) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568621101206) (lf 8560117987306438590472) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 1135041812513980628))) (node (node (node (lf 1089541) (lf 3522827) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 131954281152576) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 1080976068271784012) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 9002749776382260445198) (lf 6376054815) (lf 6376054815))) (node (node (lf 9887797112474035109892) (lf 3473723) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 59926672416805) (lf 7379508360984463310872) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416009) (lf 1071941933398343700) (lf 5436416009) (lf 5436416009)) (node (lf 7986798631) (lf 1107975676205760544) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957885309074) (lf 3416479) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16174686383) (lf 8855401011470265925660) (lf 16174686383) (lf 16174686383)) (node (lf 12396716473473078771788) (lf 1062968269717995608) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1974385) (lf 8560226100085774745656) (lf 1974385) (lf 1974385))) (node (node (lf 119309428007063) (lf 123155772080156) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107859607) (lf 864786791201767470) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288921) (lf 639588115048153100) (lf 6510288921) (lf 6510288921)) (lf 7986913337))) (node (node (node (lf 1351813) (lf 3391773) (lf 1351813) (lf 1351813)) (node (lf 10847144912192639614982) (lf 14362001486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592287) (lf 747682759421771784) (lf 4362592287) (lf 4362592287)) (node (lf 123710025179345) (lf 1044916484389994516) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 25840603750411) (lf 3440975) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304812884133) (lf 8855301930079440338968) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 127553751547936) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 1107999865461932064) (lf 1925227) (lf 1925227))) (node (node (lf 118207768879251) (lf 15033172003) (lf 118207768879251) (lf 118207768879251)) (node (lf 16308953267) (lf 7379562407478526738462) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 630578716770140168) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107217) (lf 9076861048134287851600) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269907) (lf 95669054717996) (lf 1269907) (lf 1269907)) (node (lf 35737953558581) (lf 864790089736650804) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905540248) (lf 936825693675978764) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 7047159865))) (node (node (node (lf 11208351879) (lf 3309861) (lf 11208351879) (lf 11208351879)) (node (lf 12416508041) (lf 6420169582758764707864) (lf 12416508041) (lf 12416508041)) (node (lf 35737953509409) (lf 792718755963994124) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876131) (lf 9003074038853966594068) (lf 1876131) (lf 1876131))) (node (node (lf 1204243) (lf 3277145) (lf 1204243) (lf 1204243)) (node (lf 34637770711055) (lf 6420178592157042720796) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323595) (lf 1098968479434702884) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824881924623630434348) (lf 8560036937906308562980) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7896026205551489900690) (lf 1135012670153392192) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101716973740197) (lf 6715425585324827770924) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 8707529810309797806088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662515)) (node (node (lf 990895282651873428) (lf 112161863598126) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12416639129) (lf 8855301946572114755638) (lf 12416639129) (lf 12416639129)) (node (lf 1827027) (lf 6789194529629104635916) (lf 1827027) (lf 1827027)) (lf 16510599358)))) (node (node (node (node (lf 9518673074317735018500) (lf 3482023) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 53328528793625) (lf 12214452278) (lf 53328528793625) (lf 53328528793625)) (node (lf 1466539) (lf 9298122889031309770816) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 738668406630514702) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476770955) (lf 3506485) (lf 11476770955) (lf 11476770955)) (node (lf 11745468587) (lf 7084324427007554584600) (lf 11745468587) (lf 11745468587)) (node (lf 125358554284164) (lf 972862741193359374) (lf 125358554284164) (lf 125358554284164)) (node (lf 1941733) (lf 8560081966206000955414) (lf 1941733) (lf 1941733))) (node (node (lf 99516071190675) (lf 3195245) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622125) (lf 864776895597117468) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 936849887965347896) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 8560262117887677497380) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31338296188937) (lf 138548666662936) (lf 31338296188937) (lf 31338296188937)) (node (lf 30239992635415) (lf 7527082325669036064814) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 8707800026287440527368) (lf 48934106603593) (lf 48934106603593)) (lf 1135041811574325428))) (node (node (node (lf 1409392645) (lf 3162383) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 116561655005256) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 1080981565829988430) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 9002839848374808018958) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093899) (lf 3408193) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926403915789) (lf 7084369463003828371480) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 792718756635082774) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 972874282441244704) (lf 15638257831) (lf 15638257831))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 6641611579735509680158) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579145) (lf 1071984265065775208) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 8707908139066776682552) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119309428007049) (lf 95668115193886) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968418983) (lf 9298023799943902789678) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441764553) (lf 8707502790911056789516) (lf 119311441764553) (lf 119311441764553)) (lf 7986815065))) (node (node (node (lf 2617319431) (lf 3522845) (lf 2617319431) (lf 2617319431)) (node (lf 12282290311) (lf 117661971955796) (lf 12282290311) (lf 12282290311)) (node (lf 12953575607) (lf 972862740790706184) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095064) (lf 7674584206371291693076) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9961448981879698046982) (lf 3244369) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8707655931444491223180) (lf 7896107267041817853976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 134150821412896) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1108004263508508704) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615582834823) (lf 16912769148) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339638579237) (lf 8855301933377975222302) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 6789032397843495747592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 9076843038133824847960) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 51129505521685) (lf 109962706092076) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543159) (lf 900818886755680308) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 1098955282677235724) (lf 1007709) (lf 1007709)) (lf 8389566573))) (node (node (node (lf 1188963496369373188) (lf 3260711) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637815461) (lf 7379400274593406222360) (lf 15637815461) (lf 15637815461)) (node (lf 96716463925156082222497824) (lf 972862741059141644) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990891) (lf 936831191234117654) (lf 1990891) (lf 1990891))) (node (node (lf 82814444134824463330082835) (lf 3473755) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318524510351) (lf 8855148809891132719132) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871693) (lf 936839992360697894) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 8560081973902582349860) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253401) (lf 1135030262339436640) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 9297969755648862617644) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401623) (lf 936823494652723208) (lf 5973401623) (lf 5973401623)) (lf 2007157)) (node (node (lf 18144022421519) (lf 123156980039726) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526425) (lf 8855401025763917086774) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 9002803818478277361676) (lf 1663131) (lf 1663131)) (lf 1024097)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 53330676293661) (lf 131953610063926) (lf 53330676293661) (lf 53330676293661)) (node (lf 1548349) (lf 1135017065582280776) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 1062927584633028622) (lf 16980353229) (lf 16980353229))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 6641611576436974796824) (lf 15772016811) (lf 15772016811)) (node (lf 5839118343) (lf 1098963530759962638) (lf 5839118343) (lf 5839118343)) (node (lf 1876133) (lf 9076861016248450646038) (lf 1876133) (lf 1876133))) (node (node (lf 86321931657349) (lf 3482023) (lf 86321931657349) (lf 86321931657349)) (node (lf 1369129474381430828) (lf 9298023790048298139676) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53331750412361) (lf 1107986673805738040) (lf 53331750412361) (lf 53331750412361)) (node (lf 61030076637231) (lf 9076861023945032040484) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 84628054252200188107210772) (lf 98966515908636) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93696104730989123407855638) (lf 7084369475098456277038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 9002983960264349253640) (lf 6510288983) (lf 6510288983)) (lf 16577880247))) (node (node (node (lf 10000343173) (lf 3195157) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 138551887888456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091061) (lf 96767426125872) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 9003056021156922195982) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 3260743) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 8264961083723387158552) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564335817) (lf 1062934734277804054) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 972878680487821344) (lf 1908841) (lf 1908841))) (node (node (lf 47830836371475) (lf 11544059948) (lf 47830836371475) (lf 47830836371475)) (node (lf 3691421747) (lf 7084360459103108497438) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430988) (lf 1099008061853302892) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722695729) (lf 9076861034940148318264) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878684850667656) (lf 109961766567966) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135801968320663) (lf 8855355985369596788782) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441666201) (lf 7969660049559096819724) (lf 119311441666201) (lf 119311441666201)) (lf 958553))) (node (node (node (lf 122887) (lf 3473695) (lf 122887) (lf 122887)) (node (lf 8486322024707295297670) (lf 123159664394326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 1098963530357309448) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 7969822183543728963604) (lf 843877) (lf 843877))) (node (node (lf 96217938911371) (lf 3490133) (lf 96217938911371) (lf 96217938911371)) (node (lf 1433647) (lf 918817892102406168) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 747687708499165220) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1099008059235991584) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 810737553593761820) (lf 118208171532435) (lf 118208171532435)) (node (lf 64324987412501) (lf 8855355976573503766558) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530389) (lf 9002641686692668473352) (lf 119311307530389) (lf 119311307530389)) (node (lf 132506789224625) (lf 9003074085033454960744) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85837127537679366701088780) (lf 117659287601196) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 3825639449) (lf 8855355988668131672116) (lf 3825639449) (lf 3825639449)) (node (lf 680011) (lf 7674584201973245181964) (lf 680011) (lf 680011)) (lf 139104597278908))) (node (node (node (lf 1188989885655097350) (lf 3457325) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12416589961) (lf 6346391613663047041048) (lf 12416589961) (lf 12416589961)) (node (lf 106115624304816) (lf 1098963530625744908) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876069) (lf 1098960780235374614) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3375457) (lf 12013723795) (lf 12013723795)) (node (lf 131403519221903) (lf 6715398554930970476572) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 1071947981182058534) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823949) (lf 7969822192339821985828) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 18143619768329) (lf 94568200896536) (lf 18143619768329) (lf 18143619768329)) (node (lf 134702322458773) (lf 9298023798844391161900) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 1098953083653980168) (lf 135804250415315) (lf 135804250415315)) (lf 68727329169461)) (node (node (lf 86441664369572614550798350) (lf 105565196386356) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499755) (lf 7822338327135587500096) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 8560226075896518934540) (lf 6510321741) (lf 6510321741)) (lf 8389402689)))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 1204363) (lf 1204363)) (node (lf 10625756967207516225560) (lf 12885540928) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4094074925) (lf 8855401035659521736776) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 6789140487533087719438) (lf 6510338135) (lf 6510338135))) (node (node (lf 24740957888517) (lf 3309881) (lf 24740957888517) (lf 24740957888517)) (node (lf 24741897609229) (lf 7822203197156533583896) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468229559387799558) (lf 792718756500865044) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 7047274535) (lf 936838887815544864) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 7822338307344378200092) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 1071971070926241872) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 9002983982254581809200) (lf 16175194287) (lf 16175194287))) (node (node (lf 101715094462613) (lf 112160655638556) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 7896026214343152943150) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 9003074032256896827400) (lf 6510288981) (lf 6510288981)) (lf 1112522164304265398))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 123158993305676) (lf 15369412773) (lf 15369412773)) (node (lf 9298023808193998979228) (lf 698139315229851656) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332287299617) (lf 9002686729286012026900) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828892453707914) (lf 3391821) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915728511141) (lf 864774696573861912) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270217) (lf 91269867290656) (lf 14564270217) (lf 14564270217)) (node (lf 132506789388489) (lf 972891874627551264) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 84023517438318590189256710) (lf 13423108168) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 7084369466302363254814) (lf 12282405043) (lf 12282405043)) (node (lf 7718232147) (lf 1108016360619688046) (lf 7718232147) (lf 7718232147)) (node (lf 7584161841) (lf 9002983999846767853648) (lf 7584161841) (lf 7584161841))) (node (node (lf 253979) (lf 117658348077086) (lf 253979) (lf 253979)) (node (lf 9076626847213796245654) (lf 7084369478396991160372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622395033) (lf 9002686724887965515788) (lf 123709622395033) (lf 123709622395033)) (lf 7852466233))) (node (node (node (lf 9597689991) (lf 3178789) (lf 9597689991) (lf 9597689991)) (node (lf 15637733541) (lf 138553498501216) (lf 15637733541) (lf 15637733541)) (node (lf 1564847) (lf 698140415009931276) (lf 1564847) (lf 1564847)) (node (lf 13060808272824844976162) (lf 9002947938064399990804) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 95667109314694) (lf 3424599) (lf 95667109314694) (lf 95667109314694)) (node (lf 26941189316623) (lf 9298113859841822457880) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285802504266) (lf 972867689868099620) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129722466349) (lf 6494001601647080685604) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782210711) (lf 94568939372588) (lf 118209782210711) (lf 118209782210711)) (node (lf 64324987297813) (lf 8855401012569777553438) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368533) (lf 9002650693891923230728) (lf 14564368533) (lf 14564368533)) (node (lf 1085497268139327664) (lf 9076897092324469669996) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 103914386137229) (lf 98967723868206) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416639157) (lf 7379562420672666271798) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 9002749775282748817420) (lf 1827037) (lf 1827037)) (lf 16577847487))) (node (node (node (lf 10268778629) (lf 3178801) (lf 10268778629) (lf 10268778629)) (node (lf 828759099600830600) (lf 7526983234382605828120) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15369609417) (lf 85221680873486) (lf 15369609417) (lf 15369609417)) (node (lf 7852630117) (lf 6789140491931134230550) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944596496403) (lf 3514795) (lf 15944596496403) (lf 15944596496403)) (node (lf 131404458745999) (lf 9297942725255005323292) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 936845489918836784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 9002839860469435924516) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 48929945346057) (lf 105563317338136) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002839869819446395028) (lf 8855355984270085161004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 8707610875103090622472) (lf 135804116164759) (lf 135804116164759)) (lf 139104664461525)) (node (node (lf 855771350710796430) (lf 116560312827956) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558540946620442) (lf 954868679756595264) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 8707908114877520871436) (lf 8389369941) (lf 8389369941)) (lf 7584096321))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 105565330604086) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564851) (lf 8855392024062220468288) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 675618011578810382) (lf 15101305045) (lf 15101305045))) (node (node (lf 1006739467) (lf 3391797) (lf 1006739467) (lf 1006739467)) (node (lf 1044936280432214152) (lf 9297870665461944008728) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 125358554317000) (lf 828747553117241358) (lf 125358554317000) (lf 125358554317000)) (node (lf 1908965) (lf 9076536757075279380502) (lf 1908965) (lf 1908965))) (node (node (lf 83418980732527781374738436) (lf 3211625) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 9297978754052024352796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989263) (lf 1098975076504469552) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007368016167084) (lf 8781587017975575740452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 31337759285257) (lf 117657945423896) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638441930791) (lf 9298239971626505338924) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553951382) (lf 8707691939896383438856) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1135041812513980596))) (node (node (node (lf 872488965) (lf 3195149) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 138551351017536) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 8855392030659290234956) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 6789194530728616263694) (lf 6375989279) (lf 6375989279))) (node (node (lf 9887797121270128132100) (lf 3506491) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59926672416781) (lf 810731501045317656) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047159881) (lf 82471626735638) (lf 7047159881) (lf 7047159881)) (node (lf 843815) (lf 792724797103849504) (lf 843815) (lf 843815))) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 9298239962830412316700) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473473078771784) (lf 1071975468972752984) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946225) (lf 8560262128882793775160) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715094446217) (lf 131951865233436) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 7822284274044454305838) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 6051171644292049518604) (lf 5973286937) (lf 5973286937)) (lf 974953))) (node (node (node (lf 1105927) (lf 3440925) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 15033172046) (lf 12282355879) (lf 12282355879)) (node (lf 4228309039) (lf 792718755695558664) (lf 4228309039) (lf 4228309039)) (node (lf 123709890961617) (lf 1062930883167911956) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 43432789794827) (lf 3457359) (lf 43432789794827) (lf 43432789794827)) (node (lf 130303739076749) (lf 9298023787849274884120) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 129752774836256) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 1044953867785797664) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301511) (lf 15033720928) (lf 87421443301511) (lf 87421443301511)) (node (lf 16308920467) (lf 7527136360068471586846) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771796639890) (lf 6051162634893771505672) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192107185) (lf 8707908156658962727000) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269899) (lf 98967589650476) (lf 1269899) (lf 1269899)) (node (lf 31339772813337) (lf 7896071253637961613364) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627771322520) (lf 1044912086343483404) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 13872483031964266987576))) (node (node (node (lf 11208417415) (lf 3162407) (lf 11208417415) (lf 11208417415)) (node (lf 15637880999) (lf 6641530511643681980440) (lf 15637880999) (lf 15637880999)) (node (lf 4362543153) (lf 792710508485935116) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 9076861015148939018260) (lf 1925351) (lf 1925351))) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 61026049777679) (lf 7084261378811794538524) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 1107975678689460260) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623227781164) (lf 6789194542823244169252) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7896026202252887867526) (lf 109962102161480) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973740181) (lf 7084360466799689891884) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 9002677715489687502856) (lf 1761367) (lf 1761367)) (lf 16577880275)) (node (node (lf 990895282651873420) (lf 11677581358) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526453) (lf 8855355989767643299894) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 7674638245168773726220) (lf 1827019) (lf 1827019)) (lf 15973728446)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 53330676293663) (lf 116560447045686) (lf 53330676293663) (lf 53330676293663)) (node (lf 1466523) (lf 8855446067257749012544) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 792711602964267022) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 3522869) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 7379472332187444281368) (lf 11611234443) (lf 11611234443)) (node (lf 125358554316932) (lf 1044920335231418382) (lf 125358554316932) (lf 125358554316932)) (node (lf 15906676901) (lf 9002839852772854530070) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108257235091) (lf 3244397) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688749) (lf 7822284264148849655836) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523156041) (lf 936849885817864248) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007367613317292) (lf 8707836070477622345764) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 48930482233353) (lf 86871887822876) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 810743595673223214) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 9002947931467330224136) (lf 5973401685) (lf 5973401685)) (lf 2023543))) (node (node (node (lf 2483134469) (lf 3244303) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 117661166649416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16980123837) (lf 1135039055815114830) (lf 16980123837) (lf 16980123837)) (node (lf 1827031) (lf 8707800029585975410702) (lf 1827031) (lf 1827031))) (node (node (lf 112711552835723) (lf 3547567) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307651596) (lf 7379517368183718068248) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852041) (lf 936833944711200790) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 1044931877552914464) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650343447) (lf 10939990040) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174817457) (lf 7084333437505344225310) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353741) (lf 1099005862830047336) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210993) (lf 9003056044246666379320) (lf 7584210993) (lf 7584210993))) (node (node (lf 828746454143238280) (lf 98966650126366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968418967) (lf 8855337970971087274030) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441764505) (lf 5534689831825006821388) (lf 119311441764505) (lf 119311441764505)) (lf 7986815033))) (node (node (node (lf 73735) (lf 3359007) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 123159530176596) (lf 15503646887) (lf 15503646887)) (node (lf 12953575599) (lf 1044920334828765192) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 8560027921910960783380) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9961593097067773902854) (lf 3375445) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8707709976289488486540) (lf 8265042148516679974936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181295691) (lf 135247849324571) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 1062977062656868384) (lf 16040943819) (lf 16040943819))) (node (node (lf 118207768879239) (lf 783709901133471768) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339638579221) (lf 9298023791147809767454) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262711230484) (lf 7969624018563054534664) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 132507057856721) (lf 9003074076237361938520) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 33537319477261) (lf 112161729380396) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825655833) (lf 7822320306140008218676) (lf 3825655833) (lf 3825655833)) (node (lf 778323) (lf 1107962482066194444) (lf 778323) (lf 778323)) (lf 114852565098911132447113276))) (node (node (node (lf 9740205143286557491204) (lf 3309863) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 7526974227183351070744) (lf 12416491657) (lf 12416491657)) (node (lf 869299194305118384) (lf 1044920335097200652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 972859988789952534) (lf 1925283) (lf 1925283))) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221931) (lf 9297870667660967264284) (lf 131403519221931) (lf 131403519221931)) (node (lf 14832771277) (lf 972868789379727398) (lf 14832771277) (lf 14832771277)) (node (lf 139104127639757) (lf 8781442902787499622436) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 18143619768341) (lf 1135039058432458864) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 7084369473998944649260) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151127) (lf 972852292208558088) (lf 5839151127) (lf 5839151127)) (lf 8389566549)) (node (node (lf 86440483642843358226989070) (lf 131953073193006) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 864792845495992472) (lf 7527172407557188288576) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 999920077649821850) (lf 7969822179145682452492) (lf 999920077649821850) (lf 999920077649821850)) (lf 1024065)))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 1138823) (lf 1138823)) (node (lf 53330676293657) (lf 138550679928886) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362575925) (lf 8855392028460266979400) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 1107963581577822222) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155085) (lf 3506487) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 7084333434206809341976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1468220762757857286) (lf 1107970730014720014) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 1892455) (lf 747687700647411744) (lf 1892455) (lf 1892455))) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369155862660497452) (lf 7822320292945868685340) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62128917192783) (lf 972891879123910736) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 8560262118987189125158) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84628054252200188107210760) (lf 100066027552796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 93696104703966975552176150) (lf 7527091332868290822190) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 8707908112678497615880) (lf 53332287348761) (lf 53332287348761)) (lf 16577781975))) (node (node (node (lf 11074084997) (lf 3277077) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 13690847308) (lf 12148121765) (lf 12148121765)) (node (lf 12684992669) (lf 129752774959212) (lf 12684992669) (lf 12684992669)) (node (lf 6510338081) (lf 9076861011850404134926) (lf 6510338081) (lf 6510338081))) (node (node (lf 774704907278172292) (lf 3293511) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 95119232770189) (lf 9297978751853001097240) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 1071941933532561430) (lf 15638077641) (lf 15638077641)) (node (lf 7584161865) (lf 1062950674377408544) (lf 7584161865) (lf 7584161865))) (node (node (lf 47832446984211) (lf 11678277678) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187603) (lf 810734799580200990) (lf 3557187603) (lf 3557187603)) (node (lf 131956429430984) (lf 1108015258624950299) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584194609) (lf 9076897063737167347768) (lf 7584194609) (lf 7584194609))) (node (node (lf 972878684850651272) (lf 112160789856286) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 7010591510958326464662) (lf 9298077843139431333934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 8559955859918876213260) (lf 123709622493385) (lf 123709622493385)) (lf 958521))) (node (node (node (lf 2617434119) (lf 3490079) (lf 2617434119) (lf 2617434119)) (node (lf 11879637157) (lf 131955757547606) (lf 11879637157) (lf 11879637157)) (node (lf 12819292319) (lf 1107970729612066824) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 8707691946493453205524) (lf 876645) (lf 876645))) (node (node (lf 96217938911367) (lf 3539285) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189349415) (lf 8855355973274968883224) (lf 26941189349415) (lf 26941189349415)) (node (lf 128656552321162) (lf 792723704772952100) (lf 128656552321162) (lf 128656552321162)) (node (lf 68726792478797) (lf 1108015258624950304) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782145171) (lf 900809546141335580) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638464533) (lf 963857187447881758) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916693) (lf 639585916024897544) (lf 14295916693) (lf 14295916693)) (node (lf 1085498367919587536) (lf 9076861061328427384936) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85837127663781805736280084) (lf 123156845821996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362543129) (lf 1080962874132250676) (lf 4362543129) (lf 4362543129)) (node (lf 1007699) (lf 7969732107153134878732) (lf 1007699) (lf 1007699)) (lf 139104060407996))) (node (node (node (lf 1188989885655097348) (lf 3440943) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 15637881009) (lf 6420178589958019465240) (lf 15637881009) (lf 15637881009)) (node (lf 106115624272048) (lf 1107970729880502284) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315726437) (lf 1107967979624333334) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161207443) (lf 3408225) (lf 14161207443) (lf 14161207443)) (node (lf 131403384971431) (lf 7084333436405832597532) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906611405) (lf 1107976778201088038) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823917) (lf 8560118002699601379364) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31338296188951) (lf 95667712540696) (lf 31338296188951) (lf 31338296188951)) (node (lf 6936804533563976614036) (lf 7527172396562072010796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 1107960283042938888) (lf 119311441748119) (lf 119311441748119)) (lf 139104664576213)) (node (node (lf 86441664369572064459407374) (lf 109963242962996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516147) (lf 7896125303430559924288) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 8781587004781436207116) (lf 8389402717) (lf 8389402717)) (lf 925793)))) (node (node (node (node (lf 1335435) (lf 3326217) (lf 1335435) (lf 1335435)) (node (lf 10625756967207516209176) (lf 116561118134336) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4094074909) (lf 9298122893429356281928) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 7674584203072756809742) (lf 6510338127) (lf 6510338127))) (node (node (lf 42333143932933) (lf 3359035) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926403964965) (lf 8855220865286147522584) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 936833944576983060) (lf 1646665) (lf 1646665)) (node (lf 909415) (lf 972867685371379744) (lf 909415) (lf 909415))) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 8855355975473992138780) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 1098992668690514000) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 9076843016143592292400) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280507029) (lf 10469621788) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669491) (lf 8855256906177794457646) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332377) (lf 9076861008551869251592) (lf 53332287332377) (lf 53332287332377)) (lf 974965))) (node (node (node (lf 1155205) (lf 3408153) (lf 1155205) (lf 1155205)) (node (lf 8412526040113556504708) (lf 131955086458956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 698140414741495816) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 738671705165398036) (lf 6510288929) (lf 6510288929))) (node (node (lf 7527046286980775231620) (lf 3457357) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 7822284261949826400280) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012041) (lf 96767425511456) (lf 15638012041) (lf 15638012041)) (node (lf 16175145189) (lf 1044949469739221024) (lf 16175145189) (lf 16175145189))) (node (node (lf 84023517546404981246148614) (lf 13690830883) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 7527091324072197799966) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 1108019659154571380) (lf 5839151123) (lf 5839151123)) (node (lf 62129454063665) (lf 8707908152260916215888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 221203) (lf 123155906297886) (lf 221203) (lf 221203)) (node (lf 9076653869361651826838) (lf 7379517383576880857140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638600) (lf 738667307118886924) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 860249))) (node (node (node (lf 10134560903) (lf 3195173) (lf 10134560903) (lf 10134560903)) (node (lf 12416589991) (lf 138554572243056) (lf 12416589991) (lf 12416589991)) (node (lf 1564831) (lf 85221546655756) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 9002983966861419020308) (lf 1892581) (lf 1892581))) (node (node (lf 95668115988618) (lf 3490135) (lf 95668115988618) (lf 95668115988618)) (node (lf 61026184060967) (lf 8855401009271242670104) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249052440094493458444) (lf 1044925283906158628) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68726792429645) (lf 6789149506826970382372) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 118209782145159) (lf 1080958479508570156) (lf 118209782145159) (lf 118209782145159)) (node (lf 93089501971846011145191444) (lf 9298239963929923944478) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771093) (lf 666607513789169672) (lf 134704738771093) (lf 134704738771093)) (lf 1990771)) (node (node (lf 121506572181645) (lf 100067235512366) (lf 121506572181645) (lf 121506572181645)) (node (lf 101717107974297) (lf 7527136373262611120182) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 6494001588452941152268) (lf 1810643) (lf 1810643)) (lf 16040845503))) (node (node (node (lf 13490004101) (lf 3211569) (lf 13490004101) (lf 13490004101)) (node (lf 1044936280432230564) (lf 711652309242986520) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13758963845) (lf 78073580224526) (lf 13758963845) (lf 13758963845)) (node (lf 7315693605) (lf 7674584207470803320854) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004497941) (lf 3162467) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010555477762724118670) (lf 7084360458003596869660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465227) (lf 972874286937866288) (lf 5436465227) (lf 5436465227)) (node (lf 139104127590605) (lf 9076626836764408348708) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48932092846103) (lf 109961363914776) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002857884217955877012) (lf 9298077842039919706156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568621101266) (lf 8707655911099364409352) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 139104664461493)) (node (node (lf 999886538786652302) (lf 117659824472116) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564861) (lf 963875879145553984) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 9003056020057410568204) (lf 6241820701) (lf 6241820701)) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p34075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x432e3d98f08a193157c1b98126a18f1e9c78550c58f3a1abc7fc50c391e621ba2bcc2c109f602ea101ccdb0c66080a2bbc5790aee17ba860d0231209001e0338ee10d4e018c70f80030002001c16e90a5048607ac43888a91172126c2b3856b02ca0ea478550bf89763c0424f90bd80ea42ee0c78e9ca1730b7c12150b78cda1e12125c24b09921a1c13185859dd235e416a849f09763c0402781930b0a3c1c74e846500ea207447988830e5e0c6285ac35b021116166bc8f010326013c1138075103e22a445c8d79009e3c0485a849b0d46161285acf010ad6161678585850ec21ef478445858e3e19ca2c1c5830bca1612859c7610d2219ca858c1771d3942be348855b205d001609f800500e542b60ba8e9ca15700ac0138dd4a1531a8c2b8849a877f23cc40e43bd877a101c1df50a7806641c2807c221201d426e111909aa14b088c16e8243019a428e435882f922e20ba850c013001e058284fc00f02c54276111824320a201ca84dc69d00ae0912436c22301ce05cc1c48245070304fc436891110750df61c0840106f9426630386290c95425e25b90958d0e1b0a849c5dd212311643f2508f82d239040c48eb482d3061c0c98e4282cb05a400c81648f1b03bc09047898f1a198c3c4470f803a02b47bc470b8e1e1984385508d8c9a130c327508b8c1614c4327508987fe1f9a43ac91510e9421e14482eaa10b1a5411f50838aae17ba1d1c08b016d0e7e1d1839f0825420622b845b04a941fe22a83b6a0fb03bc0b1507b917a2494461507988a211ca83bc8a9121508ce110802f055a08ca83ac6c90e1941ce04580dca0e3022c05d506f8ec21e2a490c45108e924661fe891912413e2e0e18f8b0bdd41b6113906b8d660952329c32908e9194632985dd0ca1225648d889482271a547eb8113091d079e0e081e6a0d318b43255067811602e2832c1c7038202e22a1c5430ed5418e04580daa0c308a41478022a0bf126481b8074a077013c81d505d9ed20fb4090505b8716091282cc44f08dd3cde35384989e573cdc3dd87b91e553cde79b87c51ea53c9e3d287a31e4d415e11386b10ce541561118175072201b4829c24520a3038440a504f81ee15dc2a3504d894a40d2825c4050bdd412616e89e6a08f411c502876f13f9411e3b8877314a541162a8902ea08701c442fc85f123e205a440c917110141060708904a07f247443e5035a05640d4038503da046232a81dc499207301c481bc8b1206b247440a5033851a0bfa818c5031455234e48d88d2a05f12f401c848ca05b28944d38207138140ae1118867116209143c8849aa05312ec3615027879e0f5c5ee4919925a227a405c80b1231409642e9023923a22c2810c009014d2c26110823295d32c24574820b14d9407e02f8082a03b25cc103897ca0370bfc3915019930e25ec09c8972a02f092439150158d521b0a809c82910c140463b185eea01f0d5c33d803104694036433891d1131402e3c087d4a01303bc09140c18c66117c3f340bd817a00440604f7588ae3dd2803c62f0f361f92802c7e3074e0c1a801c1bd089204bc0f95001837a112c06581f49fff1df43bb86728403070c1004ffd88a618ac3f286af085e182c7fdc7d70d9204aa7fcc62b1fef114c3f34ff58ae63fce46e885288f318543eb412b8faa1f5c3b0868b0ce504960928013025511de23c83ff08ed3fc602184889fdf205c402c00d100a200a7f6c6cf09ad3fae04784e701753e7e18f8f9e9083246c4204fe988ba1fa27f3c687090d3f9633d82329fc711643f14fe18ec20ea43ce4fdf868a104a7eec33d07713f6e02181269fb303bc0b3489b9222226a7ebc225008a008a7eac5410bdd3f4e27887530a653f4648f88349927324c2f74fcf8d2a01142454fcd923e217a7e5c7610f393f260208375024d3f1e0118095838e0252472c91111c93ee67d58c84909f3ee4427480d901a21527e2c68f0e113f0e12a86b10d661fa27e0c22704a93efe07781609f7b14ac325484b8c1a212a7ddc43703c93ee649688f483cb184c0f24fb7885a11d2414c91710513ed621784749f5f07047d748c1925a230241bc911106d243e48b890e911f1d843c248119022223a7d9c60b086a1f5a46cc92d11b1231e42288f6901b203446348df91fa237a46ec80b11b93ec646f88fd112d3ea60e08fa89f5f10b40f34f658c2e3d927d6c8891236211a7d4c6191f513eae0e181c701b53ea621d81e69f4f1b243834f9d86463e727d2c80b112a0e527d1c28d06013e8635586c29253203c4944f9f885611ba7cec3ed08dd3e6e05981e69f3308a411584129f2f0a341674f9589aa17ba7c9c40306013e462208f769f1f22b4422c92510893e3611b843105913e2e07b8200910f2494443493d927a008a7c4c33506c13e1e2c7853b0a993e1629d85729f070a3421884129f0306ec30281d69eff10cc08b8f629efb28ac06589b49027204c46c85729ef725fc108899a9ef3079c0f18433024d3dde19a83949eeb070c0a482009ee71a1436148ff8d221232070c91d10cd037e06f801701c1200640088ff0cb921e648a88789ee303bc0114f6f8386080a491c92512453db64558f6b925a213a42bc8fd10ad3da61f38f67885211ba7b2c1c1016a212e21b81e6901f203c42541e5838204640f24f63838207927b0c081036d3d7e36984110bdd) (ReplayFast.packedGroup 6 0x35e48758073103a23cc437913522663b8289ac38921ad44ce74e8e7f19b6019470f81ed136a18cc0ff5131835200d4041512f88a63da2896c35b12f1441e02d9106a25710ac16451119c9a3bcc784837d06b62a92063c0c71af23c0c13d9110a25318b432751278ace15ac78591258d563f2a891ce4d1baa336c74e81cb14da078c309860d0b8d448685d849aa23f034441788b2a23b184c0f1511b8cc21c8a88cd07f08aa103417f431984860c6481fd03f10cd4446779911104f23ba47798e9d222f119423b8a18a22b119450c8a09222711341db840108dd444626390e2a21b247441c510b871209122c2c03f0b091c5e284871686d315ec1d4816485db0da4176841286cf0db41b38412a20f435485d8077844601da881c7690825430e3358022a17f0b5406e50bd872242a486b90bba18622da2c2c4fb091513e627c84eb0bdd031e78180c70b090ad617682b501220a5a81ac04d07160914433891d102a000403881932215227681b80008cb3013c86a43b38eca104a1d6c3ad0766104a063c655009e40d406390bd1e16013c85d90eb00e22074479886f113a3b8432c90d71dd20e2c13b8ef2913b3c2c133824b8f563bca063d0bb0cea031c1258ee1113a3bcc027867504ee3ba432c8071004a42ac27d90bf0915196632c8655103a23cc437824305aa0b7c78390f78e8643c244ec0c721c5092e88182271e02013c035824a818f013c85d86750cb21954875903b00e2205c40f881d102a247c45488f3123a200c45c886f113a20e424d8567018e3b8412190f72051031e88190eb04c63ba487d86750cb21d843ce8383048e0ed473f817b018e039c726855f0f160d2c23383d8a177195402790bb206b1ab43558ee11e1642f48759034a177013c782867d1e1219d432a910d1e0242ec40f88a9117243547858761220d42ee85d8000a20f195440f881d115223cc45c886f093643742b3856d220e3b82886c04f21d612ec2ad8071091a3f9c40f803f115222e424d85670b7e182427e89118bce193a45ad0e31de520ee2b183730f150016027856d093622c445a891d1222205441d8004a20b393482dc1811d3901de352905a80eb1b24384400180ea000403b50f78e861d448828f06a1e31b243914fd9833a3f6238ac7430d521c8a2c2cf030e2a1612125c19300ea207c40e88a911e622e444190f104aa098c12582d51dd240ac36150f1a1aa3c2c35683b51cfe15b424d869f1e0e1d0c36482470e4540ae39290f08e2b1a0c87b8ef304ce3b8438a8025005242ac8758e4d1e0213ec247856321c11c563538223009e443412182d500e240ec40b881f102a247c454891d120222e48158f0b0d564374336875f0cba1c54783910f8e861c8a886c04f10e2219c454891d1172205424d807500e2166c885d0eb1e0143de02787c31e0243ac038881f103a205445488f3123a22e443790f71dc21a9c8158f0b0d5643f486e50f7809e1f0c78090eb00e220744798883113a1a0c11386ad21ee0e0c1e6825504c60b5477483190e4a40a287bd0f721c9442685b8704a1ef098c774910921ee05b40bd81871cfe39342bd8fd8a213098c77483b51cfe05ec87b51078f3a0ed473f510585be3ba2881c2671de544063d48f0aa1ff211442850ef852a104a0eec1dd0251438e3e18f008b0b3c14781804f21c643ac038881f103a22a447988b910de16141c190d71dc243bc77983a7074a3c2c8548e7ea1df013c78190eb00e2207c45488b921de39fc854817b103a23cc43785850706435c770889d1e163c0c1c1826321ee3ba287cd0f907b143a602190e8a1ef1edc2338f0907b21a143b0834b21eb156c3c550ef809e43ac038881d11e621bc2c2838321ae3b8444190f521cb1eac78550d784461a9c1224585809e43ac038881d11e6220c437881f115222e440b891f100601ac2c28e7f21523c2c87b8ee104461a9c86b82450936090c774813705aa0b7416f800d1c3e3c1c04287dd0fb608040714585903a23cc4418815123a161477981a521fe43bc87250ff903a23cc441886f21ea15ec770816704461a9c86b801d04863ba416a82dd01ba387a2c2d0ff1e161a8c81587a51dc23c2434282631dd243e4356822704c63ba412a82d506321c942c286c2a1ff1aac2bd879d21fb1d8487dc7b71e1143e62328e9c818f04ec00681eb010a031c0718e1ea1ef1ab4113825504c6099c16a8ee921e63bca87ac6ad044e099c1da8ef304aa098c16a8ee921e71cdc878c467063143ae012802921d543be353881f115222e424d856702ca43b622f86330fc943ae726855d0d0e43a625d848ca0a7088c0bd838920a601d2873c18d1d39438e78087c31de6438c872c2671dc1438e78090e32179435e35586a70446205c40f881d21ae247c45488f30e96240445c886f1e0e4374363875f0cb9438e355804f217601d440f881d115223cc45c886f21ba1d84870c7b51e11437e16e8242a1bb088c353824509360e0c2b3879ca1b70b5407150d78d4e088c40b881f103a247c45488f3120222e4437849b0486159c16a90d6a17b3c040278f0b21aa22c448e88152179436645b90c30485435e3ce866d0ebe1c8c32e86c71e0d080e74e8f01018614240658f070fba1944101863f137d4356351856b0935434e22f86330401434600786910ab61232867c91d102a01ca866c55d0245)) (q (ReplayFast.packedGroup 6 0x39fc0238f031de644d443888a91172001435486ab1e0e3c2c28485710939001606280051dd103160b08d7904f23c0a002cef321ca3c0c06280c702c235e4023805f1cfe0184770913510ce247443e88711152244c02e8e1f05ba1a9c00d8005093e3c0c36190fd0e4a19cc36287171e0e1d0c8798f0482c3031c0238005093e3c0c2548f0121d643443a88f091c9a058434b86ad0d521aac7708f071e16088c3d28ef3206a40ac7744161800a12a478080c71e061d4472690eb008e058481a82671dd23b8435383191e160e0473f80631c3e227c4714319818e011c00284a91e023c0c24f86870d86058481a8ee904ce3b8435387db001e12342a8848b0c1e43447848cdb063239fc031857b06d2387c2e281eb0c5a42942f7808709d6375218cc6a704461c9426c87511c9a43ac66d817120aa090c16f8f070e863c1433e87cd121a37542758318921b0a9c03686e7102e247c48650558ea239340b890eb04951f6e0d287da82c3031c002849f09523c048688f090f6e3bca063c0051e06031c0b08f01095209ec6bc4161a06a0582416c91d105940d613b8f0282c33c0c13d8ee91e0635e402790eb0ea239340b086970d5a1aa47708f07044640ae16f8243113f219c48e88151d3a06040364381809e05c4073838082c33ba46bc889f034a3c0c002849f0d0e099c77086a704461b0c39287511c9a43ac0278cdb1d3a0604036881d11e621bc44188e30486387c16f8f070e863c14235831b054e375401f848b091a183c275855102c207ec2f74a99a07e0c5a480c0e305aa0c5a1b4c1a506d10586353822321ae090c1c182d502c222d600e80e287030e442b8838121ad227e02780051e06127c34386c304ce3b8435387db9cfe3c0c3a88e4d02e2099c77082230e4a1a1c8758005093e336c74e806d20aa207478588f310de220c12182df1e0e1d0c782846b06360a9c6ea803f0916123430784eb0aa20c663ed85ee818f031c45a413f84460c62063cf03027e031c13c8d78818f3c0c3a880c69133156c2e147518d0e227a063c0c71dc23c0c77990eb00b639340c387510d563c2c12580768ea3031c77088991cfe3c0c00286871de643ac09f805b093e1b0c3a587511e0e3c14363806d0d4e016c1118817103a247c479890110de01dc86b8f0b070615ec3ce875f0ec2197433e8f0891333c0c77990eb00b644d40bd824b90ce247440a806c827f031c09f8d7904963bcc002849f21ca068c2bd85c30b8a181c12ac62b0c9d092e002849f018e3b8402d8ef31dd239fc89a8867123a22641c4813f1af244c47268173215e3c241ad90f8827f01ac13e40c79e06092c78080c7009e04fa125c0051e0612a409f40c79e06098c7748ef3018e09541258f0a913f15748744469925a227c1fe42559e061ab4002849f0af60ed43ce866304d21b0c6bc90eb04aa01b40b681870b86157472642558d5a089c1da825505aa20744798883205504fe1348d78818f3ba478182691cfe3c0c35682271de635e4875817b0d0e40a40368817103a205448f88f3123a20d44418839018e43a409f838304aa0b54815413f9cfe39340738ef31af205ec002849f027e159c0d785c2818f15242ae855b1c9a3c2407390b4818b1a1487d4005818e3c0c062827b0009001e2298474800b3c0c06380c51af211a477086a7153200140039034a1631b44391400780c6387c02388e310ce247440a807121d6001c780503584ee3ba2471c22321bd00166bc8e7f215a11a473f8ee1018a011c85886a71e0215b424d88b1123a238c40a8d79000a01bc1c880291e16393481a8e9ca16335e4875804700e6207c40e88a911e622e443780471cfe42a478586ab08d23b843538a990446031413b824321ba3ba416a866d05be3c1c39186c112fd2a660b684691dc21a9c6bc80c5008e2a640d2814d033a3c04726802900de207c45488b90936449c8704a9982da11a477086a71af203140238e7f15323c042b6849b116224744718e9d0362440481acf010c7e16a43da85491e121a141b9906e953305b4875806f1cfe207c45488b921523c2c35586a709362074479886f1d3a088c13b83ed21ae090c86e8ee902720b5416f866d1e0e1c8c3ee87db0d8208042358b4488d3099c062c0c51de6438c03c806100ba017c73f8ef3098e42c47708ef31cfe0e2470f8aaf04f23ba416e91191531080e2b69120818b35e410188b51de6011c062806700c63b8470f90eb21ce1a9c84e807305aa0b74173881f103a3ba478388a911e61d2c35488b910de126c03b90d70ace3c2c1c187230cda1e72062d0eb1de6011c73f8469018a3b82234c17b226d03167798e7f02f643ac023800f0032019470f8e9d03da01bc40c80c5122e216c2ae8123039211a410c49518d06200e36487430e1104f634f8509093103160238817103e205448f88a9123a200c45c883921523c2c25d8e4d01ce019470f86ad008e2544888800d0ec20934124879d1532159c062813c8407011c899806700c63b847798d791c3e40d478091071e161a9c111816d0002207c40e88a911e622e44378f370406090a81ac6a7044605b4875909d00e60b5416e82e7103e20747748f07115223cc81a86a90e9622e44378f0b21ba44e63368722a26744cc77984bb21c544de0399051226944ce89981b4a2431a9c8909134a267011c7798e7f02da) (ReplayFast.packedGroup 6 0x426e7798e211dd6422477150999c1a3a5c74c805521131a9c16e90859e4e3cda841c68d0915420674f87c51d4141de2518ea0a053128474f4dd780be00146eb826920ee020c0d19028a0ef375c1348fe49ffb11947fe506ba0aa1a9c826c2dd1e4d3ff623b8ab89baf41347fe800500be020c0d18dd70c7a1944518504d9ffa4134002505b8c5a3dba826c05f0106068c2508dd79dd6388423285031bad3ff613c8ffd00be020c0d18005205328ac2818e210f8a388a802c60d03c53ff613c8fe580be00147bc8fc38346020a7cdc08705ce3e4606890a304853de625084a31e193c9e45c88710485387e0f5838302c9375e7758ee305ba014c353813f04861ce44358f0f105e034404385851bad1a96352904c925b014c8524925809a427248fc459200924760e08f788aab19dc2aa45c78d3e171a101c05b0405044e02281129237089c7e1491780ce387a48ac1ab2191240e024867c91fb013447148fb80b642f2479c05b226923c63d08f2691db08847f24169831a05a2475cffd1ff123a6343902883af06ec0eb41ef837a07ba0fac1bd03e9239e30b8f9a8f9f1f243e74231844208c2117c221045d08d6110823483b306ec0ec41db8376076a0e9c1bb03a507560dd81d4915f0f147c841f7837a07da0f9c1bd03e507c60de81f08487088c1214089915e022242cc8af10b12136457884c81db23f4076482191fa208246ac8fd11f522a647e88d4903f22a440f480991e6202245bc8f3116d20ae479882a900f245440348bf922a22fa411c91b1045222648d8888914324944504825924a209245ec9251179228e49688a2912324b444848cd922e233242dc91710b5209e48f88268fff24743ff465d920619722edc8f10bb5229e47585da914b23b42ed48a391ce176a450c8e90bb50ff645383fc9067228c1fe4831914a0ff2412c8a107f903b641980ec904720c40764089904a0222410c8230111201e4108088801b201c00647ff8ffe0032404c80900194156353805b2083140c24c50358382447209ec055027940ae2d59098a00f016c86b465989521962800c22721013e7e1129084846719fc1194f3780b63cda785c62b21113c2631390009e0f113c7cf484b8382212a07cc1c501f10a5e114829683c307040f041e38382078a0f4c1c103d108fe112823e869308ac1a441ff838607fa0fec1c303f90ad611482b49e0b11648034f039dd63b8c71082dd1e03279c4f5849113c53bce02a805b1c313ba6279848a9dc315042bf42d38282008a166c2cd08060b4a73fc0fb036523be2ed83fd1cfe23ba74ec6c90e09161634685849cff23f44534e4d8532028a70fc0ef1c3d21c645488709c3f0ed40b3490b89aa13f2002c0050f7e3c0400290cb215e242a6ead0410d7135e64848cdb8e7a1ae25eec01d01b92efe35786c90ce5244e00880dc921b430435c470f8c2e1c3a458d0cf1161242e6bc800509560c62468c8f7113b2494468486d9f1e11b218cc31910da3c0243ec6b3074e3f2a41cd0110bde207607b85468ac3158484147178e521ae2122c22304890da6111869d22150c66002831906d215ec86343699cfe35e418c8567215a0da215ac6cd05690da6002869b1af2013c44e849a863320e443e831907521c5c43e80c106d1171e111813d05ce436218cc3191dd221f412f8ee11cfe35e48568e7f103a21f46bc804f000a01cc01485c6903b088c6bc804f000a1a6c40e88f310de426c12183830e2e0b5478382e71c3e030406f4717800a1abc38b489f8d5e43c2441c067044e0ed4835487d800a1f047794319863221b63df800490cf00a40c48072907715b424d4835844642e233ec69d11c50c6618c8f008b8f393486587610d2220ea18cc30b000a1ad414383191cfe06941408067044e35e466d869b0956013c2e3867d106a159c2d6849b1162247440a905b1c9a03bc0219009004601c485581df011e15da41ac67d074a0694033886c8cfb171c027800509561a6c1d281a500ce19f424d856702ce059400e801301ca03bc07a81eb1c9a00a40398817103e206448f88a9122e20d4485885b1d3a219c2e0863508d60872433c00519b615242ad847b020e042478481c903960d2c33c8dd507de1ae405f84510e6a10ac78282bb0825171e027800509561a6c1d281a500ce089c66d886710fa159c24d88b1123a205482d8e4d01de01c4012855d0912008c2e390090c121c3a43ec1a510db059c077910490cf013c00284ab0d360e940d2806719b619f4557849b0ace1e4436285c50b86059c0b28f0b0c0e004c07b862d0d661e742f78663224613ac24543199af242b418c48399e161e9c00243198632127c6bc804b0616001435a828705021a6c33e90a909363c2c2b386b3074e1c5a3d2c81f20ee1ae218ccd790616001435a828705020c641c187a48fb741dc40f47a58096001434d84ab0cfa42a424d8f0b0ace1acc38bcfcb21951b160d5855d0b8519f600284ab1139155639a86b88633155472680e70052012c002869b09560c6403983eb07da0f9440b881f102a3a745ee8bbf123e22a448e8835117220e4854849b02763c2c2b382070d663f2c08387731e1115560d58319809600142558aaf074e3c2c44e90a882c3207418b88f31105031e2aa85ee818b015c43640059e0605846bc827b018e05846bc80611dc21a9c02e8e1f00be))) (q (q (ReplayFast.packedGroup 6 0x2a9e062849f000a1efc5dc8b990cf91b1606286c511971efc25e8e208d8b0014062807f0102127c55386c51dba140c46584bd2136374e2d28595130d1b16002850301021efc34e86c5070605940f58fc3177312f477546c5893e420203fc0c5093e001413a807f0d8a388c7728ef70a060e2a09ac13510091b1613a86c500fe03140028bb904ea1f0476f4bb980a209d424f84bd17723bd428188fb0b8e420477f8efb07061abc3dc8fcb1df92ee60288369173321bc45b905480ff09d403f8ac99c461b163e08e1c80ff09d4062807f1d0639f425e87c51d01149622f81778c663dba03fc17704ea031403d8081093e001425e807f1dca3bdc786850321020e0c0b380ef1c9e062c4c1407f84ea01ec040807f093e00143628edf0a061a6c82a908120460e0c4828167003a15e42928ef88d8b12f436287c51dc51b1625e807b010201fc24f80050d4e1f1428190552102408c1c1890502ce00742bc8f0f0a4b19dc39986b882ef09d40628081093e001429287c11dbe05dc6e945259dca05dc6ec41b38d9242ca0bbc053010e140c82a908111660e0c417816503d6033a087c38302cd0316292810f018a1b140d98e0904ca098470d8e1d1c1a05dc7fe4899a07a148a362c0c5021e14943628ac9113209ec70c8e091c3a0e2470d8e0d02ee1194557911315712b26002810f0a4a0314362889904f6140c5dc8b9904f63b7c84c817715912e6602a908907163b9a44cc2790d8b06cc5cc827f0a4a3824062810f1c1a22640b781791c061b147104acd8266126a44cce09159a15b444c8e20973306cc29280c5021e382413a8e1d12fe05dc7064aa78a062ee20d9cfc7018b00145cc80c51c3209a485640c58a4a2e647048005021e06cc85687511c0642bc71286a704f638741be817306b603142488aa697332e641348b990366043c292826504c2001485590b51f3641dc0bb81ed08ca1714779847714f138e601c86870915375e1738b3097332e640d9810f0a4a001471c827b1bae3b7c74b85031c3d375e2818e3904f609e4857875106fa1a9c6eb8e1f1c7e39e47514dd79dce375c7e14e3984f639f473490af0ea238e4742837d030625e25ccc0051dde14947cd8b9904ea42ac83b86a703da140c7e14eef89463b925ccc005216a14947cd810f07122e6485a4e7982e644b25cccf9b20ee05dc0f6897b173225ca70fc1771305306e16e8f90836700140d984a11c4106ce0d98e1f000906ce0028525021e431c851902903da428c81481771ef225cc13c81fd03661144232897c821f306c0d68e791c3a3834292810f1dde098488b8e1a9ddf06b470e8e0d1c1238641c48eef222a386a777c1ad1c3a3bbc13c8e229ddf1eec8578e249cf710b47b14c1b9cf214947048e210ada043c0028e0d0c7a194460d4e79821e3f1a5dcce7900a6422473d4b9988ae07f21c5c3892101043e002810f071506ce2508eea82372ee409c8b98821f043c0198005036606a40d38f79218e1a1c246811b000a1494851902903da432c0fe8451219d06ce08780330a4a00140d981ad215e0df47888687091a16e47818e3f1d363a8c2818eee9e07435c0f68f0321b318cc0ff50d786fa3a1428189fa9e2306cc8578525000a06b41be90b51f3641dc0f68f1103fa114400290cf8a0643264fd83d314393c462518f108367149400281b31c3f09ec7bc4da78c2e078a087c039021e387c6d390c9035206b48578e031c1a3874712837d03960d6c580903503c6185c24450c99c3e043c71085251c1241a62b68a2ea08b21642ed4fc7a0620012742ce391cfa0d6c7424ef38c5a07fa743c0e7005a021c4024e1f800a043c81848ff8ac623fa087c005021e0e2e2508e21035a42bc70e87b71c49043e03c810e868f292c3f78a1c821f3bcc1348ef300721a1c246848b0c1e149400290c9021e06a40d690af208a16e41c586a90d861d0c27e86cf09aa41a43398023068e03e21c5c37d000a41a47e38f031bae3a1c1c580530d4e1aac28186c31c3e27ec39282dd07a604fa7e3c1fd03fe101c20485e701f23f1a834c9430a2a251a781c9b90a2a26fa1c5c3bd1bae3a1c1c585031419043e8648ef300721a1c245848d0a4a09ec00290a30c1e40a40d981ed021e432c0fe81ff20d2102422d85e7012a3c0c011863d128d432e00289b90a2a19444df50c984f23bca863c4a11de9428e2508e809e233c44727850306b62cda7f2c4d501293e6e2518e829de700142518f79215a06a40d690af0a06393c85a837d1e223bbe1ad89fa9d0f39e40f68e969baf39f40f68e9a87170e241c58e868a4b00e40028dd71dde09e4134827b1dce3b7c70e86a700a60b7428182431f8621ac41788cd01a21a1c043848b1ba6136427d8ef91d361ce4292813e9ddf017c0028dd71fca3bbc04148999c4622643d98e2489d7023c2758fec9ddf06848188e1c8a4b083c2924e1f9c363b747778dd100a63e6a465c8cb1c46386439f90a31e6d232e70f85271196408c7798f371dc93bce77990bd8d36126233ec0530cf942e634e82429c3f1cfc77286a71f86387c84050b589463bda856c4a31c4542ae2518eeca14b1a6c39f8499214740f42934fc380a60b7412190a301a5375e02f8fc31bad420679b90bb200d375e0028dd72101427634186c2a103420470690290a06426613c82692131420602f8fc32101) (ReplayFast.packedGroup 6 0x3d14261826f1e2a13cc24480bb0aba0a64733803111d9336e4828cda898f015c019800d01a63cd40d68083097a003202bc0d31e6a3a847908e01098e3a54137827b04ca3c547ab8f19054600bc34e805711da217407088e31c6e017477d849f1cd13bee0698f3504ca3c647508f21098e3a5402b827b1eae1a741378f151c0200bc15188ed10ba03844718e3700ba090c16a800d035a3bde4898082898f38040698f351d423c84137827b04ca3c547ab8f190cf61a7477a885d1f9a0384483867d1c6e131c7a28e258e7e128c35c44c7801a130c71240d3801a3b9c26380d31d2a0d6e01c8e7e81a704b47508f2101a6380477383c304e609a478a82cd1e320ef415183891391034e069800d1dce131c1e1803304d23c641398e7f1d2a0ef41c490af0d0e1d448178f5d1cce0df42dc835b02e62a8273fc1a3203d034e7738e7f1e8a00342638efb1c6e140c7508f211dee09a478c805305ba238c435886f105e22dc06985c50ace127277dc00d1dce131c77b8ea11e42017477d803304d2020c8988ed704e63c640b681a31cce119478a8e9506ae0e24777900d07b13bee02e8ea11cfe3d140068ee7098e3bec1398f211c023c5416682a3139a14544eb4efb801a3b9c26391311cce0f0c8578f5d04e60d6c1be89fa9cff3bec78c800d1dce131c7508f210f6e3d743428e7f05be3d6c77ec6a90e921b0a73fcea11e423b9c00684c70f6e3d743428e7f1df63c6402d8ed708ca3bdc09f4e7f8e4a1cbc73f86c281a700340d180d29df709a4773490d921a126277cc05d011638fa77bcef70d363d5a77bc6a704d23c6277ac02f05462c22779c3570469389602d805f001a068c7508f2101060044012803700663c5470082a31612389442e4eef80ae0e241224eed801a19e48578f5c9dc71534453c8d3114d3a062188f969cff1aa47ad4e7d9cfa3d42564cfcd120e1ae2431c5e50c95003601c800c8343072c4c8400d9ea2003443181a0906f072c71f808b1c01068641b8f57159206843e18f34906b1a9c41a4ac980be12fc04148379e2a00e474081a10cf6129c34d805f1d423c8404182651e32016c25c8f450e7e1b1441b86b890c7218c7a848379c6e2414811810f0ace126a2c1c511130501462798f44801b3a542c18e37001a38047a88837159215b402880331d423c8416e86a71cfe3d5c826817f1dbf3d143438ee89cff1a9c2538f27093520de74a856d1c6e01447508f21093e20dc7ab869b093622e44388e7f11c63c6273fc8371eae099474048379d2a38dc2628edf1e89160e0068e011d2a3d442c1883715933c6413282691dc520de24f8057011601742b686a7093622e44388ac88b073d4474a87c31e6a09ec7ab8583094e41a20bfc56d0942126a006ce951ea2003471b817f106e218e13782731dc520de02e80971d423c8478a82cd005e0a8c4e68039010605b473f8f3504f6069c7ab8ed71cce23b40e585a101ce218c41b81069cff05b401c8e7f11fe1ef47ae4e7f87863c5473380e706ae271c117837d10c61a4441b848d0a9204220bfc00d1c6e3d44040849f00ba3a547508f211cfe3c640bf8f3504de09ec78a8f57005e0a8c4768e6910b93bae39f8f4482ff0f0c0bf8389077a25ea73fc0971d423c84132825b1e6a3c54166817f03ff0a8c4ba400d801a020474a8f510b0615b44c381791dad003600681fe977328bc4bf8131136907fe7a8858303fe28bc2cd897e83ff3a542538bb91eae09ec79a400d9d423c840618e951ea2003473381a71dae3cd423281ed03fe11dc4d9459388120b3a0ffc1fd03fe3bcc22886311432288c2c98a20801b3a8479080871d2a0144073802d1cfe3b5c0e5826f1e2a088415180a310520032069ce9501a63b5a773c7c11ead3b967e683c904693b8e7408f569dbf04b42c485030ada160c5224edd906e218a751c7bf1ea13a8613c8f5704ea3a7e3e08f349d371eec7ae4e97822e10cc30b8f629d0b1f147a84e8385ea41ca740c7c51e6939f63dc8f5c86a3205c40a8fcd01c208d45848243048a10741a88289088e209473cc8930729043e0708e3f200e00740874e698d4e016c11180e1204638fc803849b010a04dc3ff4e4f8d4e016c16f8501210938fe353805b1c4b0384564d0bf048520ee17d85598d623f02063c559018d031607381730275016602c883a80ff031403f826904ca2b22711c4131c430aec3668be89c3f015409e82e1223d2ee62b68bb89c3b03bc7ed4e1b867a0dda704c3450a85245e14a8672818b01fc13280c5122e3a6c70484c70f863a7a704ce9b0f823a8244cc8990931245e002850300fe031424f826904c2020470d8e1d1dee382448b87ab1e25387602a85030c82429270dceed0f823b9a70cc563091d382670f8e82922f245c72781831305380e3688be9811a0a5a069c05101a52b7e2d2859515bd034e0f680d28a433cdc81e8520977305fc4c34b998ada2912477c4590825073e0e781d111dd2a9e5ab812f17d1232e30587d08a4f0e740b3436980ae0da203fc0c5093e01fc263827904f6149c76f87c31dc5149e2938e1d0f863882293c00500a6149c8358eea8a4f001436287c31dcd01fe062849f000a01fc2938e231dca3bb4362c05320d5149e06288cb000a031403f86c50102127c0288aa71dba1cfc281869b093222cc4668527097a426c2b685a5130d)) (q (ReplayFast.packedGroup 6 0x2b642888ae0819b00fc244400b801a367c80f8f211c6e12ac34d800b1ea2033401580271e2a380412c90fb1e6a13cc7758898819b1a6c0068d9f095638dc81d85031e8a12d406686750cf619e478a90cb1eb903360068d9f09561a6c71b8049203e3c8403883bf1af1002e0068d9f09561a6c71b8049203e3c8477d88152046016474a80670932140c7a2849b0ace20b440b8fcd02261ac43e28f3504b20e9478a8fc11fb2088401588ed21f20b5473382991c0206242c7803f09e6041c072800b019a07ac0b54e85801a367c71b901f1e42012439290e921c63c5412c8f351d0a22660068d9f0092438c78a80450d2a1a6c25590fb09b23a6c24684b51e8a140c44c4e9b8ab63a6a87dc00d1b3e3f3c87984b50aba3d147338503005240ea083cfd1100a041c04281c9017d3bee0068d9f00e2000401581931df63c5287cc67b1de943ce34a8045091d43ae0478feca1d31c940068d9f00923d5c36086bf04ba099c78a8f350056119c777881710323f344408f0d06363d741518e01007e12342ad8f26a1cf11ac76b50e591020c5a871c69b095600ac33d90bea1c31b4414b501fa03e098c7ab50dfa0823d12856c02b00e1407e12f8e9e9eb70efc4848113001a367c255869b0d721f143928f510e46157c38bc66d0cc21e2a089c717001a367c027800d1b3e044c70090ad12120efc86e49138cf61a643968ac91de91c5e7ad90ad12263d5c80f8f150cf61c5a86bc027219f0124038508981de0dbc093501f9eb6244c7ab872921ae3d4484483bf121242b40898e011eb6244c7ab8699001a367c867901ea1af422440a80e11eb6244c7ab800d1b3e437c78c804d106a435a86fc9131eae1f1477d5089801a367c02790ad001a367c0899088a1bb009c038501fa03e3d1286bcf210f8a09ac79a50cfa15a3d6c4898f570d321ae433a86791eba12d4865c55b218f011424640d381a601ca395c0270d321cac85fc7a500e142d600684ab1b3d42b60068d9f122612ac7ab411392263d5c0068d9f0956044a76ecedd046942961df8000a13700340388d9e9d4300347508d9e9df7096479a49159e6a064c0004113807e044a3accea100e5044e0068d9f009e3d6c4898f570d32044c71b85c70a123c6481d8f5b1c6e14244898f57001a367c015909b1e2a3d143958a4904ae1d62089cf5b12263d5c34c800d1b3e022c76b8efb1e8a2454852802b00523c54733869509e63ba483384b502263d4403180591d2942960068d9f009e244c7ab8ed71df63d148528e67030201cc40b8fcd09e6419c8388299086e23b47b18f150c261a5424750a59dae245477d8f45011642948568f51096a23fa856c00d1b3e013c7ad89131eae1a640c7805900e63a5440a806301de38fc78c8227004542964898f571df63d7485290ab8f723d42852cf4509e612d4851c55d1fe11c5e34c8716922b3bec7a2800d1b3e013c7ad89131eae1a6445c88b7103e242484d8073031a05d40c0818f1e6a3a547338f5101de24547ae86790e2d426e4898f57001a367c01580291e2a399c34a84f31dd2123c25a8e7d8ac639f277dc00d1b3e013c7ad89131eae1a643958501121a3bec24c86750cf200a44598f5d1cce23342b1852309b2123a84cc26b1f223cd2486c6990e5614044864edf8d0e12dc774491392263c847ad800d1b3e013c76f84c7095238047a880270ea2399c84c8817102a3f3407088351e32097478a82a3045e0d5c84050998ea2399c0068d9f1c02009c750806c9dbf3d6c34f800d1b3e013c4898f210d0e3b7c78c82df1c9e090c7a2886f096e0efc774908980e2009c7004edf9eb61a7c0068d9f009e244c12e8f15211200ac76f8f44a1131a1c25b8ee91c023c840068d9f1e2a00ac03888171f9a0a8c77a822f0d02099c7ae8f3506ae399c842c04311fd3ba601f8ee8914b17ec29d84e1117e2292840c2671e6941de3408ef4a0d700346cf84af0ea23d42826c25d1e293f1e15180a69f3700346cf802b04e23c52786c35920993bbe0068d9f00da064c0c38f510ea2399a489cf5b1f8e3e6c700826d04ee098c78a8f351e321a8478689131c6e021c173824310d620bc28480d09227127c0068d9f004e3f1c2548f510d0e1d447338357030e01b440b88151f9a038411a82431dde1a0416a8e951eba018c2ad891309193c367ad82631e3209dc79a800d1b3e3e6c70080271f8e3c3471b8f5b0d4200346cf807120a6205474a80e104860b5406f81fb03f21fa2786c6a1004e3c32826c681046940f67e18072a0531a7c80fc0271dbd403626986d29ffb0cf41dd4fc7801a367c02682631e313b7676e81089f87063c76b4f9b84ee3cd47c88f5b04c63c64350800d1b3e01341368f1504ee3cd47e182431dde0b541738e951f3638da7e1c00d1b3e00ac12544c7807e131a7cdc06320e53e460068d9f1ef3063476b4f278f863d42789c2d521093c4630587d69e1f21bc1df80709e1b0b9c781c0711dff41441214efb9eb600346cf8eed8d3e3b7e280903a9d43060476b4e698566104a458c69f009e009c28088b10931131e0068d9f093e129476f40578092015a261c00d1b3e034e0ba8ed680af22c409e400d81a63cd4006869b00ad00360698f35001a015e13d8f56801b015c019800d01a63cd47508f211dda131c00b806100ba3c6471b867d10d203847e689051c4a) (q (ReplayFast.packedGroup 6 0xf3410c421f8016018c00e8e3e8193002c03184c31e2a00346cf8f570956426c40a80e10d36408c24d80511036226c40c885b102e209c089883b05f6095c12c8f211e6a032473384c31e2a3d5c3dd8f5d0d260e0c00580631dae11941ec834b043e11940e5821903d6038c00880851c9a08fa064c4c31e2a3d5c12c8f350f763d7434982570016018c112804106ea03bc11f83b10ac641841678437025101462b384c31e2a00346cf88731d463a540288259019101462618f15001a426478c8285200e0e0c7ec80509d4700346cf817b02663cd480382591e3121ce005806500c63c6474a8133200d130e7ab800b0186044c388800d1b3e34dc69d822d0056013c255887300ca3c64140830b1c6e130c0394e378cf600ac40b88151f9a0384476823521721074144882e8987002c03184c31d2921ce0068d9f1eae12ac34d804f001638dc7008ea11d463c64439885d10ca038481183bf200e126c000856702da04cc0878e949d4700346cf804f09563a84790800b02261ac417d825f1e6a3a8c7bc80009d4700346cf867b0056205c7e682351e1a403c1a58f5d1eb6399a750c02b208643e271bc00d045a002c089808b1d060a0447fc2fb01b922ce006903d1b3d21ce7ab800d1b3e00ac476829d055219ec11a81130016030c3888d371a760134787882f8d3a013485c8245066a111c290c2eb10f220c219dc03b01750b9620e8335088e0a24419889507920e5210fd0731c0107460c7821d043e07dc0e8904481d7002c0068d9f0116038c76b81eb031e0872067c62b0fc903267bc8f3480a33a84733400b8192002c78c800d1b3e38dc0248d371a7603ac700833b1ea21d442ae8f57019e3c5401582e500e2127c25880511fe10b9633d802b0d3a012440b88151f9a03844768235120642e41228335083a0b8c172850788d221cc15740cf80163c64064804306763d443a88f570d3a15740758e01001a367c71b80490d2a43cc24684d909e6127c7a290550a0622cc45c903b0a4220bc40f8003019e00041068ed6867703ac70080c90a0e3d5c76f8f4520d60cea283c00d1b3e12cc19dc33b001a367c7e1800086770cec40a902301d63804064800b1e3238dc76f8f4520d64152075c0c9008603ac7ab850711fe3d7485580eb1eae0324021850711fe3d7433c800b1e321a740068d9f1c6e021c01380490226157424684890cbe198434a84d91e2a3a8c40b886900e2090c47e84b105aa3c847a2874d0e453a8e0068d9f004e209c7e680a51e1a08d40e48f35069606ac092450780163c640068d9f1c6e127c86b88152046141c7a884b520aa3d12411c6692271141e075833b8f7e3d5a075ce37001a367c01380c900163c643a88f510d4e12a407584b71e8a0bde281903a81d703243a88f51001a367c254800b1e321a9c3438e37010e009c02180fb0446012469b8d3b0916136486b8817102a209c40280e12046029c0528243200e016424d842305c60b9419d8569104620ca064ce67001a367c0648f35030e002c78c80291c6e01240758f4500da2054070850711c63c8417b8ee705050bde0068d9f005201240c3806d1d46205481188171f9a044c354826d1e2a0d5c11a867505ed141e00586a71e3103ae2838f211cce03ac0068d9f01923cd40c380291c6e01240368efb1dce3c5277dc8171f9a044c8078f570d52425a773c26d1dcd3a8e089874b1dcd3a161ab822e8a0f399c0068d9f01923cd40c3800b1e3200a471b804900da205407081dc81d7044c3a687491e423bec7ab40c99cce3a147ab8ea30b123a147ab800b1e321a740068d9f078600a41118e37009242d4038881501c242e412282e5019103a634a90c6819300a40248071102a408c40b903b0936141c064880501ce03ac07483951f633ec42b94efb80163c640068d9f005238dc777c0490cfa21bc1df8eeb895601c2742c00d1b3e00a40058f191c6e012408986a90d4e09dc79088e310de0efc0388d79894a3d14570c749212d077635388e28017002c7ab81dd21010eae340835d00da07fe42f823483bb002c7ab8e85001a367c71b901f1e42044c3588d791e2a077474a817b15c107760068d9f1ef2019c0058f57001a367c80f8f211af23c540158e3700923bbc40b8fcd1e1a3d7434281dd1d0a044c358822707560d2c1ab8e6701de0ec470082cd03fd3a6e3188f6e9af3002c12e8f5683bb002c7ab8e851c6e407c79081130d6205b40ee8e9504ce3cd48268ae1801a367c343804900560eac1ab8eef06b2399c40a8f5d0ea2158c02190231ea2123424f84b71e8a15b4281849683bb05b40058f571d0a00346cf8e37203e3c8408986b1044e012403382671e6a07747e0825d05aa3c54015806d102e20647e688811e1a3d7434283ab06960d5c73380ef1dae119418a82a30762380256cc41311331d941a443b18076158c011848f015a04a21d5c00d1b3e00ac024806d102e3f347868f5d0d0a20548118235045e19541518e011dbe3d1417bc6c3001a367c024849f208107760058f5702da3a1471b81130d620774826800d1b3e0124015806d102e20547e69023046a195433a86c3096e127c86f41dd87560ec474281130d6234e40ee841305ee42c20eec14308060d2c0058f5704ce3cd403382270d0e097478a835906ae3d7473380430ac607740118fe5091d077601d81dc820f) (ReplayFast.packedGroup 6 0xf8c23940e5809a12a43538073206e126a069c19b20f903264c18977019625ca05ac04900d9014642f8000801b00ec09481c103be17ba005c05100161a9c78c826304ce3c840758112801707e410e82190436002c05a8051018600346cf8d371a76032474a80e51e42031408982671e32034c09ac221102e20547e680e120462c24803849909360a8414d838f071a04dc418880509a2201a089c00b001a367c05a821d043607e410c8e9501ca3c840628e01011608b4089827d021b019447f40e580a2098c13b80e51e323cd440a80e111e503260fc82190436044c00580b500a2030c3888d371a76018c0648817102a3f340708b09046a03ac20e8f2104c609dc7418f191e6a38048038243069a0a741c3852081d7044c005810d0192205407081d101d6399c03181f9043a086410d80b500a200346cf8d39018a380404580e303f600ec34384eb026907e60758e670432043434090851eb9032610e80c881cb087410d805104ee039479a40c984360322075c219043602d4028800d1b3e34dc69d821d05163cd41338f190d4e07e407583510eb103ae075810d0226014435486750d8507e60758113021a014410e821b016a1aa40068d9f02e20af2075c2c30226002c028828b1e6a099c78c86a704ee3c8410e82190442086c05a80c3001a367c69b8d3b0e4a1d247a28071207604fc40b8815103213fc16b82db01c22204803831b05460a8407580e7071a2014403883081d703ac7a8810d00a20a2c79a82671e321a9c10e80b5043600346cf8071102a408c24d8567043234dc69d8e9506a2069434081f90b8503ae005805105163cd413b8f2104320b0c0068d9f02261d247a28725043a02d410d80711032220418d82a31c02216c40a902304ce3c64353813f05aa016431d8e9500c603aa161c05105163cd413b90e71e410af6039881501c2074415bc7230cc21b0a145c21d043208b410d81130016043405a80510d5200346cf8357030e01cc40b881b1f9a226c78682351eba19d41458f7300a2044c3a584671e410a2e1e186a907b20e0c0e786c30e9609f210ec11300a21aa40068d791b3d086608980510d5200346cf8d7900a23c541388f35001a367c10e8e67030e002c12e8f190d4e09b4790821b016a426c492881510320b54070902310b6401c479849b07063a542b382b300c607ac76b8465106e086210ec04100160434028825d1e321a9c1388f350d12086c05a800d1b3e34e43a8848d1ea212a40c9909b0406249440a8e9505aa0384811806301de401c24d8fd70706159c04982b303f6158210dc00b00a200346cf8025005600a40138f9b1e2a399c7008f35044a09743a8808b098e3c647a882031d2a07360318f70826b1584246410d80a212ec7a8849f016a0434459805109763d4424f800d1b3e3e6c48a410d80a2002c0068d9f102a0384086802b0052009c7cd8f151cce380479a825d01163c644798e9500c603bc7eb410d80a2205407081d11032216c81188171f9a12dc7a284bb1ea2127c05a800b001a367c69b8d3b021a3c8409a8f3504ce09c478c8f150d4e401c79b817f0486126c1c1862309fe3a542b3856900c60acc7ec81eb1cce3b5c0c4863d043a086c18681cd045e228444988ae83a302d4005811305aa0bec78c813b8d4e090a09ac05109763c9a086c81910b6205481180e100a212dc7a284bb1ea2127c05a800b0186044c0068d9f1a6e34ec13182771e323cd435388f3200e3cdc24d8e95070e188c27f856900c63a0c7008ed70c7a0f340e840e5816a00346cf8f9100e5032605a909a818b410c77a40b5801a013c6cf4051801a367c0278050811303c41a4405189863c547ab800d1b3e01440128029004e399c7008695011202d4062848d21e606ac27984c8818b130c78a86951eae022405a836f015243ca05ac55d1cf902262618f150d2a3d5c0058113001a34e479a87bb1eba0dd42b1823f21e60afc054828500ca0222054c23f016a0492044c08b0d2a089401180f1021a08fc16182b708260bf406e4051801a367c7ab84ab0d36130c78a800b0226426c40b881510320384811910d1102126c02880c9025a01647a8808921723c6403282fb04ae09640e78f211e6a0e0c3dd8f5d0d2602a40d78ed700820dd4232823f05320c52054c00b026a07ac062813b1cce03940544135929e038c53b80850269087e870841283f3156c7ae41cf80ca20ea054c55f1f9102262618f151eae3b5c0448f1904b23a7a044cf570d3600346cf84ab09863c5484d88152046126c064856f01c2014424c8623077e242440c885b102e209c00580c302261c4469b8d3b0446401c4798447071a04e409b8f350ffe09ac268828b1e4202240e780a88113134404488211192176c1fe850b0c72118c10e40c99dae002c7ab869b001a367c25584c31e2a426c40a90230936159c74a80e101923c64803838321720b5415981eb00c6205c413881910b60efc484805103f23cd47ec8e6704d63c8415e8e01043e022c7eb421f843e3a5215ec1cb01510ace03188b502d502a60068d9f1eae12ac34d84c31e2a086410d8311061a1ae405486790b2a13647ae8f510ab643ca0fcc0e11e32401c1c1800b00c600347ab84c31e2a044c69c83c30f760a147ae8e830d26380410f816b03d607e476b83b11cce01041ba823f05660af456c43b18396))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6433b8727077e242488851138d2e1ab466f804f0cee12ac85f4c79a226256c8808ca521d21c9c11988611102442c874895b0086071c0e180e3080a104416781c118f226440e58c7ca22744342028411059e256c8808ca521d2178c2f485ed0bd63d7c0128c61187219fc584885d01c2444c6319115809a20d2889c6c70e4e318433f802516123f34483885d04420054202840f222631bc356826718d21a7c400875f0ce61a1435f8c7506f20d645b551138d32444625586b8a21b00e44ad510b85c20c5a652cce318e600941198865077e00e40218c53194a17b42f485e30bd6071c0e1910b016a038c649510b8302332281fc2df0d42013418b903f0485441e2f4840b0fcd43a688390e918e1441e15182a719c1441688282e105ba33d2882c5ed0bd2178c2f58c8305be324a87dc0e31909256e2028411059e07140e381c321f6340c632910119ae0ab4011822712b633a4119885d0d4e016c070824305aa038c4ae80cb190944060e281c71fad43ee87d81c5038e440415282a718c208940115101880a104416781c5038e43f649a8022a1f707140e38c710046089467082a3080a10441678934a1d30a9463050e79f5631620f8c13103e1402e30884352015437e05081d8a197091c1f282848dd71bac37a8672a18f14442fa80a103b2086484050b58d9e17ba858c229044e0bfa855c5f907b1426e7d4803b1f39426610a821712e1056e0aa815b00453efe1ba8fbea10317d4700507d8de61ba433950738ef21dfc339506b88ae18c40ae8200a09b19a432f878a8293115c0a481fc9ebb18c40a5820089a3266410489b280eb1d1403a44c79eba131c26850458d96135a56cc5750bdd20de29d85910a99131e26389b5106e2b6450c4f9d8c323e7281ec419061a40f2820c61908761f52733c6191ccd3efe349823e860f18647df4303860e10241814119823240d281ec289055d20de263883714313e4629d88a299f71c7480f48a58c1a193a41bc9b5098e20dc4528a2f8c1a095246bc0230cde135a452c9b51456189c2868fc90c1a3e440de89f707a618ac46b852f1452193426685b3145e11ac3f78a35087622943eb875319f5229621d8fa903ca1f5c04b8a2d0daa229280fc45d0fcd3f263068f7e9f7f045c7ce4f91898e26d47df8f909f87182c12a4fbf8c1620dc7ce81ab10093e7621d8f629f3710ec7d484f508f13e4647f8f5d898e2862325c6290b66192a41bc99b040e2862263c4c7106e3d727bcc7710ee630627b8c4531e293d9e44888849ebb0fb423b832f146521ce229846e906f131c4da8873106d3d6e36a8f26906f20dc7abc42d07da2c627a8c44f1f393d1628b8a2a90e7131c439889b885e182c3ea880511363cd621780ea9e4f10bc3eb4f1588520fa423949158b72245258cc45308e5254e3178ff690b7108c15e8775109a24ac73e44c790b6131c4da8f1512a6083458c45078512141a58cc42d038228c430681d11ec600ec229862b04aa19343f28feb0bde031c2ba8acf81e6255e3b3854692a7254c3fb8ace85370a6c1af48eb874a019c7df485b936a2c6478a8953040a255c475885a9e4310a4239495392a623ac3f58ad29e2b26d478a89b51e4228cc306842d1ff2001c3a682549e4328c4106897e9e333b9c1754b19963229b41048ace963308141068b189e2b25fc102899a9df7209444983929dcf215c43d49299cfa24a40ed4ed78a5e182412a421b8c0e086a751c32f08ed3a7e19184749d2b113c19384748bb30d84442888d08d222a42ec854c9d070a2418782ae9cfb1b8430087ce9ccf10ec3eb4e4d88760792700c4cd09c1367e29d858f0ae535e634580749a77094c83f4d378f2a1e6437b86ed0ce5131e26389b4984b0ca423b4c23865a001a610c60b087218ac22c87d70fca1f9c37888c88adf10e42b74b81846e0dda5a2c6ad0d852c6e2f384fc95d31a3424648af8f2222ba46bc7f91465204640888d695b3083c51844dd899a137253bc4490c4a04e43c881f7072a253e44a8852922b18ac14544c7898e2864103820f133628c421b860d0ff228cc29088ff8fde28d2464c6af025522d6315864a916718a432648058c5619323f8c84d11ad1a2631380cb03ed131e263842b0fe2201430587d70faa03ac37d8689113716cc7fc84530c561f943578fca900b10ac003880510e71fac51a485b8fd62c6a3f8c83708a620ec2158475065a1fc461087eb18451fc640287f1146920ee229842b106211d241bca310412266a418cfa90c320b043eb4821846e0de21a6c42b063e0d32403c5410b0120161968a328d13182c3eb87030d111d6631485b30c991d2e266850a83f3198c0fc46898a66194231cc76f0ee22f3a263c4c712fd15be30585218df61f5a263c20b14320ca40b684c70416001c50c44ff901a142a275c44d08e913464da820b12fd131e215843715d2131c108820714f5131e55c82051689130e3168f7488c71f5c36a84e087b303fc0eb43b1a1fe075a1c7c46f08120b2a1c6c4530c561f9486286af22710d4e08f8f62869b113c23a42fd8c1a39ea16dc5e50c990b0e099839485630d4c158421b8c52086a15ec41d0bf60284150c10503b50a2e303864c843b08640ed421b8b56193210cc8bf109107e6336870483bf11341ed8f6683a318347d7419b970230940508b20822718340f340eb889a) (ReplayFast.packedGroup 6 0x101481cd1010591196602790390cb1436e7d582fe8147002420881c5080a071c86d80a31fae0b2403a40a38146438c2518c4aa1c712ac05150db838a071c7eb80a30552071c0e184ab1872314c621872d054643e4430888122160c5c86d8c3aa18702844e240a3838a071c7eb80a280eb1a3403a40a385521cf487180a30f7e002486180270d36013c850807119ba0efc48486b90cea19e46729119896a13c488bc55b090d438e15480a3222e31ac39f90e2a22f07140e38fd70552028c013869b009e40ec75080050a06444e7d58c80a22302643ff50fb8cda1c32871c1c5038e3f5c861cc612143013c8714b7b810e142470f49138bd2102c3f240a398720aa40048411038a10140e38fd70592310c151867b21f2244c7e68c53120e1b245bd872501452dee34681c5038e1c242788c4b0e7e2dec4af847f00453ee6021878c80eb13c403a4d3d9a7a1ac43578cf69a7b34f43598cf49dd7013c24d4cd786ea04a264ec6c920ad255667e83818d1a1b1a154c2a907021efc68042a9870234041548955007212ac6234955855200e41c08d0105523274775802519fe311c027895500e1327633d804519ad255640b8fcd0f4e34244aa8025008a010c66b8c9d046a0d2c1ae906f1a0d25567e68025008a335c4aa82349dd71a3400442a999fe00241548c358d1a12d4363c4f109150aa61c08d01186a31940e281b9038e33f40118225044e199466b8ce9005e19ec34e86c709461ae4483890512123f3407083bf161208d4154829d12aa40bc623902921ae20ba4aac55d0ab632741ae8d068d8f0e0468081c7038a008c35b8225044e0a040e184bd0d8d0e060e281c7070225540114a8f809e064c03949559dd633fc1c080090d0631941128cd7080a0704207875109763274246855b1a0e0dfc1ae8a8f12a93bae632822519ae00bc1c08ae100123ee424f84bf188e013c775903f902a01c27dcc6830d863d7e2f4840b0e861f9a775c22719d2016c35381c5038603848118059093632b42b3816b0706401a570c1c5038e430a458c6670e19200e341874f09821b0a1c0c02500121a0c6328411080a103c022803900860b24623880309760e045708cfd116233a4361826719f20ddc775855b0f121be47f34eeb8f6e341a4adc6830e861b0a458c6a7094a40ec2818fb88703327462384110816071c0e186970d521ab43558d0519d20c04684804d070232b4458856704fa06948508383200e21bc45b849d0a1243ea458c1c50816103c0e1816302d606941dc48038086327401c8c47004a33fc0c4880312b61ab43558ce91a1215ac07248038072311c341849f08fe12dc67e88b1100634124adc039188e256c570c74f212d256e67f8cfd095e1d7e0e186c7898e32fa004c95b0012340c632903f008a00e401286c71a02335c1198865077e311c0278eea8d8f011466b8d0318ca08cc42e80e10086327401c8c47002a070c3af86c70d5a1aac0278ce91a12401c1c08077070632b467c81a521411d7e25d8c651a06335c1568c9d080a104416785ed0bc6103c27e8cfd1fce136c2ad8d0706fe0d745b446c78d0e335c681823310ba19fc1108ae11a0617b42f485e30bd63d7c68286730d8e1a7c3af503f8072311c67f84a9207d443642f806ca07f00e46238043193a33fc0c4804519ae01460288232951f072c65f4465838607762638cc6801300242028411059e256c6388025008a00e402190e919c2314465181dd08ca0094027806d0302331a241c04b02e201b2232cc71102e20547e69023161208bc87c8e850caa19d4340834b1a56344c69a848308ca3492241c4050ab6121c23c878888cb013c25481890cb2126c5478d3907ca159c89241dd807231440228ce1004a120c24081dd102e20547e69023161208bc87c8681069634ac69a84bb1a4a19643c587611a71077624f91188343021c0534009880a1044167895b001200e40ee82a70382010c61e81a11881077601c8c3881471a6c35c4009801211944ad80251f5631643d28c6f0d52028c25284a918d631b43a488e8814700943d28c6f009e01c440b88151f9a0384051825d03ba318a051cc610cfe43a45848c608013256c012800901461e94400cfab191d1e9602787350cee12ac34d90be8147013c1538025010e1e94022804319be3284110823310ba218443287ff10520efc05180fd00d91e9639a867709561a6c3d290d680130a9c232895b004a101420882cf0bda07042f1840f100208b4110867f1dea217443283bf001240fc27e804f018a01b42528d1f00860dfc64f835d15e22da404d80fd0ffd40fe6528464801319fc77a8861110220a448782a7004a40fc0538009018a127c34286a9054e1b0c39286e70fde0c6a68bc4a50952345a81fc67f004a010c81f84db09b219fc77a8865077e3f9c2ad8ca5193e345c0c484a9000140fe24f804f0189200623281c5038e3f5c1538801194b1aa45704801880a104416785ed0bc613f400284db139d1d7e3af880090ff3f3443f44658822102c2328c799f560c12232c95b220243a46528727221a31e46218465207e3352232d101221a31e4621895b194a1c9c874802522263f04888826719b2445c40c88810636119465d5119809e01c288bc025222e013c0365117830e445a888c02518860a1c66f83a51952012c888806d02e2445e0218c98a223)) (q (ReplayFast.packedGroup 6 0x104420285e30e6e09c416487070d86127c47d812b18ad1cde36486a90d060194623910f04fa23a414c8063187e01946228c4911e621ac4408389081e102c1db81c103860b5418a89970e6e26c2474c01b0d92003c20285e30e0e442c11f45b58782028c1108c3b00ca31143538063187e30e462380470bd2102c20785eb11d20a8c621827118920edc1c48b9d0e8616d462685810ada2fb25cecc45188e314c16f8a9988ce04fa474c3c10146088461d8063187e01946228c47008e17a42f587ff18a61d0c2da8c4d0b0215b452b45b58782318424f84c10b691ffe16f8a99106916d662583c10146088461d8063187e01946228c4711f6393c62b8c530d561d0c47443c18146088461d8c3907820b542b8c1c301bd0f0661d8065188e313c2da8284872330fc62285e90816103c2f58c570782161c2b88391173916d661d8065188a011c353824310d622042da8c5110d23f3487c8c430d1e018c61f800f03821ffc14c823f07d60dbc61e8c41039605bc4b847ff9876019462280470d4e090c43588810e7a0c5a39bc207188116d61538735062d088605181c30e6e31345d78067187e09341108c4b1836140c12e89b9141a313c09c812f094629144c185b5145508865d78737189a30e404380a3001e1044202840f0442096434a8c35096a123486882cf0aba0dec11f42218146019c61f8c39188e011c0078c43044230f43ff8751050d1ffe0e281c103564332110c02f0546088407387ff10ba43e47428c4f04ce312260dcc39188e310c151840508220b24625850313a12ebe39b8c4d0186311c05184110816311417f806905ba30e40e081c31882264c4d681cb040a30f40cf89768e6f028c6208baf00ce1cdc6224baf8b1217a42f581c3187e16040f6856d13791cde06180a3048201a4205841105fe311c16e86a71872021c02388e3183621bc2818509116e312c6298ef5093643542b38c570d5e1cdc62787b918aa3f843e08c488e6f1abc3a484b721e22ebc39b8c509deb129c6528c4e840712a41014d0d82fa15b4072446f88de4482363c4d114450aa6346803909721b1a051c0a30552089c23f4ca1a1f219ec5644c79a1f2240687288609003323c16e8cf08e2b1b2438a447f838a071c01c8022855310447d5840522020b2405182a90816104417f81c5038e00e40118937080a24d41868007127505862818c8081fb28a44cd80a11399028e15484110816071c0e180fd02c211fc68e80a3060233b407182df191614244f340a381fa0584625804f0d460aa463580a3100207140e3822712020014151826718f2010c0114c799a1a327c63c8951a21a3a12480c2a901fa028c12e880088ff002436482a9014603f440087430d521c8c208840b21b6002415480a301fa2004208840508fe0974164447f8e861a0c650895083371a9c81d416188fe2404351819b0a26143c15480fd09b2028c40080090822071420281c71fae0b244a890390bda17a42f185eb038e070c02785010a06338c64982a301c601c416a81608d4707140e38fd72239066e480819b094a0aa407e847f09b2002405188010d0610142f1903b0d2e1a7c35386a318e6318c63b86c90e86089c4afc12b0e09066e4808027055203f423f84d9014620040048411038a10140e081c71fae0b244a8895f03361cc428d8ce3009e40ec32a80c492bf071c0e28fd7094a257c1518ef492bf1b045bc490188fe136415480a301fa20040048411038a10140e38c391fae0b2462189510546257a23fc1c5038e240423f8fd7188511fe4808405082208b41648c3905520a8c23f895f98a614044e8447f880a104411682c918720aa41518009014603f44008683038a071c3a186a912a21b0c23f80230e82257a630c68318c12406252890098c31d0c80a4901855203f405188011202318281cc50118e531860e281c720723f5c6305039809e002434182a908221014116802b059201c440a88192046233481c8c730e8625446508c6320aa439a480c90121c61014208822d0592273c2028411045a0b240e281c721fa1014208822d059211fc4e650e3855203f4051880100121044202910105923bd602780270d0640a40388ce3102a1d0c4a890231de940e639885010a452406480881520460aa4151829901fa002405188010d0640a48808ce30e86254477acca119aa41548894ca18d5207140e38227004611fc3614901809e4372400c1c5038e31bc40082a31fae337a400cc6f189e3464480804f094a009c0388817104e06844004901809e129401381c5038e070c7eb8cdf054601c406288190caa220481d85030a2624046474c79993e061c686424b809a092c41a40fda1c610442058c7901f92da60e281c100820dbc0d5812081fb028c81c8c4f21c634b48938227055231bc0048411038a10140e381c30d1a3f5c27880230592010c07e8af11a4612a45bd80e3191d2bc625a911681fb328466f82a30442013c01384050382103c697837f0d020d741d58ef516d22bc407e885d01361ffa893d039038a071c7eb8280a23f318c67a8b7b190540e620284112072447c0045121a24244944e5830f14494496186831113b144864e2912113dd448e3fb89eea2430c4c4f0511f8e9e1a0c27887090cce425a809d013014d438e00490e300e94476015802718c13efe0208fbea21741cc3ea50e38822) (ReplayFast.packedGroup 6 0x5e60ee8cf308ca0024023800f0212346c20884050816103c0618179196a017c62884ab095234ac6928edf0d0e1d448688c71194634d4013855519c20b441bf82b306ba09dc68182ff05ba43a45b045558ea23b7c2088405081e09b413882cf06f63e7a0bcc12d018607740048cc703da05e403c806882f3042468d838918e207040e1898f0396328c004800f0aaa25cc0bc8d2488ff0e2463841dd88ca002402381091a3601840338c51196a12ac2548d2b1a4a3b7c3a890d118e2328c69a802702e209741d58ce0826f03841214009826e34ac0e281c708fe002469284a7127900263938c5103ba002413a8d13026e34ac85787bb1a691c9e0e381c508fe04dc69584ab127911fe0ee8c71038e07147eb8ce1005e00e40218c51194611fc26c8fab1922021c0248cc70302072c03680a51052206223fc043194600e4628841103ba10140e381c51fae0b446708c71026e34ac0e0840f01fa12cc692847f0d2234d41bf835d0d4726544e380a113f111fe0e381c51fae33840218ca303ba31c40848d1b080a07042078af11a6a0dfc1ae8cc7039626521c5c69115e1077609b8d2b03860e2c0ee4389807e0e221c5c1091a3612ac6288033071313cc83241378212346c76f813718a2013c0e18c710012098c67986a71f5632441c48f7d18910e261c4813718a10e2602d8009038a071c35184a91a4a1d4413b8fd70d0e0ace6708ca3080a103c6898377030e01b440b88151f9a038478680771a6a34e43b090f4826f104420281c1038e09cc13c80a3059600cc05b4109838a071c0848c710712324401f81370a060acc23f838b0046259c13c895c871704dc159838b04f234aa1c5c13700be32d40308cf305660e24648850309460e2c13a8d1288ff04dc393807b08fd1c9e1c48c910a06250a09bcc51094a0e246488503056604dc670802b20761a6c3538d2b04c633ca159c137021231c42088405056516ee8218b0887133eac0328cf30712340c0e185bb05ea037a2ddc6a700b63eac02e8c51094a070c69985011e26037a1c4c137021231c4208840506160ace16581c1038e00fc05b4137838a071c7eb8389026e33cc1598cb500c6017c2dd8c9118a2340c82a88b9103e09ac6638001031a344a159c13719e60424638841108160acc64885030e4e340c17f90488e4f00f40e081c70e4d0ace0848c71007a07040e382b31a061c9e15f80b685670174628813719e60e240e188fb1a721c9c15981dc8e4f00040ba8cc6856704dc67983891c9e34cc35786a7008e20541df80e120462424122849b05660e0c2b38d2b1f961cfc35c86791a6916ee1c4813719e6018c3628c9087132e6425182731a5504de0e281c7026e31440308fd6826f1294880804700ca01840338c9118a232d4281813685e305ec000413784b209746898d2b02f61a6c82f4109812e1f6c6488baf02120bc467941098e4e256462887db1922143404b81091a5604dc1368008826f0134120806304e20e22084c95918a2009c0268071102a408c07088171fa2090439387db192214342f685e3012e13f40e28405038e070c35a869d048a3f5c7e790f300c615242648cb50712126c5b4855b0b7604e40998137194634d43ec8a870ee20422393c95918a2009c3ed8c37037233844b48d2b096219ec3938cf3009a1cac0388ea11c6d1c9e3ed8c91012e0bc6032800905e21c9a4b4c7db1922025c4b48cf304c60194051496992d22ebe4ac8b99894a31424b4c95918a2013401387db1922070c038881501c2408c0ee82b3838612ec69286a7200e05fc24d8243070632d42b382d5056525663ed8baf19211f6e2818c4118a214342f685e3012e13f42088405038217a42f5895900be32d43ed82d11f9e12f42c08b991a4925762518d2a92b33104628850d0bda178c04b84fd012e10440e284050382071c23f8fd712b225a416880a112b9310628685ed0bc6025c27e8411080a070465882cf188132c668f8d131962009c0e281c1094a095c13190d719c234ac40b867b1f9a08d4786900f069634d465180430ac604a268fc25f196333cc25290d7102a408c82a4c499dfe435a620c5030fb5038e00780e2987319dc35c4727838e070c03280e28d8f07040e187270382070c3634c1b937e08144d24baf80ba3eaa5ceccfd1a3a20d46764b7f8822102c0518065060215c25bec4ab1a0123ce065899e91d3128c64748038a061cda3ffc4b10cf61caa3edc99f13a2028451b47398f66347a39bc5ed0bd2178c2f58c8b0a02324a398c599026232c2393c727131e083c4d24727842a081c4df4555838a070486643c18fb615521c8c4a520510e266798cb51a26346c35384a520a508860518221187601946228063187e0f04393827118920e2461c8c4707223144153840508220b3c207840b076e2722393c0a3188e088461d8065078210142088391059e011c6288c39054e1c9c3548c43046621844408731212e30e462882a70bda178c62584fd0e72136c5be47319872314415385ed080a178c39287490636312c27e87d709b61fbc5bf4727988a311c62985b58e4e1ffa1c8c3c10146088461d8065188a1a9c0318c3f188e011c208840b0d0616d4392873718a60c0416f87310722312c35586c31006127c62688352176016239bc6c907821aa42da87250d06028c1108c3b00c630fc0328c450036))) (q (q (ReplayFast.packedGroup 6 0x1c440a90230bda17a42f185eb2076126c4338c93196e140c2b68d1d0982349a433c5010a12322c63d84c10ada32323afc69f0d4e33d203bc04f00e2205407080a30cb201a400481c3098e3184433875f0146070c27a80770e6e28aa433c00900d231840e184c7009e01c440a80e10cb21a0c3a78867168a13d627a91050275219e0278071102a0384051875f80ca332441a8cbc8cb300243af8069097623f467e80090fb6219c0348cff1206028c632801b004e40a432c8d051a121b2435490b30f6a341a481c0090fb60c5a47ec0090fb60e04034475f8fb6219c3af4381896e0e02433c49f094a25523edc00f007e028a24cc817102a3f3481184990caa1a7c5848ce28e73070c831472b842a083c53046a5841229aa0b0c4050bc6058234bc04d048201c440a80e1204641545ce45718ae225e408089948ae30414081897088ff1cfc850437191da409424c406980d2002401f831789f64192128c1c1038e32040d9c2c7021313ec05f406980d22dfc00489590146011c034806500c6002436481b304a2042400784050382102c0e1831718ca1cf462f847520590c5e00486c90bd2102c0138071102a03848118317195642e416a8866862f1a6c00486c92152016418b90b905aa04dc61a8d28862f002461a8cee821331bc6788cb3004e1a9c47d80711a622054084813684a306cc00486c9014601a403180650ae20c5c1288cf1196623ec09b8d3084a301a40d98571062e002436490f1026e028c034806300ca011c007825106e2009c0388815204611fc39f8ced195e23ec690447f995a42a468443178146018c03282d50146011c18b8c6f19e2009c3538f02862f028c023806b03821a5c23f90b919d2318c6558ea10e7e009c66a8949134e28cc03882850992205440c8b691102326c18b80e7222111fe051804710de0efc0388001004e11fa34bcc6b19da009c78790b88ae312942558d1883671c740d94371801209440138371127a33c465988fb1a610dc634b84ab214201c440a83bf2046242435c867906e232ac65786a519710dc634b90a900b2339c67b8d291a7e414c2ad8d1506e24132128cc6f18ba318c63b84ab11f506ce2b8806882c304ac48940779efa09244f140698012058434780a3008e003c12884ab0d3601a40338077004e01c481d8815077e408c48481b318f60164646872b186a1cda395c04700ce31ec8548c97190a1a6c004868f0e221b2439590570fb638920d9c0a300ce002428185090e5632bc65b86c90d6206ca395c69b008e0904004868f003610142f190a900b234f439c872b1a4e34a4364874509e2257a39cc2411a7a002468e8d210d9242cc39c472b801e30d400440778d3612ac0048c5918ba1cac40a9023093201642818c6d186a31aa034c69b0956028c023800f0012104420582ff00d2009c6328c5918c6240c2e386c510de31cc63588b70d921d1461a849b026e31b42b58c7680d301ac05180690d3612ac023801b001217b42f485e30bd6070c038881501c2408c24d856711fa32146418835200e324c1c186c902ca01dc64b86af0ce61d843d98c9480ef01c440a80e10cb201dc64681a5190d23f6255869b0146011c03888152046126c2b380e12076102c20882ff00d601a400481c3027a140c47e8d0519d233f436490070e8a0e0c09b81651a12196403b8cff034a33e247ec69b095640ec28180090bd2102c33e911f19da1b243a28867826e1f92128c0a3008e003c0048d0118de323c013893d00e2205407082511966019c67883198d4e23f2128c0091a02323c63780a3001e24f45bd8d2d0d92011c0138071102a408c0b0868f00d604b485480691a62415c3b08d2f04b21edc68841b38e8a405a0b0c0a30822102c0b0824905fd0586051806b05020944023911d001225640388815204606cc34d903b02c221f485088671d421cb4639416180d6002436487230e4a1d148508161063106ce051806b050209440338047223a00244ac8071102a408c00d8d0119be31bc6478cb3018a2dec85486811a5a34c40d98d2e92b3028c00784ab127b24f42528d18927b12ac2548c351a4521f6640813d19c5219e5be8c851a02341434c85092075207e350883504860b9c64247db8cf21d8464a472b8002435c23f472789e23f3a2aacced05ba322a27ad11f19d10bce3a386b105e643c223fcc5f02ea3172232c6b121e10d4627a90648567267c10289b882f340744b841378d5e1c8a084c2d5026d00260848d1b08fe042468d80090972314425a8d250566328c0c4817919c2071c0e28fd7004e013c25b8d2b0d36127c0e18073102a03848118eeb00b2159c65a806300ce3244679867d200e340c1c1826b036e0592159c17919c201140848d1b001212d469284b71a5607140e087b91a6a06e62b18cd682f3042468d80090972314401381791946010c0848d1b001212e46288027096e34ac25a8d2503721ee469a41b982f2328c0848d1b001212dc69584b51a4a07140e0856302520dcc3e28d1282f3042468d80090972314425b8d2b0cf6013c34d84b51a4a127c61b81b910ce20543dc87c50f5a408c69a8d131a723bac02c856706a221f467940098212346c004800f08ca05e4648805d00c6314465a84ab095234ac6928edf0d0e1d448688c71091a328c69a8555004e1524073817119c20776340835d1db9) (ReplayFast.packedGroup 6 0x108c27b4317884e0c5a363c6350d8d04ee02d813a8f4310bc58c475f833a23aa069c05f01a51ce62128e7c86a7184c1a947378c162012398c45120b51c1e79587a10f5e1eb4794436b8382239a0f2c42d03c900f6347803c81e30dac078417f8d2205fa34bc42f1e21196625f8e388c7b01147cf45ed88a63fdc5df87e48b8f18cc06090ed1eea1abc3ce45a989e2138c82587d68aab11447ae44f78c06437a274c60310da437a24ec62d093716e4326449983ce426c05d446f848e41fa232c62b21210fee304852f0c910e667fa81f2872f189409881f286e30c9c7c9847086bb162c7c243519ede131a18bc60503b10c56381847885d3117438e87e284a3189c3f287e1087e1c4427f81f4849b0fec220846d070a0ba201ec03d058e08fa110c4e909ee17ba0f6c68b193906ce1cc83f7072d03c60788898835b013485c417f808638620b0ce330f6638c209ec68b2211046e102820d134904261ae823480f71a3488c406980b62432023cdd50485001635587e8800704f403480030212312c0238c3b000a31346238221001207142f485eb038e070c28184a10d8a3114113803f0b0a008c0338c3f0b0215b45ab86c1049a092403d811a827b01a40018109000a088400484c90b0904260018069008e102c09e90b10212058209ec13d044e0424001806902c308840e281c7007e008a09ec00300d2011c61d8005189a311c0048c4505ba014c09d886f116e04f462784a70b8e43546298c570e8a227a09ec00300d23b7c110410980d2000c1108009001e0d4203dc2d505c20b7462984651889011e00180690442002403d800f06a2000c034807b000a31340318c3f00ca311435385e90bd616040238c4718961284727817f11f6314c45c8c5710e21abc80383831f961ed462a407b800601a439c822080d306cc0048069062e028a034c07b000a002420885e9081617ac12880a300c2017402f82ff0b0201a408481611a0232b467f813d20d1058600282510146102c030841100ba0bfc08480690bd217ac02f85810012070c400813d02c201e45dc416199560b7463d413d8552128c09e41098bd217ac02f85810386278c4f589ad00f21cc44bb406984a2028c2f485eb000a017c2c0800918c2042420580610822017417f8ce90ebe01a2084c0a300ba102c030841105fe44147804077810606b413f40058006002403b816100ee00240848077000a0c5402e81c306e2322c25181ec86e301dc002831506e2102c030841100ba0bfc02f8047038611bc00484a319da32bc346902f0b0a088c33e855d18d621a47438c9e88df3df44f1437180ba33f464284a320610c56154800883db131c63e4005800a000c0048d01189e06cc18a8351198a028c637806100ba017c6788c8f19661a9c04381ed12590c560028003189e340403b80090822102c68c810900c2017418a88e905fe200428189e680ef12f403b431580c2017467886c5191d06ce0078033014501de0028003001207040e38221096a01dc01f84fb017e0b1c140413d8aaa33f203bcc4f0d36089c24f8009038a07040e38c4b0d1a00fc27d8023091e02fc02380650aba0a641638c3b187a310c281803106e1001625d80090d0600145a2800500121a0c80a800500121a0c001841108160c0403b813d036601748828251062a104420289c504e60b2218ac40508160a6413d846e84a3161400441b3800600240b0c585044104f600481098b0a028a03bc41108160c046238ce90ebe01a4051803315c21b0a034c05b1a0a070c02e805f190a207c656850905ce21bc59888b700f212740988a9a800b3d7c0044003801210440e284050816103c0e380690fb61964001813d0212089c3568161000a06cc3a7875100460194182807704ba099c170837708e2321c39b90c883670024001806902121ab424f909c82c3127c4ad4109801201a4001849f18c200243ed800300d204f40b08659000a0b7c0844161894a30d4676413d8702345a084c0090fb6000c002841108160c0447e80778386037c4f385090e6d001625284a91a3a30d469340038fb601a40e281c100ee009c0148003223a316c3a8827118da31a4084812906ea0012084c069000601dc013802918b61d44636911d04e231a42b180058f7a31d2001c00900d21f6c03b8381005200ac00186590d0604240028c990b0a12ec27d8cdd091e15242b18ce5027a094436285031c3e335467182270d5a1b243a1849b0e0904f602781c5038632ec0c7863d0002205440d902311ca43542d48ce70f7a159c2b68cd91952018c1d4816a821300243ed81c1038e06ca03bc7db001201dc1a8816100ee013c3ed8069062a09742f68071102a408c0848737100604f468e4109809e01c400481c1038e126414c81088bdb070c27ac06520c50c56208840b03860c0406f875f20761cdc401869719d9058603b800900d21a0c364874302c213ec3824161801201dc3ed81c1038e02e438180b680ef002403480a3003601dc36486a902c20c5224dc6c902c10c56051800900d201dc24d80650d061aa43648743009e01c440c8881102a038432c8411080a1c1c14c82c90e460b5418a813b04e2119c675449b8d521b243a184110816406c35487430d92405c051407780ee013c038881520460384051865900d22dfc27a80670936195434f8c73018a097443e449b809e)) (q (ReplayFast.packedGroup 6 0x20f441f8891108a0e541f98c5499cf1dcc6734d258b363446098892198220e5a1c9cd1112410b8e7b5889108d207bc17183929a4710b40034d218c3204aa481c4491205347e2298d089a3b1c843ce485f80e6217c5844d1b885a2c6268ccf230f6e3cf21a4c3e107ce0d2268bc0d90ce53456347823e9a2703d4209421f803a0d0c10f4c7788be070421d8f9918ed0ebe058811503c103d61d780f49a2343b4216907908be18cc10083a90a4a03040e080f508260ca40484c7b802231ea06dc011001e036a680c62f0fcd24f649e85ee98e741bc3f24c2583863e6463940f581ea1da41a4494f866a185e224894e8543107c15041499f3a042c6808148854317fc150446f87da3092059c617022a02ca0a1c14308dd34261f38f2096af18c45ab4d0790022482682c0971f51340e19a8ce686bf105c1b0429d853a0d7a059c0b303c5340684d80d685af0b5c1c94cff820620da481c853112a240a67ec3ed1d4533e64288cf7851210744124921885a2482481c335078e240a210c4210f9d33d61f6847699e7221c1b04cf1802200740934cef889a0f842394ced878a25620acc01f003605624b5c7f912d533ae21c841299c7024c6714ce984760b32269c4d3026d338e3078ce309f9339e20f8ca31961036600f801b01b1337e22f81c31f32337c3eb4ce5803a006406e4ce388f614da329c42b0ca533861e3839499bf1bc44644cd588a6335265dc42b0652001a48bc59b122d32be07f841f037632bc1af85cd197533767d683d8995f107c07f8caf07b10ee61a283b8863b0c7412384551f450c5621c831499b33e3c6584ca3820a328a66bc32908a23356215847498c716246314cc98df21f42663c1310329249625486a712490bd606082f50a4933162278e9e997b04143b9836096ff0cbc7da44f79d062dfc27b4cbb911220ca65cc42f08e525a64b4884688df0d0c2374cb785ea0cc2048c2f9012132d619783e108ed32c620f85ff020a075a473c44911cd32be423888906bd32b600c8120929f04e43128395129e07ca655c32720b132a600b829699473eb41b04c438c0a109c6218316993f007c00a80b898b710d462d8472993715dc7564c99a1fe1eb264bc44f064e3ed264ac435175d23f638f88fc89eb0c1427a83009927005c00780ba992310d43c086110fb12f8e292845b17c611d2647c4291d292f8e17a80c0956b2ad45f14c8d88aa322e2148ac387b611ca55acab515852f8e55a8be2990f113c78a40ad852602b47f24c85888211b2641c66d0cce1e72640c6b30f392efe11482270601056606d90b082a705640a98022925b2efc4964c7d8c1e3f5263dc00f01b9024604890e098ef186473388c90d920302639c61508f21bbc46442c38f220b0a608c85312d321040ca436b86a610cc0e086171d2e0dac387896911710dde1bb869306f524b64968c1091d30cf44744c6d851231b2625c6250b22312a638c85707f931be13f828700c23f0201ac03502451ab63568fc08bab188c46088d90a1617542b9454f8bfe04042d1854e98db1c4c5474c6b8f2214ec2c781390ae531a67f78072988721346214c63825a0652002c6a9000931863c88c5f8a760e66312839898bb0a3418e82ca98ab17fc62a4c5b9f3a0dcc8204c598c323e741b987d898af17fc20d8c558202075a0a6c14d1a75232687688c90181314e1f38c2498a3040441b4c4f88621dfc38087d2812b179c0558094989b109c7c04c4b8a760e62624c62f203d311e19e83b6988b1c6c0604c4392561f3a620c20100c63dba61fc431023a02c40f04c3d9d4e383c1738eb0987700cc0414c398a8e17ba61bc89110852b0e1e78ac29867227441f4c0f86523da21cdc94f0735156603085589537117454d491b8b223e12481c12f07291b9e30989028dcb18cc22f891a8caf1b9c32b86e495371c8438f8a9a977f1fbc3fc8c32977310241684baf8df211e25cec1a504010cfe115833e9637177458d42d38522104a0a3c14705a52bc622f80c302ed035e06b8af0973340f45bfc87510912df67b7808b12b52dee3198f7496d302444ad4b618f0a0dea088c111023a008a55ac3d7079a2ad25abc15b0401246e48d806502ed2d1632f911a922f04cc0ca4411881a100c208891696631034201837895e303540114ae184023e2c0b3476b86821daa4b5c96b0ce50cfe19f8022953710c47c18f99068219ca547cf0908963c62543c09703d123ee3cc88fa92d30444011433b9ec60cec0f349179f32245c20949678e3a03024afc34108252576331865f0f39256e1008f6f00c603724accf6d08d90d9621883651cd1255601f848e929300740b3493d8ece19ca496c7eb181d244e0488296921b43b409b80c08fd318cc22f87e89207047c0f448fd8e4219ca47dc7950ce523ae38f900c91d3115c209435388660d4a473c1390c4a07ca472c6e11b91238e08b843303d122e62198f62913f0a3416540a9807602a21d5c0310755171e2aa85c68b5318542d44371889e0dc2034c4a300d121f634e8c3890e3108c863486789522a3a418c4a31219208634d8e24903f0134829470f80221c3a1aec61d06b904263408108903714448404803842642aa0f8c62503e1120e0148482900310e441843d9883e0f623edc43110411ebe0188e848a4f03d42934579807e15e20dfc05311c503b60df80ec8f5b) (q (ReplayFast.packedGroup 6 0x13c014818700e521fe08d8c1b1311119e69c89891446082c4df435b9c4a2624511821113490d46020908885b7409c55783cd15710876077819f02cd06e602281b8839f05b400041a7a14a21ba030c4d1137e288c10389a480a703a429590f2808f10bc3ea40258e4a14c4297874d0e8a1d2405e8db3008e35440298dab00c202f46fe8deb1bb20a9433f81a71be2119c012848b09121a443038dff0fa21f341ac8b751f562db2012c02506b5069e6f581a7004a21fc6e341a7834e09946f041a79bd6090435381bf10d23f341188b09069600c46db82db034e32b2030cdeb0e4a096c6f08dab00c209bc6f8406185ba1a9c02a8a9880a71d24023852f017a14c46d98d510e9a01740e782da808f36cc29780bd0e8a14c41a88061008e354c2538d4f1f9e191c1c58d47203a3552023cdb30a5e02f40308531008e014c2638d4480a701846d9852f017a0d443a28d530cee1c946a080531a9214c43988a19139a119c1528d4d04b2351a023cdb30a5e02f43a280611aa619dc2988725043a011c6a482fb13c5011e02d8046843b36cc29780bd0e8a01846a983510a622734514830d2049018629787490e9a14c4030821d00ba0b6a01bc03704fd2b261528b0885b73f3c01c848b0912319404186910c0e09fc0d382db0ac9087603085310a5e02f46d983510e8a0874253803909161a446a580390912181c24586910c8a31942a880171fda1ecc63a85ee843b14bc05e85310a1a1c94579867b15921a7402986b91b5a241c1528fcd04392b2633d8de3054a1a6c564821c95e714bc2988b771f9e376a029c05315e52dde297853116ee37446d24b778cee14bc298872500aa2bcc6e88dc095e70b7402340618a6214bc05e8060843b2ddc5798b7904622c242668603083e00c410e84de80c31efc030803909161a446a5c7b31bf501860308c6490ff11ac1adcb0910fe0c6a1a8c7490e9a14bc2988d4b06b6377c0308351094e37a4632c039010616e424443518e9a14c4297874906b6377c0e786b100c21efc6f486451b86131c8008350839f01840e782fb01be130c77b435b848231943df8de90c8a370c263835b08be3fba1adc35b1bd1319663284a71bd23f3c01c86450c8e01dc24480170aa23fb42f74db39b6614bc3a4874d0a6201ac7e782809ba311ac8144db38a6214bc3a687450e9202f43928df91b66379485082591ba137963e08de49b6714c4297874d0e8a1d2405e8df909561c9485089cd1452408412c8ddb0f4a1b840148a351b66182c84287d0a04301ac7e782869bf337f46f58df9204209646f8846720532734514902594321b8434b8a34a04337ac6ec82a5139937e66fe84a91bf20e2c7e786471bfe376480ec7d10f9a0a944ed501b9292256a36dc6db14be1b8451f46db8dba1b6c5205017885a078280ac6a90d620a02807c7b31ae1011e34e804685c7111420b833508da0b8c455500d820225a462a4ff588560cb423a4c6d819631b27f7c201098d3e0e3168451040121ae0979003078e304242fc2a510bd0b4e2188f8305a61c8a0d0c1bf034220a44354fd7a04201b27e8c05d01053eae214840708e13e8e56b8a93014229c27cfc1911ae50ec6302842707613e4e214840708e53e3e0ea8f8b918e190a7c2c42f0fa52d5e2288b569f03313487f81f29efb10bc5d74f5f88ba1f8a2fbc5f90bee1dee3fb89a68bef17e42fb877b0df217c479387fb13313cf6377900c9e73032c27f4f2b883e075a635c62518d5219e01588668e1f07043874f2984163ca20fbc44903ed050e1f2814291d710b483c4803852a23aa24ec60709390426018810889d3107c401413580b604d2087c063021d0cfe21184e8822310cc088833f06fd2dbe3d68b6e9e5311141cb4e879d0e26b2791c03f0915255627d89548fb310d43ec4407880e0ffc1bc4f1981e6048a787c2251e1d3c4e30c87d88bef17dc2fc89a88dcf10cc373411b8c6a046a3bdc5f90bea26721a0c3410ef523a60e188e8827f0b7c09f4f1188360762787c22905953c362fa85f317e93c062fa85f314713bfe7e784871fe21a441be4ef58d1642dc38646a19baa286a09fc6a1027d3aa675484889dd71a1c2464c59886a316276ec10103292c762fc85f50be62c7208dc11b12e6084c4c7411b823608244b84eb1886a41cc3ec4ea98866047401f81e09d4f198c87d4e9f9356263c3d689b69d2f24ec49b830d126922c632f88b09d0f277c47389ea9d0b1e0c1bc477b8ef6150a6c4c4070a851cae2fb85f51481038e00880e28d4b3ce42558d88842f085c352821714f2084c5734217842e1caa352c20d0d493a0e346848692ab1a344aa4e7d880e0ffc1bf43b988b21e541dc4adb8b4a2b6a734ca1f0ede289a71cc84f03e52b6e2ca859d15b523be19e88ee9c4b42644cc821312f9387e34887849a7b34f44d94c058b2a167460244d189a20854107898e9c331dbc6214dd593ca0c344e74dc99ed6400a6bcc2e105ba3aa269fc59d149934f64d5830d135934ee2d28d3a9a7334e41068217136534ee2ce8abe9a7325cc107897c86f70dec3b08b6186ee2d8269ac3cd12f534ce1e78a069293005c4a44d318032003c09442e3889606f417141f78c4a04e40fb4c2588be309227bc0a10dba13da490c0ff0262166c22589209a5b112c1cb4d2ba08235e47334d298c223ffc3ea4d27832a) (ReplayFast.packedGroup 6 0x180c4944e6d820a39b2636c30f18d938de02690dc9c2b16ac83c4c579c2a41fa570c21118ad0d460ce835080ab128c02a441188121042276c4ed20c90fce6208ae0849b013471b421f87e609320e2c1c5043d0b0e1e782c2922f0f3c48b40c5805e0312754c3531d51337e21c8cde9e7b18bc7f48f3d1f2d431e3178f970fc942f631790bb885e114c82cd0591fed417682e90b6a173394c49d505d88724172115c229045625be229841292cb42e44b787eb12c942e64b78962a02700bc8098b0899db111467688e6a16f252c85b87f9127542de4a590b10fee251a858c60b0d2e011c12a807b0e6d42b636a8e6686bf0f1419a835ea0bb1bec7874e3d8036007c6d6489f844e08a471e41918872227a05bc015003e02dc64f832b03213e6631587e69c7b117471e4ef1844e005400d82250a62020c3a687490501395616887530591239605088e49ca71fbc4a64bbf977e256a6dfc5b10ca133866708dbf054a370a728c30d08d937660e18dd898c304e46304cc98c2a332271ec71d060137b62d1900c92df1fbc4b74dd988be3e624b6c7fb0fde25b26b1c6191bb124e649d89350626252a05fc453017d1e1e3c59040817f0054114801b0456007c3c3842f1c2a104c00180a30daa11e405f47878cca19c449c89351ac610a42168787002a089400f8ded0f9a25326f6c0b71ac1377600a801f016d358e114822b1ac6104a6dccded0396394a6b0cd61055a0a9c7784d619bba0a946f6493980063e64216842908ee199400a80210ce2089400f80b7126224e449a83ed20ba24bc3c38d6101fe36e472882a31ca5360e75f87b31d85358e00a801b003e070405b80a29ac325343b8893883231c0c21c8f0e830b04c471e416982d206140c781911ac105a60b48d830306358a0b4c169030239527f1c66f0cca3d9421b87051e1d0d863b6836082b311740ac4ef78b223bda608c625026230427a2c93b040e24c274cc60b15e5227e190889e9c2b070421d8f9892df1fe44b74e0d8c5633ea681ce0d055a3852670c2ad054e3a621dbc3ff076d1b4e3fd87ed12c9179e19a8ce0868b1ba41a287e70bba179c3eb84030da50d161ff84090fae1784369434391f63f8a182c797213d0bfe1e28d02815711541468305038210dc2098343068a0bfc05580b100452b56289874a8db701f411c827c8a3f147c7a28a328a3f147c28a8a488db31b6c4e789d90db2276a083c63515aa041c56b4ad58a2e147456a48d591aa225a855c9b90a2226da5dfc305177e035a05cc017001e02e2854c4510c5a31047c18731038610bc34b8fb508e60ad42934f7782720f243c884491eed31862c78c609e7b0a5479e46858d0a223a227c44f06463da282ccffb0fc93416216860d022634147b14f978f2e1e4c3394d059f0600ec39848d18b1614ec32188d10a99206e42888bd1a0a206a17fc28d05fe3e5c82c82c8a14b168c1eb900c9f7318ac22987e48acb3ee42b2509f8c5e1f8284ec60b0c993046105844503e730440f95099886a1f52848c62b0c161f947fd87e69e733ce47844df98c1a2012625c5ff020a37e2162c13118950ae615c82c50825422615380a68077022c01d81cca1030ffc0f3507f8c1618b421d8f630226426c82d8201011607327fdc6af1ff507b60f686c90eee1c3283cc6291dc138e63108e390c8541a6477879ca0cb1b2c04784d69dcb129400042458d3a01340159065048a3b941e780729dcb19ec7728816a0cb013433d802b10d221bc7e683bf046a0f540395063809a38dc7bc4e1d8aba067c70e4fdb8aba3f6a7bdcf7b1431417e01c8488924b064c4924f79809a42b25e8c69b16e918e67bc863917a1075608081d49253109c050892898f30a8c63c50598d1e327282bc013213d414e1dc88fca09718ac3f05049a0161702821c4590fcd30f60618c3ca07b2e7483c503b8c663fda238c45308e135e67558ed905ce385a61ecd79187940e62288ff489d70cbc275503387b61e82818c0fb03ad40a62118c548a4f149c209502788a61f8a812c42f19dd36ce22b820092b32564794459f8b3e36ca810d0410abe3e7280ec423054e076227bc42309ed11c621784709a930c7c6a450018bf2231a6efc45d1bbd231e10988c6909f213c7844fab880621ca7c7c6f91ccd3e1e319845f19f6256a463c643118e13a2427c84f0c853c0e1d484769def04cc8064e9b81fe0652740cf09099a032c28884fe9cdb17fc3b98f868933186421d8e67175e1262700c4390df61f4a290c4390a41126637d84989bf332c43f8854c9bd70c346f4c289151f032c5474de58a2638026f1c6111bc31bec7934ddf8e3a0c1244fc6fb113d376e37d8e669bb310ec0f44dd188be3d726e0c33507921e4430b4db78e9a03026d9c21302023e3a6d6c0dd0a4936ae2988650916b182c45a4d518c5215fa6a7c6290b0135362288e9a9a971c943614d49889e40ca6a3c62d1a8b18343264cad8bba3d8a611c42b184531d631785ee97030cf42188b8098cb0c847404c1b908e234c2a54b798d5e1d1c878485f8cfe217a5bbc65f0cce1c22566c0e120462b3412245bb809e00ac2dd4b758cf61ae25b6c42d1d292bce316864c8c7739bc31d8e6c8adb15b42b58e76959319fc5644ab98cf6208240fc6a7094a207a023c60b008d2abe0268f0280ab015428190bc914f14ec45388369533)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4282036c02d1d4a00bc75580331da6392c018806d05c23b6435882d50cf60c2c34685851b9e021c87c82a32026219426c83bf0916003c01c8fc11aee0a1c24183a51ced01b60368d77009201bc00585851b9e12ac750406f8e6a2b24152890080db00e4037806d1b9d01be33d808718f20a8c809873509b2420c005406d805e3aac2c2800b1592217481180551d8a3ba41328691046100b60198ed31c961a54036802d0052373c6bb825b1d5619f443788b700aa3b1425c8ee880db01b46bb825b00da35dc34a80331da63aac33e886910de209c45b80551d8a12e41548fcf1dd2002c26c8dcf010e4222036c0331da6392c02281871d7609647778eaa80af4334766404580da127c05a881520461a5402287a500ae01540058ed91d8a1b2461a84f10e8a1c1439b853480db02d440a90231f9e1e9402a800b09e23b12019c06d1d6600cc70b8e4b00de3b1476f84b71b9e00b403a8eab021e3f3c13d8ea4821f01d47558edf1b9e021c26c84f100164224415886504ba08cc75240759dbe373c25b86a7005e3a943938fcf0016136415381a080df01b4759806f04d23aac01782731d4901be72580331c2e140c6bb8029094a066c75582671d762a6407388170caa3f34133825d1d763bcc752406d80ea392c019806f1d8a385c014804904ee09b475d8ea5037e0d5c03688171f9a08d432a80e7894a0bda037cedf04ee373c75d802d04f235dc0df826d04c63a941ab806e80eb09e46bb406f9d56385c0248edf1b9e01b440b88151f9a0384117823504660a6432a800b048601d46bc405d809201bc40a902320aa098c75540339c96043c031805d00ca39dc6bb8eab01ce3a940c4803304e23aea019c029103e00cc762410f82763a940878ecd097603a42ad8edb04e21edc75d4033837e092c019418984da3aca087c13b1d4a09cc6bb825d1d56392c0c480290b12343407284a91cee159c0268073102a09c40db810e8277392c09d8eab04c63acc0ee8ec51dbe09ec6e7429f84ce3aea13dc2a3006209a46bb804f04ce3aec0df895083bb392c09d8eab04c63acc018868703ba3b3425d82691aee099c75d81bf06ae09ec2ad8487091a136401f8dcf054608bc430886510520efc7eb427b9c9635dc76d804f07550776725813b1d56077413d82691aed09ee2c4806b095e06244bf8267036d07762c48e4b04c63acc018849f097e35dc0c4804f1dca3bb442f88171db2002c7e682fb0e86099c7b08ebb12ee262c18787ae827700bc75982791aee00c43438cd102e63b143aa8edf096e373c0ee827b09523b3414f800b04662174070813b05aa14dc06e8645002241fa14fc4b71fa509ee026807300a220540058e3f00220e020eec18704ee3aea073c02f1d6609e46bb802b0d0e003c0318e771a1a3b3425d875121a212347258edb0a9205c407381dc82e700bc75980691da609e46bb84a500d23b4c0178eb304f235dc13b8ebb037e00ac0268073102a03848118e3f02763cdc0458172837f064c0c38ecd0ea2392a0b9c2d50a02373c76c80510e2a002a034c02f1d6605cc6e7808b0af2002c39980691aee06fc2568ecd04ea42bc118c0c51d7506fe34e867b0d723be4482406982e6373c0178eb3011615e400587330cf6030c6678cd3005612c443e8907120a3f3407088ed046a0aac14f8069105d05ce061802f199e334c0b98d77009a12c43ff906282e700bc75982751d761f1409acecd215e03163dd8eda80ef373c2c2800a8067329476c402f80b600cc01780771aee12942548ec51d9a3b7c6e782a3194a3b6441a85b510d2002c7e6807b20ee3b6a03bc0330d0e00bc24f8039091a152403b8ec509423b3473f827b215e1d4473b8ebb1db6392c01880e702e6077203bc0330d0e00bc24f805b05523b7c0058dcf0466217407088351dfa3b62017c033061608b403b8d77005e3b1426282a91dbe002c1668ce1139901de01986a700b600ac09a8ec500ee373c0628aaf0cfe414416a800b0e2a3b6209ac02b00661a9c02d8e4f1db23de43548817102a3f340708ac90486002c16a90f680ef3b7c019c05b1da619ec03b80331aee031409a40339da601dc353802f1d8a00cc65087350552002a03bced30d4e0c2c1168241093e12ac25184a71aee3b147668033007201dc87c805d10ba385c07081be80673b4c185822d0482373c09a849f0956129c6bb8ecd006613cc03b80b91926033430984370aba3d8a09acdcf0cf61a9c02d8ccf19a608c46bb802b0636038418c81ad1c2e0b5404580dd00c639dc566813500e50c6e015903e846319ec3538cdb01c23be433e8e16805f1a9c3628e17005e3b4c33d88210e7e241477c8dce805f1b1470b802f1b9e3be442e84bf0b0a002c13d867f15920a9475d80310462392c1ac90851db500be7278ed90d4e016c1518659097e13646a5802f10ba2184070890f11022334121831b0a520b5438a800b0fea195a017c02f0d522b2483b800b1db61d0c7b94d4b8d4e1cfc76986a90d0e352a39fc73f194141467bc90512229436e3dd8ebaa1af1f1476650d584ea43363e28eba8bb7180426685da9fdb023c2738fec8abf3e74820855f0e6d3c4e21d8f12a19316dc2988648a0ff122c246907989de138c832c5510bdd3fa62ae89549bb3004c0078166919337644644fe3a0ba3f8a630c44918c107562ff81d49253) (ReplayFast.packedGroup 6 0xe140b580ed03f6158487984d9014a029c211828907f900ce0158ea500323b4c014825d1d561d4476684a904e23aec0c98189034e0c62016c02900323b4c3a88ecd00563a941388ebb04060974755402b8052006476987511d9a12a4027803300560114755802d1cee15b40be8073102e20547e6902300b2125c34f8ed90096385c2818ec5021e098c759404b84c60bec75987151592002a016c0451d56089c01480191da61d4476684a9009e00cc26c802b008603bc13380671d76008c0c98867005a021440b881510323b6c4138fcd105a233484284b71d8a012c70b850301ce017406885230caa3acc1878b088097089c131803b1d663f1c6e740458052006476987511d9a12a402180451d8a3b7c1c08dcf001619fc15685ba808b00ac01480191da61d440228ecc806700ac01480191da61d4476686870086122c25b8ec500663aac022cd0d0d4e39dc0738e1700c605ca019c02900323b4c3a88ecd02fe3b6c14f802d8d0200ac433835903fd00660148031003205fc76d802d096a0122016c01900621ad403580291d8a1324022855d21e63a9200cc02d1d5600c424f80191d8a0114752803304b201940338ebb1c2e39dc02a903705e101160168eab00da11fc75940198062127c01484b509e613c47668dcf00160064752805102da05f402b8e76803313bc2798031096a11ec0168eab00d600a4021803304b2006403381b5123a048a016c031093e00a434e80450096205c40a8fcd204601bc23d802d096a13cc2788ecd1b9e002c02c82331cee0d44752402d806201bc23d804b102a03840d682d5008a00a4021802d1d4a0dbc135863d1d663d9433e81291a622f7470b402d805a3b12037c031005205fc76d87b91d9a157425a90f31d8a00b4752404b8062127c0258f791d49015e077804308f613cc277891d2011012e0228031093e00a434a836f1c6e373c025847b039e02a2025c02902fe43cc0258eda808b00c424f80291d7601141228eb31d4a01bc02b8dcf057e3efc062406f8052205407083690f7639dc76d80ef02fe3efc7b281b880af013424f90dc808b3aec35a806b0616015c6e78285004e00c424f804f1d423a94019806500ce385c73b817b0089015e02b830b0d6a01ac14240579d76015c019806700dd015e18586b500d60a1a019c06d1d66089c0148cd10d2a096475d80571db200cc6e780270f4a002c64e87bb1db605fc7df87650ec608843ef82b8806700cc037ce7702f6435c34d8031093e00a425a8fe91d8a002c1e08ee4806700a402180ef004601bc766855d033e00cc879406f80d600c435a80290b121324279817f0189015e02b90d680db00c40368ed904be095c75d8ea50f8a3b3425a8ec521421ccc179800a80db015c76687c504be3aea02bc04f006200a42ae84b51d8a20c41c886771b9e255400540318052421476d87bb0052421476d80311d4a03a4025c55d009100c675d8029210a3b6c33c804300ae00c4755825f04ca3acc6bb802b009615747f88ae909b2002c5648735054a21847e6890f120e1b8c32d86b8809709946bb802b04be3acc02b80291d9a01b473b804b02fa3a8442f807680db089c02180ef0ebe067403383a502ce008c318806d0aae15fa036c0431fe200ce387900880633aec01490851db601240178eb304ea35dc026869d00ae00a402181ab0aba3fc4574800b006600c427980ef1b9e39dc1198051159a217202bc06d1d5600bc759827500ad01b61328057895635da024c7b91d9900ce6bb804d0d3a00ac01490851db619e47628733217d00c6021855d1fb63fc4091836d09e613bc0f3402d8d3a00ac043402980523aec01987c11da500a60148eb300663b4c02b80291d660124016803f1b9e01bc752807500f635dc02690dd00663b4c33d8817077e3f3448480710d721cec762402d80de3a940198ed300ea01ec6bb804d1c9600c40168029199e334c05a8dcf00da3b6c348855b091a12d4762839101ce093486e40b580de3a940198ed300f635dc05a87b31db502d60198ed31c9600c401686910ab6123c2798ec5010f01a40738e1680f700a413a8eb280eb00a4759807504ea35da03ac03309563b4a038c02d1c9604241198edb00f6002a037c02904d63aca036c0330f663b4a02bc69d0093097c755402d9d9a00cc3df8ed2805300cc7698029005a42bc76d80491d4a09bc86d402d806600a40248ea504de015c76940299aee01b4755804d00663b4c7258029005a385c2558071102a03840d682d521da037a036c0491d4a00cc76982590f823aea024c02d1c2e00cc7698e4b00620124037800b00da241c7e690f911da373c14c803f09f641c2036cd77005e3aac76984ab009e01b4750872d1b9e3b64045810c80df35dc76980310e6a2b247e6890700db12ac5e84049805e3aac76980491f9a241c036800b0e6a01d2036c67b055220847624049a1f223b45648dcf0532002c27d90a6805b00cc769802d1d4a19ec03680491aee12e4762805521822082024c06d093e00b4752802f1d5600cc7698e4b006201248678ea100de205c1df8dcf00163f34484868d09f62554476810905323b6c0f68ed90d321cb45ba406d805a3a940178eab00663b4c725803100da002c39a8ac91f9a241c043806f1aed021e0198ed300eb099475d869b16ea129c09a406f80663b4c0168ea50e6a)) (q (ReplayFast.packedGroup 6 0xcc7e589ff07c6231c4c342f78e26032c784880d15a90bce52a89d505e2295413d85f713460b8452c87f714ae3df451d8a450f5a21c4288861f108a1b5447b8f270c86184469f427b94aa09ec178c7fb144109ee52a82e114b231dc4de8e670daa29143fb8a571efa28ec40d827a85c31fb452a42cb869e0d54713901d0f9d0afe4819002855b004c2a342ab8c5a114421790a9207a4272152c6090a5e44a2115c42d0a4a18cc22f81c318463fdc475839317c602441b3822a853f313c54d86af026e0b4c19e8c8284fb3dac7848a4484f73c2464b89ea84f332c4526427581ba1fbc52c40dd8c663dd422f8c410a4a070c858860b01ae288478590ed04ea1abc641895d01ba024c054427592ce09ce3fc8a5684df18bc2a086110fa21f5c3be83ff080a03b485a87e684db1a44243426b885e029a134c6bd0eb909963798f8484c7184401687d084bf18443ea87d108021bfc377807101ca150c03b425d840e185a12cc5450ed5095e1038f08849b1c641a2424b8a8218cc2c3407d81fe0f547c4407980fa050c03c8020848b2a1c26f42439866065211dce6720821ba401682358e360c12119c6311a9a11447d48f9d00760802118c45b00e607f210fc21f072908be308810c8457117c3198b7d202d08a609690d2844f117c68442258c8a183473d81d103823fe47f680c6844708141cb4203889a322a0ffc76f125107ee2268ac283db04441c587d083cf434c2bd90ec83bb182457941cf800a1b0a0e6cf9b1f8506fe304864c8373183412a81c10c5641047338fa9209a1a2c374874509da02a482541ad8c1a070431490411cce1a2c37480e120961c6c02a8033202213b426b8cf11ac5069e2438e830d221f420d0c40b080a035a0cec45d01ad066e3b98c4a832717fc0808c1b15c10626305864e82fb2364467417b885e182c2288f830c5a11cc32681a50b6242a20b9c5b70c99056e21d80d682b318247de415388b2035a0a4c5a51579051e1ec8c370bcd04ee1e683cf07922a8a09ac407188d04ae30581110fae1f44091c3ff086a1a4483780ce822313c4741401588a610bc30a8014821f043c0888a6d020a2b2a088c0ff02062c5a087cb01154a04045e74015802a4162086c0152175042600a90bc81db005486340e7802a3cf201dc0150075039600a834281c300547cb40d9802a3fea06bc015212102ae00a80aa81a3005468240c5802a414a05fc01516ad02de00a8110816b005475840a9802a24f2053c0151a51029600a8d20810f00540a94085802a051a03dc015029101de00a88fc80eb00541b54073802a035a038c01511f501be00a8d3680db00542f64069802a056a02ac01520f9011600a86ea806700548394031802a3082017c015216500b600a8ffe805700540954023802a19ca010c0150045007e1d987d48037031c2e14015806200b4017802b0c1a18b402280550042079c3278033044e0054114801b044a007c298852f010602ec140874f05950086017802d008a01543168033002a08a4010801f07fe01a47788bbe80d300bc016805d8c5a229202ac60d08be18b40198227044a08045798b9d034609f2022c02f00de00c60178e67005e017485b402d805e00c4016402b808a00aa016c0450066089c114801b044a00b4306805500e210dc7f1884b05960954298874f18760a0202ac04500d200cc02a80d91c1e250c49980cb126d01560198158805b0114034803300da01c4016889f00a900b606c89370066383c016893280e300cc49c889f1d2d01b6022803320ba00aa018c02f0062011400a801f00da04647dd806f01763b5c015406f808a2592036c04512ca011401581c1002a006c0108671003e18343158ed71bf2235c2d98c3880d324ec497820b1265017621d80330c32417400f86f906750136306864a805f00bc01980bf08563c3c36a8003045500be0268033044a00bc49d8e5320ba017485b8931126a338476b8e0d1282014449b405d8066394c82e8ddc809b01340198229044a24ec05f805d08560b2c27d8c9e809b11847a290b91266013485b40658c0e170a02ec0330452089489580be80b3082c8014057882e33b202ac05512c61fdc4b040558ff619bc33586650ce225aa028c0a117321eb2027c6072191013600d801f12ce36b2025c43111dd01263168e0d12b501160e0842d045500de22e8f98806700dc4a580330fd6253201bc32f1276394c019c66f0cd61994338801f216e0c94197832b126e24d471e89331a2e126449880b71e8a00b485b82251b4a340c05086f9128100c63328671060e39343c3402f928e1fec49d402d8196250a015c6d312da2582014c23b18b9009e01b8284803332b41004001800235dc00c8ed3004e09a4755402780323b4c0008d7704f209cc759802f1d49006600c8ea5000235dc01884b91d8a12f4766849f0d3600a401389052046016402a8e771c2e01a4755822704c200ec759873f1b9d009e00c8ea5000235dc01884b91d8a12f47668ab921aa3aca00cc031000235dc01480191db6158c0bf8fbf06ea3d940408124803300c40008d77097a0122000c02900323b4c0158ea504e23aec6688043005a39dc12e8eab009a088c07787511d9a064c11280fb199e334c25480331c2e018c01d81cd1b9e02140498027000231a449280e5102e20542b38569104e03848038383070e) (ReplayFast.packedGroup 6 0x192e3f689c2891f290c506899f06d227ea1b2c42b08a633541b28472807300e4247463da09a00aa020ccbb0081185e3fb8a3e8bdb1c642c145c78fda30ba2ddc6110bdd16d663d90668b3b187c3a545878d7e008a2c2c7f70fda2b8a2c1c45301d915e62268fde863f1f5c3e986112099094e223814681570c7c6a482530155020e2fc859e80bf00e4041805f100d15c64418580817f31ec22886310386080405f80930aed062e8478d5f1ad6062c6b740b9817230ea020c0410a463c142b686fb1bb609bc25f87fb1332281c50f836913e915b63fd83ac8ad31fb45fd45638fda2d3a2abc24d01c2008c38d909e8a8b1fb460145438f7e38d229bc7ed175914a63f68bca8a471fec281c7f71449140626680cb04a113d63fd87f70fda304a277c0cb1439137e3178cfa897f380425cc24d046a00ca25bc63108be1f940608c4f0e32038205ac615016912c603b80e6895f03a416644ad878215ec869449f96162f0c1b48bde892f15c44d0898501fe27f2246c48d0a2e144451f448d9492147451b44838c42187c4dc447f93c23c2450e440b9a6a25f21fec3d71a650f061f7813b1d690efe21b8f6282bf1b3c04984d68277057c09d83be82bf04ec1e0415782be055c01043c187ae0f4c55043bf955a0f545de43b39472144452143a58b0626021b3c9b306431fbc4e142f78b3a16944c241918022049c6b14089846e0642020c635008202240308c2305a30a34104877a83c31fdc5764089808202241688c230fee0782168c46f01110b263f687f714bd0a363fb89c083f31fb43fb8b5e83c32704106898a8163260410689b681131fec3f687f7144e376c51240698a222872020c1c30c6241ac1d284371eca0d9c22d828d1ede080406a82f700d202c461f81e100820b241688413064207e40444367874a10dc1d9845108e60e4c31884510402055462081c3187e41845be8367202d0ece1d287fb075f31dc1d6c7ed144d0eae3f68ac6874b335c6e88e24874701c417443918fee2d721c3c56f0c1600943a98f0b0fad0c2620988992081025604a8308870b1d9c40e43818e021bc401143758f1a39021b7c71315a90da619a83c919cd02561d68769190101ce22d828d086e0da400c823100e6021404a8f6e80330504085801886db107c0ec436b8d7e0c9403c90ca86d310dc1d74359901219721abc71d08ba0c8414684f518c90d56334866d0e461fa210fc445079604bc0f7885510a63dac43c88951156087a1a8c07121d90ab6156848c868b0cb443943439e122ffa18cc0cd1fe2401217dc60507b10b86096827d888e179a056c073015909e64af906884eb2b6c2e08eac84e704bc71c40dd84f209cc17d90d30a4a0bdc4d1827d130e037452a8275042a288213ec27905f609cc869852505ee268c109821104fa295213ac2e104ea0cb43fb8a5685c30c644c3827904e6149417d831b14420854170431b88be070c217903b0b8e024488190ec86330bec139827904260b8663b89a284e70c64510827305f609e417089bd0632288410389a31c9a0c1c10781b914a90c6617d89bd04ea09e418c831b14aa082440089a286370bec44d82e086330bec17083191136295218cc2fb085e0b844de827904121fdc4d18a5703820c1c7268fa90c3241047338453192e1bcc3748be9003e1e2a17dca590fde288413a87eb065e295a170c9bd04f2261c1058205041a28844d18a55044b0bf40e8860d038218ac7fc8fb904aa37e47f68225159e17ba13ac2fb144209d418c827284eb0c6c17082fb04ea288218cc31905c20bec510827906360d0c4de8207134639340dc434385f62884170827906363f244d1820704ea26f218dc31905c20bec5108279130e082c10889bd1346117c62b431994b20bec3f78a2085f711dc1f6827905c2001c21489ff08ee33544ea8d23134642c452c8ff91f721abc229862b130e081407f89bd0ee21cc47c18c4112523f841d48a3b12ba37647ec82a51f4e08fc1d18d611cc90b8613c8a5505c228841078215137a268c86985250fea296417bcf9d00763ea2170c27b05c2296213dc4531f6909e613d831914ae38344f58279063628843f78a5905ee268c73387531f850bde18d8a2105ee275420c87ef14b209ec18c8a571c1a27ac2218279061618ac17d83ff086a3c2c3f289ff16f21c6c38c83d304c611b466c8a4c863709ec18c8a571c1a27ac13c830b0c56114c7fc8fb921620cb43888b7914b229144ea8de9137a08ac15289a316fa239451d431984f61fac3fc8a5904fb42c4510427984f2275417b827d14410bde13d87ef0ff229642b78a5684fb09e466a89d484f309ec13c89a31a4628843f7844308320c3452c8c77087626f40a98a11079a11b413e88aa84f309ec21182f714421fbc3fc8443061a296452b82fb086a3c2c4ff871b0e320f4c19f846d147622b437c884504c609e217dc27b0fde296430587f914ae2ebc3eb8a3b0daa014217bc2d504f618ac2298ff91f7242c438886af14b21fac52b8a45225e27fc3b882f7137a3e0c152847716fa3f8451d80a11b990bde30282891e122a3c42888451246407421042d790a2214c412889505ad0bce31382f685e31b84028427b94aa0bc41708a5905e60c5451d8a5504f617dc4d184530fee295c6f0832d1c0229142ee861108e2187c28887e50fce293435787190b3a))) (q (q (ReplayFast.packedGroup 6 0x1dea362c08309be3124390862f00821a7433f822f0da519f612382828ba3263c05089aa816314440584295852a0c022e7c6191cce2ddc13941558fee05541d2c7fb1699055610b8f0502aa18842fa87fb042e0ebc36241558c421fdc0aa426591ea23dc7b5884520060f643d68b64829321140a4415591ea3dac8018a1482930f643d68b28816314745ac40838292020c13280b100820554199c7ed14810996041814904ca19fc199822b05910cce0a4808304ca19fc21680410c5e0ccc4ba898d0dc216147fb800701be0e943a3874d019238ba199c20d0c950996020863510fe0554132863510fe0ccc1a4c7ed13190556229862f040205546a681c3085e1e847fb87e501221e4c1a484128667353406184530c5e0804096906b0386010410989971322111c1e786cf085e09ec7fb87e506161c44048878f210e104c43b83331f4915363fb8a8485c3083410987ed15dd09964bb82131325020e0a482e10c5e114c78287e51fee1e5c0418b970fee1fb45da8bb70e32094411780a5171a2ecc1b48af8810718bc0a482e10bea1534084822f0c3209942e780410b4a16742e8867d01061fdc5dd467d8fee2bea2e8c51d13dd173e3fb8a9e84cb15340a4862f08a61f943cb8ff70e3217b401782648a9b195c170c2e10cfa0522170c14905c215322cfc7f717a9153631784530fca1e5c7fb8f0514161fdc3f68a3f14821c64128822f014a27e4234ca3906d22672170c2e1029107563fb8b828107040404181d50ba2173c4248847117e234c23442f78fda2c8a170c62f1fee1c4422987e50f2e1e3c782804104960424117861905ee1b4c170877b091a028427b87ad14a2262c42488470b3e040445f88d30ba2173c234c4e108d21532170c62f045e0bdc084861900820944247861f0a221a5432188f511ee2304448884503163a7c3d680c312e2265c4ca82e121b11b8e09685e68da73c1402089c913a626443fb836913b209444e3424b85921ae432d86950c9608ac36788710dc21444125898c8d9f1fb44d4424b81421eb44248845117e23dc12586c58b4a190a125c5d10c3e13841258a4a8d731fb44ed46b18fee2c7a353c7f717cd1a7e09783cf03e519de288851d164111a636a8676884b1fb43fb8c2a8563109437087c90f5a02844218849188611a443a82b08d3b1fb43fb8b868d3714447c546998a22400234ac6211d011a063f68b068cff1864084467d8be2042439546778eda3e12332cb9109d22bea2bfcb3715d613a453f45718ae215fa2edc3d51d3516b64d387ad13b1167686189928ac714744c5454591ea2304578818a8a331fec2a245178f92176a024c45f00910f0630e83c0831714442ce416982d2062a03ec41f00f912fe27a892c8973010406e449f87ce1e22171c3c505c50f062f988d0814b10ec0524251849a10d413980330bbe1f4c379805501c21daa0a4c7fb04a205242b485110a8909ce21a80330fa90526128862f02920f041398217038218647d490411cce1bcc2ab84ed202109ce1398c7704262c2c2888b0c8783158c109820d078231dc5a3851d16990f06589851716190526128849f097e3c1433e827302922d1c5f98bdf0d2a169428a812f079e214c5f78841032a12e41e08bf4897304040818b0b09722f0a0a4c67d1e0a14642888b4917e205245f09003025e0f3c4298841032a19945fe83c1a01616b41e046658202040c5868bc5097312e4820456395761474562449f84a2117c25f8c77049a03b478286f304de19cc24f8bf50a222ff224fc5630a22127a2b1cb0d0cee2f8225fc251075f0ebc5fc851118010ebe28b851d17e509ce55d8511157909463fd8251075e19945d18a97165e17d47828b95089209ca128c7fb04a20ebc2b185690cca19fa128cf05097e112c33283af04a21a6416f8bdf0b4a04bc3408e388d3312fc33283af0cff19fc12842738b4a09ca33fc5a50bea3c1422586211c72190c09788f51ed619fa25fc3af168e19941288f05167a111c2fa85a50fee0f3c5a6824d097e41047338ddb0d162cac2ab80e1051219f43bc909f0c862cd41f7874511ea0cd420e8d0b1a1e11a225fc5a50bea2b9c33e8643118e23dc59a8845097e1eb4595425187562aec1288a7885e70bcc55e42518c5e18842fa87f7158a093455e8f09019613347b5825111ea1e5c3c9864300aa098c69d46959576400c5ef46818bf23c3411d8b0a8cff2cf47848be08cfb187c3108b488cf70c34549459f8bea167a337c66f14d519e63d683d916cd12de5b78b02875f1fec1d783ac895b1fb460443af875e25f433284ad16162fcc33c861f0bf2169432188c711ee2f0c42284b716e2402c8148bf48cf312b416f459f8142167a338c7f7175512b6332845f0ce2093478290ed01da1e5c37982631a7619cc256467786d22f12339c4350efe1f4a338c97d0cca43b4060879721e209bc33887f7180119c669d80c10e223c142fa861f0c8623d447c88c11082167406190d9025a1fdc5898be5180e0f3c76e466f8fee3c1487680c1158a2ab43cb87930e3201541318abf06d22a8c21a80330fa519963fd86648cdb1fb458a466b8fee2d32332cd39075e389216fc7f717f106ce16f81b2849728dc37089d080d301a450d4127824e02346b1415d82ba1e6c125465d8196196e3f68a4a8cb31fb450b46578fda27c232ac7071e95) (ReplayFast.packedGroup 6 0x409a0eac5110b8d02c60a484ad0162085c33581490cde1fdc5898c0b075e04c42cb8621037a17d432190011c7223d45e483f920161e32058c0b1042608340f040b18cde02c43fb866f072214641ae85110c4219dc129900b2066092c4288845142a1eb463081d484a71d3c129435d8262165c31085f51c720fc44d385f50c8623dc422835d18aa1eb480581d48a3319bc1c887f70c4217d45928b8515be1eb442288f70ebe190a1c8c51901630e443fb80b115da165c30e85f50c86400447b8b39113a402c2a545198fee17d431a87a1097214642868131078619dc129900b07b617040b2863a84a71444129884710821c5407f8bd68a3304c42cb86210c8638e447b844b0892211450a83db069a1992256c14905910d762fa864311ee211480087ad16d50bde3f68b2684a7147428885f50cee0f645eb424ba0062faa0c8c8450fda1d2a0c5c0ff12d105263378149038618cc06090ed0e221e3c0c882f718ee092c10986370c7e14948698b11161a030c0af812d0316231446e835d0ae62c3c29c85ba84970bdc0a480c10e361c64876824b005e3802125c66f029206442d282f718ee43b43c780c10e361c644b385f50a321e741258435095a187412985110c8623d447b8891108a19e425b875315fd094e5d28b0d178a094c5f045198b4a17d43ca807100aa098c33984ad0c3a1464288864311ee211444e867915fe1cd45874519961a2f145fe853b033512b65ff861f0d310bde0a4819121da1e3c06087110c66070c33782f7042618dc31f852521a6030c0af812d0a321eec0c588c511ba0d742b985390bde19b430984ac85ef05240c880c10e2217d42d285190c3e14442a28642832319bc11581910426308c29386ce8323030438d90ed0cde0bdc0c8842f0aff1e74125c0c10e32259c876845f03861d843b48e010afe104a0c8c5090456092c0c8457f852e244c3d7424b81821c444b38c53049506462cb85f50c3a064432188f7108a1cfc2bcc7ed14090bde87680c10e3201c437580c121da1e5438d8967038619bc17b84290f4a41a217bc5090b2e17d430e81910c8623d4460822b01821c444b390ed05ee062c06190d907520d14125c5f50496195a1a2c42b0689142633780dc829317d433786350292037469c861d0b2e142403485790c8615fc67d85dd0a4223dc42283a308761caa2bfc1650fbe39bc82487e88af319bc0a480dd0b2e187469c85f500d2190c47a8f6b08fe26ca284c56d029318d40a4887f058710b4197800682930524216857f1bb6093430c904105861c74174832700561acc18180db20e205fc6b142c3829218641268ddb0c6a19bc06e859701be15e416190490ed609cc0b289b10e3604cc8138e931c161acc74485091bad0b0e2bc81490cde03742fa81271362165c30e89af135a42ac19a84470c86235416145798292376c33780dd0bea04c42bc900b0ed61a0428883b318c228322bcc1310bea049c340851113f609ae6e08a0c824f399c379824d1bb610b40e0845301ca1c6c0e2826b00aa15e414b8011024d15fe0a48b6d0c9615fc337865b01b91a062cb861d0c8638e447a844b1ed63a1a32dc5970bea064471c844b0cad15fe33780dd0262192a0a4c14905c30cbc13d414988a6342433780dd1846165c30e85f50c9604c40c886430afe38e4193844905c2052434041918a22196a053c0e50e36071405380551fbe380c0c882968fd304ec1f78e6a8fbf04cc0988b3c84a704cc12947c58a22213a3ddc7ed18191a665888bc70d322ffa170c2e10b2e18742bf86430e3a23d447b8f6b108a1eec0f880c31bbe247c7d542f785ee40043e247d39d2a11dc20183a706011f163f68bd88aff165c30e864311ea23dc7b588450afe1eec78487ed15fa40045c947bb8fda2cec1ec8aee8aff165c30e82f70afe4004111844b171d09961328642874709341d186f30fad1ee66418f5e8a972bb42a58b5a8f5f252486c47a58c66117c5b4852484fb04cc13e404b851e012c4a4475f8a221d7a3c6c61d0bea301c29d88a3099a30023c3c133026226c23b5d0410efe399c0e0842911de077c36685cf0e8e0392293c63308be31048698525038610bc81d87a10122149a3b2ce01049a43b406086af00651d7e28e8c2c8eab38046f0824d0066177438d8ff68ea704cc3c884e90bce111c57b474f87861e823a5cbdb09d22c9a3a1c3d513e91cfe27486ce8a9714ec080854a8e6b1dcc67f47338d5e09e2396c4cd14391cae4e587ad13311c562cb820d198d09962888bfe829323dc13281488da70f645e142df8ff60b7a337c6d30106185a29ac7f716a90556109899c8107020c369848c8107055436980830b0a1c5463b8e250ff619ba041c6d30c6a14d40aa8715097e18c4041845b21da31dc100835b0af6169475e47278d1a09ba38ac6d301060554164842f17c5158e7ad8870852b057c14a84d682ab158c0aa808309be15322b1c1550ac6083c36987150fee2b1238ac6350b0a19fc43f456382aa020c31a862f08ba1b4c020856318921f942c2871f0e4214d405280bd1b8a1fdc7d1470f8fee1fec56246eb8d1a1a447c246d389be020a362ca930f5a29c20aac08302aa083469c811b16da0a320aac0830c6a18bc22e84df18921f9438f87210d8a12fc05281548d8b020c26f86350a6a123402086c5059219fc05e8dc50142)) (q (ReplayFast.packedGroup 6 0x3fe4611836504a914664c083330a3208944c28c2312e225d442d8d1f12f11466858898c8667262c85883328a170cd408285d889ef39b43f882bc85d7142c83d84dc800f25f427b8989000e26043f782ea8037383400d42eb85d63834060801b131a15bc7e1836586ca0092175c2eb02f2157c20142eb82f2183412a8df90a62170c0d68402813f14ec04f82ea8a2f188c7c844f793161fe44be44ad895a19ec56244ad86220c3c546444d8fce1f9441186af026e1e742ba90b485e710d406b405d889a1c743e982e8800f0bcc02e8c2300ba26241798e0d000e260205fc0bf21390ac621784ea800f0ac411283651ff200941978006856308948588365017a3fe43158fb91e0a1c6401280710ca2193c30385c30d7a371c4b8898d062e213449589750f661ce2003c47707ce42c40038255082a181c24f812509ee12b41588a8b155202843708e18856306ec3b88e49020a2a4454e8ab30512111c15844f794c629945338a6914e61dc41448447066a1f2466589190e7112b6858825515562adc303836915b912566388f0880bb01744be442188b211943f3806f0f2a1e6438c85870eb901764c482f308420172249c711208510862b784038fde26321ecc8590a2d0e1e038846486db1bb4070405d93120bcc706805c85b7100c149833a83c73a0c7f3875c80bb2624179898112fa1fbc4be897705b6030438d8719003625d402e898d0c1609ca02ec30d088625c44bc83d3067d006e06090ed08be070c315860d00ba351c2988b7d21a614940f1857b02be006a16dc975061a0b6c05e83651b8626341c38fc285b725cc517853105b603744c681ad847606b216dc4211ed622ac0a4836d07b2124416d442191ce25ec1b6c0a71319027e2b988df10f5026e4288845124622841b684210a7a14fc04f809b0dbe1b5c12942f385e62622212c6030dba02843d682191bc90bce1ac90b105e50ebe6e080dc85e70d641d7898b084a1fe455d8a97151a13dc5358c7705e510963fc8abb151a1b742128a6b0c061eb40508849117e379455e4425887606721fcc6031e210ebe4c583af0ff22aea1f8c4971c8100a621c870100510f6655883cd15790ebe1ac8439033a182c1d78cdf0ff20bce1798a78875f1fe454b43778f123b521b2c971014225d21acc98b06671fac4c642259f7218ac7fc81c10c1a07441128d4504aa3fb456c41e183c21fbc3f58ac483c32b8c3fc8ac682ab049c0558424824f0434055866f0c6a04840938c77014e0594169859706ca05540ead0491cdd0556055810d024e029c63b866f02420b4c1b281650fd1029e73386f31bb61864126843b038211641ae83a3014d049e0ea8121821a02ac3378453045603741998c230242316c4db8a0b1b8227e2090c76b024d043605581550156043416f810d015619bc1f8812103c20ae622f863312ce406c86941e183aa19bc06e8597015618d40b283651cde41241ec41218cde043405583f101ba165c31a81d5049a078406090ed12ce14941ac871b0f2a339463d80550242098c2e082b883c3043433780ab07e218d40ea824d01ba165c2fc83af02620fe40f08435201641241ae833d06ee39ba1fcc5970c3a210c4228f6b11ee3ca4034864287e31fec58543d98bf20b4c2cb83d902660e743fd8bc287b31fec5ef42b98572390a1bbd09320ae0ea4038900906ed07863fd81e0875f1fec5a342d38ff62fda0eac0ab0ff615a2086c0ab07f21ac428485970cde02ac19983f907e20b4c319810d0be243b481d86af0d4e2574641879d02661d840ea8f850b3e314c38442d38c6604342f8822f05a60ebc2cf83d9108e234c3fb8735184d1236098818a87f319bc1f8833320761c6c21783f9081b15fc87643f9a1da0934375807087e30ccc055866f0c6a03743d08597078626741f8904907b605941b28e6e87e3165c2fc89b70262062c4fc43af8fee30a2199c0ab06650e761e3818b83160f620eac1d507b10e462e5881286cb04cc0988b3e86bb0934139829f8cbe0a7a093c61908760e8c0934359849a0304876871b05ef1e5403880550ce50b4e21a88e920760f6c87686d10f3201c401986730d1e2cc215cc0ff02022f4a14fc71b01c9094e249849506b1092e1d490d2842f32443c086cd06f20ae47e241fd88921e441cc41e18da62c2a0eac0ff07aa25a2055c7fb015506467b681498832110c72840b78e221a52055c7f70156052451240ab812a070c0a48451015610bc05b88eb1a0e399c8208f9d1f52426c34590710e1207f43668413073a03c205bc149016e084c3bd40b78cde02ac04a81490a4e1fdc3bd84b90b2e18cc11784b9018243b422881c314a214ec0cd829f140502ae04a866f015602c6058842d08a2070c06090ed0a4a0e4c357809104f102c64758451038618cc06090ed21a60e4c62086af0752012c6ec8fe106ca02da055c1490156084c3fb82f681571fdc0a4866f015602c430e85970bea1a7417b87ad108a23dc0ea8642816330c45928b850dc221c461640ab8292123433780dd0b2e18742fa864311ee19bc04a842b018243b43578451038605240c88279081a0b4a04ac7f7029202c42568a25012a08341464095851a19bc06e85970bea1864086861b091a190c47a8f6b026238e4225844903e21fdc06184531cce4104345843b038228544f780ab0e121b3436490ef012a) (q (ReplayFast.packedGroup 6 0x39bc763812f02621ca45f642dd8696113c00b42d3a01602d456d42178cbe19842b441fb8f0e40620eac5f90bea29ba01ac03506f907161a5801712ce07ec0e285670696005c10b842908b6070c06090ed05de075214bc341004509d623d851e842f18d438784bf0cd60b720fdc1c50ace0d2c00b845b038618d40fd80c121da1c8429282f904f210d425f41fb8696005c22d8f6883ab1c8413c41c58696005c0e284291d2a07520fcc3431495075628480dd05920714214834b002e18546a687d50852116c0e1847305da11d20e2c1c50696259c00b41c581ba18d425f866b0cdd0076025801d002d058e1ec861e803b347c69c40178106012c00b801d08a610a42b380df08e60f6c0b280c92032381a00ec017085207ec00b801d04ca0b2200ec04b0106159c0b28017003a04c42cb863503a90076101801d04ca07e200ec163201600720b1c127015614d200ec5670c6a17040b285971efa39bc09987f71685005e3fd801d002e020c0258a7901b31fb4563900b05ee2afc6308aac803b005c3fd83ad024d005e27a870f002e0c5416f401789ea012c1698083042a0074198900b0c6a058c00b84ad021a18542cb8459086a159c2e080d9198623bc3eb857f0dde07143f14163a016159c0b2863515b61704737813102721fec55640d98ace18d456d85c104ea39bc09884ac803b012c04a401788b20cf421a85670c6a09d465f8611192223bc3668913052e383c00b801d02c60d9406c857f187a0e9c10b4365867a0f741dd42d3886a020c02581c10c3202548208e670efe1de4169845911de38843668d6301ca0dcc25842d38ace18d480585c115b60594737813105a50b7e05582de85a704e450a87fd155902563fb83a481070374169809509b23dc404142d3812a099416986168687145451a42d38c5e0054164426588520e4a04ac7fb05a617d42948365042a012c5a58621012a1fb4606830720162c44602820906863dac47a8264812b025456042d38a520d9416945298a4608d42b6436586ca148a1d6cc9507590d9664a856c8637032c525427f9e122144422901d1bd108564ee87ed04fe3dc413f804b063608541078209175a0c1c57b4215965e2ccc10a852886370d94025865b0a6e0c6c80587fb17522e9c63082f71729196e1b28235063514de3fd8b2e83fb04e40fe4529860e2b9213fc52904fe2a540258b2d041a1fb43fb8b93172214b67be81208a5309fc3fd8b8884ff347c13f439387ce0cbc439427f84fe0d963fd867086270c4c544427f84fe325418dc7fb0a6d09fe3fd8a9701562e8a025c04b0ff609fc4fa8c2305231fdc501427f84fe012c3fd89f5063615e213fc63300961fec13f897913ea043400a857884ff012c3fd839318ee14a209bcc7b1fa1009e13f80271a29012e025845f1e2a0a440258365026d140e21883df0cb504de6e88431026d0d963fd82910eca0eb2148c04b08be3c543fd85030ff60d941d64227847a3a12025c227009509a6296826880eb1b1456b404b8c66117c3fd81c30096389429290d318821e94219807519ca23bc3378166809719b4319845f038618d429290d318821e944ad8ce50096024c1989121097e10d447781670cde31f430a8d3b193504de22f81c3018243b409b86af052209e2336c40d0ad9012e020804a8cd710d46124665887a024232dc2371c3518fe1478fe486cb10d412683648c77165406e42dd98ee043216cc69b0f5907be0de812f05ae07bc16e82d91df5186e222861a8123070c22f80c121da149404890d286e31c741b84637866a111c67b8e788c3f112c344445588aa1c741dc84110601186e105895881f3100407c46139b0e3adc0c08e568123024468945e98e8e03022eccd8b094e1a92245c0430915173635780228a97178c2f4854b220d172e16682cf0d261024639440d85ee10d406082350e3610322e3c3d7067d16ee37c824d175e098c1ff871b0fc61aac3ab43b788020eda2d7d04d07fe2c6c01787e4883b093487680c10d5e098a14dc41d110e0a6c412402d849a0a7c016439181fe06541c8818a8b4b150463a431b863614922cfd0d3075243b21c8c39110790e6e09c839b11cd0a7680182bf10d621443d1829c8b0f04bc1e78dec838b07146548162853b221c03e425f8262166c0c541d38376110420c833501fe43b43c785e7028e224c44a85cd108a221c419829d03a5039e073825f0dde1bfc3bb807701c912c621a80d90fae32747ee42599cda204429f40e79006097c131877d0e42039205ac0b50dde1bfc25880e10ef2096205ac6150fb2200c05a877f0e42039a0fbc0cb0e2607dc77390868aff1bbc37f80708ad31bfc05a45578b2240322a5c0d90fc915166358ff303ed0d7e12682e919f6177401542af86be0a24186888b10ea42b4157435d849a0d721b2c23504a10d76393855701da03843bb8d88805b0934131802d0de60d9402a419183223c22128c1c30a4a117c87680c112261cca11ac23504a10bde126835d21261e6417b4239847204a229fc41f19790a8620f82a10ee6328a293c2a10fe239b2082c1051f5a0a82082c1050a4d14f6065836e84af081c64c82568a4f1dcc1af451d8b5e3b821b2c0711c11066e29d858f0335001e4c48365000d14667fc8fb9004a146205fc7310c52325c30580be8a3315ec328436593020ccc28c8607044a) (ReplayFast.packedGroup 6 0xb4c217805d00f6409416886192082399c7b18fa901e2104c3668cc517d101ee034805d051a01ec3bd867f01ba02b4042867f01ba04dc6e9805d0fee262c055813107aa28fc0738a510be61cd40818242826f0f8c68d40ad8cfe03742178453015a399c02e87f7131627bc05583d5089628fc69280fb09f6358a03dc05d051a01a42178cc500f504865288369142902163fb8dc1142901ee02e91230bf20724310805d00f621447b5884511ea32c43fb85ad14a228fc3088275021218ec321407b9e121fdc52440698592017602e8069069601ec21780910c6608bc7be842f018243b435789670456010419683451c021bec7f085cb0b6a436203dc05d00d208ac03d86cf042633f41a4407b80ba01a403d90390d7101ee02e89670cae01a411586cf0bee030438c90ed0f1e0a2403d86e50cb20cd4223832f19ea0d2409083c7061e051c65780dd025a08b42c190d90d7e09a409b828080f70174034822b0d9e030438c90ed0d5e2dec78283510f2a0d246e980dd0242187402290010a1a0cbc35f875c80bb01a42298b7f0c9601a42298b7f00ba0824106806906923d5c367405d80f601a402e82dd1efa02144bd89730cde0eba042c069090601ec02e8f7d069607d404289b9136226dc4c783691376378c3088563135502161a5806903ea021410780dd192e07e2107c4df06ba277c4c9836913d107e66e089de83eb093421784530c32410473381e51f6e41343a3802b204d02160348f7d03ea021406e41f580d23df41a5895306ba1c44247869508d2282a042c26b1e12214c44a85951eee0bbc505407b80d20ac402ec06900f6017432581bd00d201ec241865701be021422581f510a221140fc834909d21b3c21684ea83f32144491884500d23c1406e83e31a360d1436785f70d72107c79587ad065e07e43e482cb19ed07e64288845196217dc7b588f51482294c23d859503f2190a03dc0690cb2192c10782e909be1e3c06e894f00f60f0c1208370841f192c0de8659066a01a424184530cae037c223808503ea214410786530d7233dc1f683c91911083e03484830cb2192c2298dc101ba18bc3f2878f057e0d22042c65d0cad01ee19a8449073501a61a5856d0ff601a40e1896721da117c63b807b1c4a434c3d28b7b1eba04b407a80dd19d627844cc8a07010a272a03dc56d00d231dc3fd8a1d133201ec50f861101f210742908a1b0daa21c44e5407b83360da406e8f05140d01a62b6824d069601ec22c829f05a601a4268820f1f5210ec7338ddb05aa2fa47ef805480d301ec78287fb0ada00b460280dd053e26cc50f85f30336266421d8f8f06be01a41ca407b8ff615b41a589b3140e0cec69c86c709a2083c7d484991c9a18648208e671bb6023c826805504621d8c03d821686771fec4d98a0708920cd46e080dd0972137c4e589e1136606f450e847f01be032c4288c7f19ed083e1268d39041e134472682e90c3210ec31e9040863f26c4507833b14150c0670086fb0ec20c7c3ce4293853e091c1f2830108aa0a4c1b543958c3a190c47a8f6b08fd0e4e20b8c84841f26b410789e086cb057c2f74357802212221a1c6ff0dde03820f8c4270f9206ec62a88431ed6145c28281f08683165416cc5f905b10c262248308861f084c2fc8597061d0cee2c582ee864f14f4406861e84e70f541c8405791ce04e40de841700ae0f1419a8272861f04cc1ce42bd963a18743218e3911ea23dc09c8f6b108a3c245cb821515ea2e6c15e8b6283ab23d447b8f6b108a239c0ea4309861e07da181c71b0eb50abe20b8fa91f3a025c07d82ae85f31f243ba8ee285df17d43e241b1899a145c45d84dc8297052c0d842ed92ce12fa16fc6271e7106b67c781ac85bb05b429642d78bfe3142134c6f504d10176193805c824305b409042d3880a152a14fc667053d00761a5801c81070d2c04140af815e18fa055c4d9015504360b6810c84e7111c16b41ed896a07b210fc20b043d06e62af81b884b312d483f4249935e08244ca42319396083c4d5421798ea037203dc1bd027201ea100c335079229da0eac4b717bd03e637c841c815b0fb42394085837601ee22383350c3a0f242ca87910c6e0e542eb8fb08033006422d81c31f3a186403d843b02160cec1498308803302cc00c8141015a021200cc45b0462080408580190bca03e20e2c0a1066a0f241504155866a0f2412c4127866a0962083d00b046a16fa072c7611a39036e22987a107d2316c08d40d98272283204ac43507d232aa044c249050501d63958a1a802f0d2c00b8075012a0d34387808901c9025616e80750696005c0e28095024e0b7a04ac635062a12fc37e835680eb01d404a812701b2099407240d98696005c03a8cfb0bba0ba404a8127038a10d4805835f0fae1f5435986d50eda036c2848c970ff6036206dc71d024e19bc53e8a7515022a0c53f87fb10e2144453c8a6107820c9c07d83031ac6036c83840e58ff60eaa04ac075192a15b403a834b191e005a03ac09500ea05542c24075812a0d2c00b843500ea0cf4646845d0a9643bc38785cf021901d604a866f20162b6c0e2834b002e01d42e78d2b0f7101d608681d50a9a1884083864311ee21143fb8074812b0b240e2834b002e18d421a900b08f2185410b86ef04e60b4c16e870f012a02d439085c11d9203947af81650d56))))) (q (q (q (ReplayFast.packedGroup 6 0x61c6b981831ac9061e0c3818d1c8d096e2168cee815f096c13480af05ee02ca134c0ad00b901565bd8061022e015212dc05d079a08ea08bc33d0032045c2198353060e037470d837b02a20ef412d81ae84931a1c346875c84873c4c21d8e231f5106862728576802f15043058629034209bc39385ef0d96038428e4007802e001a120c017156908fe00b89448477005c5094231802e296a117c0171479085e00b8a4e842b005c4df4213802e275a107c0171349083600b8a468413005c4c440d5802e28c2043c0d5010d07f63f78a2483f3075426441f59626082c57641e58fde26a20d8c99b036226720eac5b721e506e637b8ce880cb18ac32880650c9d06c6287899e835718347bf80aa83531e0c19e83dd047a089c1be84152061058e3138326829b16c431481588283168c34f4139883621b4570413788ba033a08dc3ff0b2504664b38c7a821b04941f8410b8c1a22e204dc4cd0c4a18143e481bb01363c22078c30d0a0d0016002909681db03b407840f58c1a00643ac80dc81e319543838f2f0f623d62076c76d11e21c1c7a687bd1e6102ae00c80dd01560156059801900aa037205dc08f0175015672690411cce1a2c30c904d08761c5c0158fa900aa03b484f845d21e1039e27980cc80ab18bc11d805481b7005c51189d7061a27b2057c01714020f4c511401f88de006406e801f015716cc3148d44803f02cc00b86190a4202ac02e40198032007c64380af00323f24059c0d9014902be183801881131ecc7a640218b7a36aa00cc0af0032183400f8567038218ac22e8e0d1bf2033c01b864f0b7a320c4ae87210a6602a43618f650166139c26a823f200a042c0d481ab01120082057c01901e2007c00c860d0ace18ac7068df90c9e16f429980b30c5618340e0814307ca02bc2f784e709aa044c0108401029902be0a1824707ca0ee42a34019802e280400f8019085a3d4200cc05d0fde0062039c71d08ba0c9414940558c3207048208e67209a13b402a4019803e02bc039801905d902be00b89bf14ba288c0578a131eee225c46f8e4d18d6293a057c0170876186400f83a30155007e0578225015e3f24041801f140a1fbc4fa40d98fde0172057c01f010a02bc3f78f7100b902be00b801f010a0c1c52e408b802e26fc6308a12810b005c500401f8ace02bc00f804901b1007e04287ef003d021600b8085015e08ac5114049a1a601242924055a0220152024cdf90092067c045900481b3434c0a0845f0a4a183431681c116fa256c08c80930bde255c1aa8546815f007c3f780d9044a26cc06c80af003e036c4e580e7143e03c62dc8df881cf06f430687c90bfa3b5c12a8a1b0a1a287437081b081b70364306801f086e3d947dd8f6301f618940de8a1f143614ec2fe858f0e5a0be206cc05d002e26fc0f2842d002e27b45278a4701d6032c2a28a12818b1fac5a640af810a089400f87eb1449021600f804b802e1fac52d401f802e007c042834b13da06e44f8401f8096007c042860d04aa14c452584911469012e00f8085069606e200fc01714ba02140258ddb049a005c8208e670d161db44eb843b0c320d2c0e08e4d1f520abc3c58be91426116400f4085809602143fc8a5e810b021405740b78876054a057c04b015b005c055c7f914b5029600b8a5c812b005c4f6404b812a012c04a842d01d607048208e671f523e740788e2112dd0256513805d010b0d2c041cfa91c9a4104733868b0c3207043158fc3209a1c5c3c580a520223fb4825405d802e288a025c017044a2972014c0af0116338a00ec029063a091c062401780961fec073801d002e26ca00ec01d0097005c2914041837a058a00ec05d0096007429085dd19f6085422585f103d6005c6ed84d10082037437d8e01049a021431d82f7006602ac38d81390fc238e4355850d0ead007600e84df01ba0ba43c7804b010a325480582f70c7602ac22481390106190462f83b2810702ac09c8449010a402c78081eb002e025469c8e38803b012c00b8085192a402c11a82f70106007431d80ab012a19043fd8c61143d0256042900b1e020c1c04a40ab802e1fec50340958c4207ac00b84d10c861fec0ea4085802e01743fd89f4809715b400bc085012a012c06d8f71002d012e04a842900ba012a042c0850591012e5f1804a812b021402e8290810b025405680851efa07d402e8979015627e2056c0951ee22db400e409581ce01740568f7d021a02dc04a801712f1025605680e7012a02de02e80db0491025605680e700ba02dc06e809501b203d417b8755139226ac63089d281eb017461189c681b3378c80589c6816f3df4073805d046a137c4a989fb135e27e405b8214812b02b47be80f50532039c241805d02360bdc04a82150b2a03644c789b905b226da06cc44b090603641d9853b026e07f4506413798c20c7a06cc5f71c720af406c411b80ba26544fd859505b227e207ac0e709060174805835d132a27ec4fc834101b902b607380ad0236005c04240e780ba259c02540ad9ee2021602e857880f70f141c94069863627c202ec05d0a4601741a5845300d2070c87680c10d5e434c29280f5059210bc3d0827b0122104c15a80411fc23e12034c05d00d201ec042883b05a1021603d834d00ba0a3403d80690fee12e430e831500ba27bc51f859505de292203dc45300d2) (ReplayFast.packedGroup 6 0x7be00b81ef05c20292120c1eb02da034443f41ef847602940f78016845705b40e480ff06e907be0978449058601740b68241089207ac1158095058e02141f78335082e01ec66081ee858f402c11a821701160372161c16d03d608ac26f82e901ba05943c787e9058a402c10b42c1826622ba0abc1571ff90afe1ea8a02857b3c2407f83b0843b09a423b418792ce061a08bc3df022d07f60fe84a504390ad6098813316810a2e0ba8d64818f0494063828a855b081424642a7845e0284107429f8fde286a14dc6470aed0a4e3c48125092e411c72c426f860e02aa135c3dd170108c67968f2509b637c210ec21d0946364210ec4a103fb176425486a483eb177c43141f387fe2ee20b8ce731ae605c472341e99ce205c472241db83ea08441028b4c83ab07547e741d38cd20ab20d0c7eb002d00ee3fc803a8313032c27f861e82fb1784488417b87aa3492089c62d031205ec299406382fa246a01dc7ef16bd005e01d8a5f002e27041188c77134e117c1798a030226159c1558a2500c629440cd81550422076a089c0dd046200ec52f860b002e270431681c3022628947c1817b1e4e062484e81a10a65044e06e803b14be005c4e081d31316044c20d81e900c6294400b89c1042208a46f641d3846216cc0e941e9802e270411883cd07ae076e50a84c31315018e03181d3846200ec52f860b002e2bcc4e040638462005c4e0862d0b7216ac4c580dd03a6018c09681331b6628520e9c231002e270401d8a5f0b560aac51285b91316084481089a680c708c42dc898b002e270401d8a5f0b560aac51283d701ba16243168063142a115c62b89a70fca0bcc3c78a0302430e442e4818a80c700ec52f80171382018c089cc77134d018e11885b91316005c4e0803b14be16ac1558a2507ae182c66f900b13b2074c501403b83fa347c50187710076262c00b89c10162269c07f84270c0a08c47c1873100c604b43e5862d0226285403e8885111a2224448880f124e3fdc7dc82fb03b61f3c357878f012e179c22389ef05ea0d344ec86d9054e1824326857b043a3f2c6dc41139a3e280c3b8803b1316005c4e080b1134e03fc22882311f063ee41d4847708e60bd421589d9125209ac51f41038436037201dc0171382114401d8f15140500ee11880171382130c50a855501ba02c44d38155093a294200bc231002e09bc081898b0462005c01d811314be07a43048607147e048452841138226005a0f4c1e901ba040c4c582310c5619342de8a33092229220f4c103131608c431485b30c9a00ec1188607002e040c4c5810b14be29443048a3f0243216c23789d8802f07a406e8a250206262c01d834b03d608c405589a7205a1fbc52f8f05002e04820f4c2310c562894081898b007607ac00c89a7205a1fbc0cd8a5f14a2182c24d41038206297c0fe81e901ba04c4312803b046208947dc89a70f1e08142cd827283d308c40f48a2503e609be11289a683e73c1450a812f089207a4512810314be00ec11882050c0a051c3c78fb883d3040c15a410d83de01ea081c16d00760d2c1188113144a082c1e881f304de07a41f785ab02060432137c1f3142a04bc01d83350526044c51283d10416111420b816d037a07ac06e81651e52186c15e8ca710a210e414d89d883e700ec1498113144a0f4410584451e0a349406e41e98462182c4594103887600ec0898a2507a2082c2228417046207a452881030b4606740a9829f13de28540f9807b066a174c0f741e988760af406e82310b56044c512820b007606740a9872704de22d44f78a150a1a01ec0f49124857b044c512803b04623ca442988951eee054c50a429381f603fc7ce89a6822742c4118410b8c5216cc84e403b940607ac11882bd0226042c01d8a251f72080c3b090c4807708c4230803a8227280c089898b1ee2289415a82311406044c4c58f71144a0af4315860b086a06743eb87810efe054c4f78a51142a31841e680dd0b66192428681e913b2064452441e9846218ac18a86f1147e03842808a4882270af450182310226269c3068225086628941eb829f0fde297c0ce8e670f021de40a989ef14a228542d18c61052603744298f6b108222ac0ca8197029203ec03589d903d20b041638381202a0c1214fc231025e28540a982b482270a7c089812f1e0a2852089c29f1406044c11882750436294214fc2bd1406037414f8a1518c2347c5288a250f020ad214fc29f14050af650181130462280c15782b58fde297a01dc03b205a3f244c542af8c16426214fc23108b20bcc52f8d1f03f9042e08581139a3e2892085c23108c200ec4c58fc91ba240b201dc2310422082c4d389c10866044c08585250076434a149c29f144a08c47e4898b0526016214fcf711316400c149c62714910a4674184ae83ff04040ff428d871a3fe213ac211083642920b9c60702e501ee097820b00f60b8c45585d31b9109a61918269012909ae486866104d509a61348323216227c2134c7eb04d109ae304862b03861cc463d825504b21932134c323065e27ba119c6d90d2e08bc10986dd046108ae02e820b0411034621680d103ef331404a40d181a2029411582130162085411d844904f60c2c19782310cfe08340fb80dc8457034441d80a481a30b0c02540b1845603440588233030f012c05240b181ba006405841838c26)) (q (ReplayFast.packedGroup 6 0x1d8c1ea80850b8603f405e8dbb0f5236d2042c0d5085e1a5c30586e9005601ec7be80070ade35442c4808481a3022c15880d0810b06540cc812d00d601ec7be800700e603f405e808481a3035430380731336211c42088431ed601ec56980ff07aa03443168f8318c61932068c0d516a63834068408b81b6282419a80731336107c1a588471112035403d83c906d203e404d808b183103e606d8a0901aa0d2c42388891082210c448807b00e6266c30380f9000e03fc03e89170eda011c60f86290b5615042b2858081f33df429782a520562d4c7bb8c1e81b7282406a88471112210c448807b00e6266c1b4877100fa001c565852f054a40ac53d8f7701b901ee7b8807b0aaa131c06a85b30216086c3c4863901b501ee06a80f90986131c1f184771e6a01ec1a58cfd122a3ee47fc87890c721e6475c87c11da21b0c1918b4481f301ec67e80d5141224548588073133603740aa8c170fd6306206dcecb0f860fb475c407b9ee227da039c01b1432089406a401b8ff228cc00d8ed701a9006e23080d500e6266c0d5800707ae03e400b89e3003626d408980db13ee105c03d861b1412046678280dc81b7118406a8073133606ac00b801b136a036c3f78a3506a606b40538a2d01ba3184504411381f2278c06a8017061a27342b788fe80e723fc07c89e30886035400b8a290392036c230860b0ade2734039830d067e1b541e987d7086a27da087c0fd004904261eb8138820b18ac21040f981aa383407840db898e035423080db1ef603c476b801a81e31fe400b40db81aa131c6e88461035603744cd88ff0986282422f82f3093a27dc0aa8a2c8113036c3da879f0111036e06d8f590f523d2a06dc7a70f7e3d4a068cbb11e12305205fc5750b850126024801a813703ec17e810e812b04cc1e5855681170d8402340878ba226da042cdb11a8605d46d74073933628644e68a2900a2278a030c0fd0a31015626682de80971144152862d038618245f1844c806718b40e1860b1f060aac74c8697017e193c14d84e5022500a61058211131d00760688015803a00cc02a87eb00c2012c0198029041e029407c862f002a08bc1378cbb00650076107801d005200cc02580611976084c11d808506d2085c19a8215089206ec03980a50f921fac00b84df041a025467c8f0880e7184408440619e0a012e01984530052007410a820f00960f0c0308085079208ec329821300e602941638471002e07bc134407387aa08241e4823b083e06ec3e487eb002e01cc10680951e12112c1448851104a21141a78c4c80c30f0c01984531e41012e01980dd00520074025808500c2402c10b82030115018601980a50fd60156132801680970374014801d042a083c02580a50c0a1fac00b805504be082202ac21501ba370411d805500e6025202ac20d014a1dc406e819b042e085411f809b045e11ec24880d4809700a4107801d042a00cc2178dc1047603ac0fb8921041100ce014820f00ba00cc06e87f90fde02cc00b80f905ee00b4042819b042d00ce02e8f0501661f2c3fc80f080530074030887f005202941f687a08053007443f806107da11dc197804a803b092c1538033003a01541ad401d810e084c01982a7005200740c34029812a092c02e80290622005c04382130a4a02cc08c83150eca419c08240298496017404a8443010e084c0198457041e106c057846d115622b446088450c66149405980db0186005c0eb821702ba0374106862306de08bc381802883af106c2ff8ae11962075c104808501f6140a06dc0b30eca00b40428cb1042d021e01982a7049602bc02e820f05320b24104835b20d603742cd8eb50b821714043809501b6110c19f847b045d021e019824b059241ac057835b054e082406e859b1d6a17142e090d30a4a120404342c996f600ca115c7ef014900ce125805d006602b4104822b016500ce125805d0ff200cc05942a78496167c02e87ef04f71fe407c424b841e0a9c13d90ed04960f9c042877121da1e3c3f5801712ce025411d8447065e33d4104807d110a434c44886e284f70a9c1f3827b01490b1e0168f05042e066c06e427b84f610bc1948090854f11441538cb901490a9e2288f21041e1fac00b8345042643b43c78967012a18cc3e481bb010a0a9c7ba90d3047604b417242a7810a1dc410787eb002e0d14109863312ce1f2c228820901fe0f544948293045e183c23b895b16fa17a46db890a805300a44ad426f841a109410941ef98da0832083c6270419041621c86fb0656148470085dd0c22172a07cc0a501e307bc00b80f119fa0822078c1ef041200ce13780170066148430882171c021db4107805d047603c403082c705fe0212078c43921da1d946e88300806702bc11d80170066085c8058085066a084c02e820f083606ec220835d01ba1e4412e821512ce03e420e809501b602f415386d50bd2319c0784033841e017411d8017020a1db4126810705fe02140198c45058d041e126820f00c2374431980dd05920554042410584260174107823b199202f41538105020e0212164c435046a33ec1284107815e0fac6f987b30f6a37c46f786c1020d07be00b81ef0592029410a822b80ba31dc107816d06b608ec1e5840d0a4a434c08c808507de08aa164c2c901490b2e66e807c8593005c0f7842f042a1144161c32f08e9) (q (ReplayFast.packedGroup 6 0x16ec5d78cc90df209342d7429b9eaa1f0479941ad853606b40df8d928537365c0dc8f4685173fc40684171837e35b20b7c171051606040b78d6885170a2c71d4217842e1f920efc7eb03be0cbc00b4163867a089c0b142198c1a00520dec1bd0929050630187ad0432050214bc007002a3b5c199801481b312b406c8a96852b0f3423642918a62005213dcedf037206fc718426980320372047c08f04d109be1c38719208503960df8e12806f04dc072803684d3139c26b425f821a26e212dc52f002909462de80148497144c00b424388c226740d58007041626da120c0150ff2005c2b78212847f0fd4547423b893a08b2119cd9903323d02042c205010908be31188a683e307c44f841ff843628e20f8c9e9132627940ff89c4839b26ec4e189b7131e07fc4d541a793d2264c4d6897713ce27c42fe81f0833b106430d416380e20a5a0a9c62b0029050605086e109c1048e3b085cc805f1abc01740d7802a058c06e80d714360c544e58123184a06740a98baf13662784503801706122872091c0150282152409140d782c6037406b843b086a10e44cc89f509ee272a06bc01502c6037406b819d02a6117c4f08a07136613bc2a24163802a3c1450381a71332020c0ae8c7702b625f400b89b308ba04bc4f081c51436058c50e41c5839a00520d3c0151e0a281c305862b034e0c544e584230c9a1d640f3897d02f626ca0d3c0150c1618ac32680150c1615242d881a682830054305862b0fa2050482087d513ea26641ff84390fca272c11780dd1e0a0d0c50381c5143508be00a860b0faa10e44e5862b07fe1f948208999028227d43e8852702aa0284503857f143503ae21580ea845b434c06090ed0a4a051c1b2422b8042005210bc7330fcd08563ac85df1a9d084e3f78a40821f043c4dd420f841e081c734420f821e1dbc4d4420d8ca20052104c0b3002d07f60d5801483ef1fbc4f8401b8b42006a0f7c5990035075e2c6801a837f12ac00d41b98952006a0d6c4a700350666252801a832b128c00d418b8942006a0c4c4b3003501ce10580728213084408441058656041204ac2110129061e36a823282ff189c0c4417b840a161a020c627008103f625d80fc80c3238c0304169819a0a420aec1ad01073f240414157865606e20a3c57d07090506157801482730bcc00a409184a2024208ec0930529045e343848a80d301a44e14113840a03fc224812f0226172414e411387aa0b2c0c587a3028d043e4d08207143d043650e8207133d041e295801481fb001c2dc8fe681f3072c4b840538c120b3402984fc81b70174295817e81b312b418940d587ae1d0a014c029136608144cc40d1836e05a400340b38d6e006a058c51b003502be5a68131181502b630580148157124400d40a58b36176a04dc3fb002902363168014811716c400a401d8e62007203dc3fd0815017626481fd0035005604d808b0156082400e80af00ba022c04d833d002a10cc0e088ef08b2023405680fb06e601ec10a8467088a34943f780dd014a18647d48c5904860aec05a82da80f7005463b807a815b007402e80ad0029023600e805d002a0234056cf9d0455023600a80ad014a31dc05680a5002a022c08e80fb013611640e0843311de082400e80af00ba085423384451a4a3ea406e808d0f36055a056c01d01b102ae08b8014813701ec00a86190476022c04d80b11efe402c33f82150412085c06e824118c1026e04580150c32026c7bf82088137005411d8619013631dc10a409b80ba1104045801504160d4c45c821701f6041c0a0408b803a017403d87cb04f6007402e80ad00f6007400a80ab014d01ee00e80b280e70cd422283d1082e043200ec01d04b60052030cfaf0155012e2d3801b8036286406a804b098e00cc030807b00e628d47fc80650fd6005c1529039021d018606a804b098e11443188fef00c2022c0df40618096131c22886311fde0184045c57b1f7101860258073098e114431880611fdd012e06a90b10095021607f817a8097021402580731336022c17d8a348117347c4fb406b9cea1ecc738404b81aa42c402589b5146a28ac06a806b1c1a0682035c08510863dac313900314123c2403582031715012e042806b108603547c180731f72012c045857b00c31944299903900c1022e7dc878f1ff201ec03287310a1a1c440618f83025a03742cd85d51455012e7fc87111f721e3c39880c31f0604b43168609037e09542c4857b0a1a03742ea8bcd0852080c025408580f625fa035c085108e210406a806b2162022a035c08500d6211c42080d500f601cc4cd86050fd62b4460e83d50b36176c246812d1f062d42045c0d500f601cc4cd8ad3183e166c2ed812d02623e0c5a9408581aa18a403580731336211c444807b1e0a28241b4808b010a01f45688acb0fd640ac2a085a915a5021606a807313360da4042408b941201ec039899b000e01f4042c76d0ee2011c10d8c1880d7035404d821b00f603744bf8073133603fc042808b083e211c4058889108203543b883d50b360d8c0cc8fb9045a01ac3c787c70d6a0cbc1f08286813703541a5807b00e6049404d80850f961e243b88e48810b03541a58847108201ec03980d10136049404287890c723922042c34b00f601cc09280d501361a5c023842f0ade3df430586f30dd241343c580070056) (ReplayFast.packedGroup 6 0x28e2010ca4100421fcc00b4021802a130c505844108c20a64869812d08be416c0618f5d01ba18b470690ed0042245435089e50f1e28dc3f38a390512188c38881d7013d046e305862d038608ea086c0990d0e11747d082b70fc103fe0658a1b0ee2054c00a80ff1332183402489b30036193a07fc6010f92054c00a81bb01fe2874266822f143e013c05540cb9dae0052023c047139605fc02389cb00320374065899100ea274c0818975042209d478289c9025e0da44d580a9138d040e08580148197011c4e58015003202de06e815d01e1011e00a8047003203742298015016e274c3b787eb002e0894782832f132227247518f690786271c19a853f111a22a41f6854f12e902de00a8019020501d610d8014803301d44e58019138e10a400a90b108a6276c3f582c3002d026634381ce80eb05fc03a8099138d02a622f8138813310d400a860b0ff2005c12688c91356006c7e1407588c200541e9807512ea06ac4c88099139205543c8833513a6097424e89aa80eb1fbc4ed801500ea02a416080b7139102a603a8015112e215c79489ab009203c203ac59b07a6264404c821113921e4409981208033005400c8047a162276a00cc04712ea00644c880150fd6005c48a8ea313a60f8c0aa89c8808f011c00a80a713b61fac00b82251f7238344c8878f138a01d44e4807d1ece09f2053d0b10029011e00a876d0ee2011c4ed407587aa166c00a90b11f72276c30282ad00ea26aa04cc991002a0f4c04c89750b3603fc1088c11135611943c782290241026600a84c31356081c3f7819b13b6274c01680f080eb3e0c1d480739d46068202cc5b30429015650680cb13bd014652089a90142276a00dc01b0097383400a401b85220054297862b00360144306822501ea001c0258df9143a279c02a80a70219015600381eb141a04bc02a8ca700e63aa44fd4055838205942bd85770fc21f9487590808097006c025844500aa0164784839700e901560258051002a0a4402a80ab01ba05740fb40558096014400a852f05220154107815d042501560658853112a012c0b6801500a2089400d862b0522143402a850101561c443c780dd2086057403d87ef142e04bc0d9821e8097189c00a8051044a183400d862b0a5e0a44286847f13c2286c428844b099a015445e871101561f9c82180dd07fe281c0ae8a2700961a7c30080fb048901d606e8f0513bd015e3f78a5280a3026400d80150c5614bc14880a90e221f9c3f0904307fe102421f805700a215bc03a847f1332289c4288603084e21140ec80971f9e395203ac075002a18ac05487110fc2410c3f383ff0a5e006c04c8409087e015c028856f05221fbc52589a91e122144422832b07f202ac04b80dd02ae0db408d4075802a18ac05487110fc2410c3f383ff0a5e006c04c8409087e015c028856f0379014604c801b002a14bc286807500a2264c4f3859d138a180c2668f11028221244f888bf0c16118a03ac47f21fe01d2028c01b00a2267c4c88997079a0642028c01b00a2069c4e882f11495069e12b817f8fde276a028c01b002a0a44305824d0fae00ac36a879700a2037405589d080af28dc50d89e5133a282c784841b10a23dac42288ab00ae375414a4057943615bc1958a410f920c5c04b8157059e3e3437689f901c2015c06e410d8fde292a054c50d002a14bc00d810d013202a40d380bd02fe00946e541a7802a15bc0d381bd83ee27820d3c0150ade1434297801b015201541a340a9946e286c4f28deb013b09044e7409999fa026400a8fb90f1e3fe438890b1003614bc0f5850d000e027406e81a708960b14054409d8a1a0054297801b1ff21c44003809908a60cbc8588f051ed20272054ca3900aa290a04ec10d013a123c02a89e913ba0da44ef409988a60cbc7b48c230131027651b89f913ca0af452040998a1a0054297801b1ff21c4408686070e321c6c1978fb9216218ac01286a3083e05fc51b89e5127e29044e782df08960a243e4860504fe026404e84cb099e06f400185a501520ce419b80dd0cea094a0bfc59d014201544e8410d933a264c02a899e80370054297829102fe006c7fc90b118461c44086821b122a037400382050156267a086c52f0a1a04341028cfd000d04364ce8993133e23cc4d48991134217ec31384cd0dc20baa00dc17f03d60054297824f122a043c0b680df0522043411a820100360b6c82387891c6603f482f8e35037e357216dc2910c161d64107424f8052001a11ac10d0196264c10389e0840305fc1008207049e08d40f2424f82fe0434148820e84030a440bf810d0402083e05580dc840305fc4cc820512fa0a4400a852f03d6043c06f85b3046a083c00d826d1c6505fe00a852f052203d4003820b1d520054112852f1436287426689e101ea001c148850d13ea0c64065862b043603741008131140e124c0bf40499dae0122022c045049e009a16cc5bd1dae001a15bc6a9056d0b4e2de85b91dfd04f621483e7181e08dc203813d05750b4611280148597138c02185611dd50b263549094858f1aa43a4909485770ca41c742b18346415c73f42af8c0e0052155c1a1014b029400b42a78fd6292a139c7ef180d02963fc8a2680b3189c02c4085840a04c4312859b010a03fc1ea80a504e60fdc41f879f19e506761eb819c854b06646c9429d992a)))) (q (q (ReplayFast.packedGroup 6 0x6fc0558dfd0396267a08bc1350326428c021855d09e6138c12c85ef0cc60b0c07981550a8d044e07e8135032600240b681810192428c2ae84f309c60b0c2f740fd837e3b3a068c25b002704d40c9815502fe121c24486630cc2004400984d7187103260df8e608147096c0aa817f01ce028a02dc97d03b22632005c1530016016c7f382af0281016e12d8053851a4252005c6870012064c09a800b02da05540bf80fd04b6138c84a81d30bdd002e3a881930d0e002412c8013001e002c07e8fe702de060c156819102ce09dc1339057074205dc08e8c7a8017064c12d810c800b016c06884e304b600140d68edf1aa6364c041827704e2002c6bf8053019235ea068c00500b606b476f8d531f9e35ec13b8d7f059a032615180468017002c100856b01b900166c3820900b606b4068825b022e044c00285250192356a002c0df011a117c002411780b606b400481b702a604fa068c11701a1082602d8f9f1b2504fe165811680b7016c6cb82bd00b608246cb405b80b604fc13b82c6827f35fc00b872f0592366a02dc05b04b603f202dc2c11b2e0b3c1628d9b04ee35fc3978d7308d6099c6be805b027d0b3e16282c11b2e064c6c382c71d46410c1fe42c79b0e020c3d5800a858b0b041638d96858305b409a819300120af429984f309c641e42f782c102de0b0e02180f3123a3c62160d04f028e0a6215ec25b07161ecc6ce42b7897a417a011c6a90d920a6401142ad855e064c83240a3890e122433186610026151c051429f83360abc7ea40a3832604d4008800f09ae028c2f742958bd60a5214cc21b026e208a14ac553107103fe51380ff13e9097e055825e80bb3f9c82f805c82f30f5c50f405f8336017a014c02902f10a3635486ab04350a260aa84c50419095e0aa8257041909f678b8f4905ce38c212ec19b02aa0972137c1c90f110976093814084af08a4093853284ab08f43438282838f049c0e38f9484a7008400b8513143903160628b4e82c31a2c447411b82c21ed42a1401582360052126c915002901260248014848b3ecc00a424391960052120c2d3002908ee16c8014806f00dc00a423584de0052117c805002907760ee801481b7036c00a40fd81fa00520a6c14d0029014e0298014820b041400a404d809a0052063c0c7002907560ea801482fb05f400a415b82b600520fac1f5002905ce0b9801484531d6400a4225851a00520fcc1f9002904de09b8014843f0c6400a421ba096005210acdbf002904ae095801482bb057400a415982b20052027c04f0029084e2af8014819f033c00a421195e60052103cfb90029080670a801483ff22d400a41fb9f0600520fbc465002907ae894801483bf3f0c00a41d98d2e00520ebc255002907462b78014839f074400a4031806200520e4c737002906f68028014837740ac00a41b3a11600520d5d08d0029069e7fc8014833718a400a41938c8a00520c8c5ab002905fe2dc801482af16dc00a41558b6600520a4c64f002905063268014826b191c00a41278c12005208cc01520861b241c34113802a18ac22e80988217354400a41099e160052050c0a1133103d6823837681a71e240b2904703f63a3a032c065002902160428020816f0df4069813481631aec181409f8f06048a04ece8b0e763a3201cc68d0071025629d859103250216058801680b3016400a40838d0e3e82039c0150b66054410a4055834200ce0e48021065e33f4019805508a240e47b48047092e411c494405599fa00cc00381c900aa081461181cc80ab005470680df00aa26c44dd836904ca26ba02ac0151c1a109c13281c9092e411c3c481251c0a01cc089805480e727cc0bd89fc806700543038021005b0054315864f004b072400a8ff9184600940508046804300540168a1b2162290401089f90fd6077c00b809f141500b601089f9005a116409c8212805b282c04f80f0804300844db80150066286c0168207048500b60198a1b004226dc00a802d133a020c505845902b6084a016c02d1472066c1b480dd1e0a282a016c03314361fbc5208073002e027c0168a0a80e700cc3fc8a1a806700cc00382d1133a00844db81131416107c0428118806700540198915147100ce0198a0b1e6a0f8c0398a40806700cc5208095034100ce00a810b01ea03740aa899c8043005404e8a1b0066290401081a0813b00840784083842600540ad808308ba001c4f280b707963ca47b588ab0292027204fc021136e006c00a809f1f86290204fc29f012b114c04a8ff5139d025600a8225133a0cbc85884531c1a279401089b70896006c31582891d460f0c5208605084e1f2400a864f0ca23da4303858913f228e4823850a8043005470689e508be43b4024878f133a06ec0938a0b0042286c019832f20723e0c52084771ed2273c09687c9078618dc4fc4021802a38344f281271416111c024899d0042001c04a80dd021207fa04ac0150092267420d812714160084003809f012a28e2093c01500922674010800721da38344f28f050236037450d809f088628e4084c1090482375208dc32f1e063e0a04fc0150c56013c0558a368043008450d80150236084a010c015023600844e7845f1eba09a44ce84c3141603742158f71163212744fc83c3024e28e2010c01508be3d74134899d0986282c06e802114363dc424e89f902aa) (ReplayFast.packedGroup 6 0x96c2a8808d01f1009e00d852501263e1a012c40f080a33341bf90468037012c012801b004e0b444d9402780360c844dc80250522057410740258036009c12d8021001e001c4d6898f004a26cc221802d03a2011c69e85c6805b00940b8802c804b096c0128020804f096c010800f004d00b612d8291001e3f3c0168035005200ba01ac09704b60cbc00d8087059a1d140d3402f81be003c12d829100e600bc6ab80e503723f9c0c88e10805f417c0c8805e805b037c007825b000e0a44016802f01ce0e247918661011e0ab414f827b01ba07bc6ac402f801e001c6d28d41049e05d40c0818f065e11dc6d18da11b520f9c70e402d84b60a4400780b920be3694157802d049d009e127801b004b00944c74019815a05b43eb40038522003c00c8015005e085401383ef006a1b540a990430e8e000c11a86f3020a07dc0258e2101e900d6007802f002a0a4401a8215004e0fbc360801902a608d402580df20861d1c0fb83a70d1e0a0403f86f5000e0ea434586f3020a03740279047008e03fc01c80891c5100e669e82a3026236f2013c019004e1d1c10d815320860cac1488c830081009e360802f0032054c027803d004e0a1437e8038807b012c0a98291007a022c0fa8570807b1b0414880b10eb600d401780150032054c027804b01ba01146378559007a07e414e80d2808b00d402586c1005e005400c8153001e08d40fb806f0f2a0114379868b000e035406f814b00d21fbc07f4035803201240178015006a1bcc37b8664806b054c87690d3001e030438c823501c20282017c01902a600bc3468234805f00d400c802f21da030438c813f01160a44020c95d008100d60a9802f027e022c22f81c30862085c1478f86805f032c09f808b01ba012c06f86c1002a054c0278291001e001c01781d1065608dc08280b102ca31bc1e18035043200a404d87871c0e02263f78068806b0a440eb402f801e04fc04580dd00961b042c480150032054c02782910112033477a88b1005e086c0fb80cf0e8e31bc21f8e7d078603ec0718007005234440e6402f8032022406688b102a6013c77a8ea7001e001c09f808b01ba012c00a878f0f3a0f7419e8379086600a401081cd006a00ba044c1d5027d010606581df0e1900be50f8021008e07c452982f1134100560a9804f0032081c053816105a2114c0d3832f0522003c106821501963fd47518f690476037483a812512ba0ea400a9047092e06140e640198d82032c02082910236006401082310f4e0a443ae8021001e001c017813f011603741978153009e012c04489b3143e035c01a408980820a443ae800f000e00bc09f808b01ba162418587570e22054c027804b012226ec4f480890c36082c11f4091812a0244098820b088a317a048c98f0fde399c4e14041805e0a443ae813f011603741978153009e012c007807b046a07dc23e878f000e008406a824502f200d41eb89b2806b14ec09886251236238442c8f29144e27840208a1c805f434c148875d065643b4025888305221d5c09f808b009200643ae832f0e32054c027800f0a4a33940ef80a3012210f411a802f0069034e007813b01a5052e71587b31c59006600c811b85221d7419580e3019602f207ac3dd073e038c21e401985220064071c21903ad006606680cb003103360a981b280330a443ae813f065e054c027800f003207dc1ee83a921a61e2412780f480330cac1e1808b065e0c2c00c40a3801e0ae200cc0dd02a6013c00782b9003102864a48f868033001c127809b003206741b34035847a00d412a409b940e26645138a1f084e3bda044ca4302a6013a007c22b001d00fe126905e801f00fc12d800f1f0e09341ab400f801e00fc039c0dd003602ac4dc4061804202844e5405d846606fc0ca8d8e807f028c106400f8336055404d822b001e070410c804d00c2007c10f803f1fd60a7a007c22b00ea09b40aa8fe720be3fc40a584890096038c08d800f00e602248368e83048605a40668fcf050201743ee875700d2006c4dd80870ede05ba0a5c155029505be6aa8dfb031237fa0b4ce83019a3f3c0b481f300bb34043a6805c81eb411c01080f51d86136c6e6413f85220832051c0cb02fe09440518cfd091200440aa80dd04d23e1c12f40f9838608b2016c01b004200b44c740d181f204fa051c16f04a205fc05180cb04da3f9c07c8d8304a203443a69106814709440bf80a30196078a0b8c0690fde26ca0b7c17f01960ada0b6c3ff019d002e00587c10f6e08ca0b3c1670a1a077a0b3c02104960684525404d809a09a207cc19901f104fe0b88ebe823b06fc0f4411785ea1b9201fc03f008606f2089c47704c20edc67740fd8b1e0684529400b801606fc0cc8f2481770abc0e09035077e17bc01f80ba81f306546b840c9a01e35d2009c1930aa2156c15785a904861f5461a8405002241142f7400b9b0206546c24005801600140098fe7024e3bac01f80c880270014009819903723cec0c880dd0156002c3a88e5b02fe3b040c089828027004c0028d8d03160a94005800901f200fc775855102a613e207cc013024e0014064cb1b0291004e002800b1fce0abc0eb400b800a002c6c681951b2d002e0cc81bf1e7d00160048005001606b408980c90026001a064c009022e032408980fd09e6369c08e81bf01f237f208ec15501ba)) (q (ReplayFast.packedGroup 6 0x2400581c90012003400982aa8013004c0028f050f561f040048017000e1fac0a68053003204ec0f080b5048a0c5406c834306623c7a00cc0a71319002600980051e0a1f0c3db87c1079e0f5400c8207014e069c00482d500462d144478029041900be093802a8053022c029902f00b9008e1038453034e029c782819b004600a2015c99700aa285a014c0530a662d14093888f1e9634bc226402381162d144478f4b098a36540c68eca801300243f58a03089e2e7a004c009178100660028f0500f5004e0028f05001e00bc03d4009889e2e82002c015000a00240068297014e0f3c1ea80130fd6347c5e040139a3e280a004c00500f600140a980150f861edc3d587c10786002c0048137203e00dc3578f4b00a605640b390971a3100260058153055600243f080191e9a1a0c0114009801602b41088c8312ba00247a5876102461e74359800b01be09f400b87f913c1002605686ab00561c8c0844005802a1f0c3e08039000a0024155800b03ee1e6401881ff0662448484b8f1a80130014004803f007211640fb80150f8200f4018815b039200a4198912103be3abc2608082800b002401f803902a6410c0fb879508b200543db87c1078601dc009803d0d0e02b40ad81c9000a1a1c01481ab1da21a4c33e401382a6410c0fb879500ee1f0c3db87c10d0e002c3488f4a801300e40a9904303ee1e5422c80150f861edc3e08139067a00240058013006a01dc3438e1f1e9500d601a83c31c3e1f6a01ac33122423c6c3428f1c80270934004c03f002a00e422c8139006a0cf40a9904303ee1e543e187b70f560f0c1ac83d70026010402387950f32010c22c81391826302c0578b1303b62eac3028009080a0112023c7950e3e01dc123809f047a02dc12a4045855e054c2258d2d0732214429c8845216a06a4038400988b204e460987950f32010c58986051816189438881630e3e1b243688bab180209e422580091f0209fc07d826b16e5010e19e81c10866047c37388ef044e09ac2088e02802700d451387eb04e6302c057853b0bfa18942b9801311b62c4c44e8433106e03ec5b0403f807200545bd803f01520d641eb801700831fac513403f96f600e401f83d507a625f201fc039002a280c3fc89f4807b00541ac83d707aa0afc3f58bca807300540068297014e0f541018a030fd62812017c3c31d45005600180148027018c16b40058016170c2ad80dd005e00f400980050052078401a813100d60ac401c40058016170c06e8193007a004c01481e1006a04c401f800509e21a3474e87050232320c10d403f85520ac4739403d832615742a881c120f202ea01dc1350016004481080290182149466f8cb6806b00ec062402f8016019200ac0dd01560052013c4610fd6016c4c686ff00d900963928de70e7a1cbc6fa82c91bed007e04e87410e7a3a42005c02f001602b40138251003e0524046803d01a1007e005803f04a205fc0aa801f032602b408885a909c60a54121401f801602b40bf81ec8017003c00582510a66010401f801f076a07da00fc00f02fe002c0218027007e069412880e9003e0a1c020806709c6064c09a819f02aa045c01a816b004a03dc2f7404182fe0944074801f007e06940138282803f002c0c98251001e0432005c01f04a2003c029803f034a009c128817f04821e24005403f807e00be128802e807f00fc020802704a205fc006800f022200140958043007300e43e680a480871a443c2888f05310106128802701a200fe12890d30079009e0d18026807b00340fe815504be037201ac00d03fa05fc087800f002e1fe43f580d7144d009e0408027007a016401f8041006a05fc0c9902f12ba01e40a18957038d00d601a803e808304dc01e4027804e083201ec059007a02040a98141055e049c82f403d801e05fc020803d043501060bf804112ba40ba020c027032605fc0079043007b2d14817402782fe0adc00fc12703ad003605383ed004e007c128817f001a003c0a981a7040e114c7b8809916321e248238405085600f409a804109a6089441185ef209e255c08980f3035d010638586d9053500f60a48127010a1c2c36c8f42804f0b5401340399da206fc064402787da087200fc01f001a03741f6800f034e081c053822f1ee22c64112895d055e049c21580371f4e009a00fcf35001a0374007822f1ee203ac15781270f12411c3858187003d00d6093822e805f003c0294027830e411c00fc0fd1e9d00360078257049a0fb40aa800d001e0a240da814502a2053c0db814d0206009c385801f027a3c1c19481290d5a1b6a013c155001a003c14481b5028a06dc0a68103004e007c215813d04720aea013c0270bbe08a2013c103001a0554085868502aa003c0a681031ee2061c8238f330f863d3a006c00d0102003c12b400d87da09740aa800d049a0a2c0db80db21e63e4a006c07502aa06d40db80ef0206066c3c48027039e013400f81151fd600340a380ec804f03bc0218128802b00d4017832f004e00440078015034e170c12485ec806b00bc13289fb005e081c3c78011055e07ac00781bb052e0b44159802701ba16241ea8cb5006a04845758dc1160900d615a8aa6805f0d1c016c01103bd009e008820c803714cc008c01b004e096c148802d091200447c3402d855e08ba013c027026a006c04681c30bde) (q (ReplayFast.packedGroup 5 0x3c16880a7001a005c82384970f12049472487eb002a26a2003c153055e05cc00d81d6800b054c007820705a2029c00681fb000e1e6c1d4820301ba00140b980aa800f002446288dd1186221c00782d1014e000400680071a3e004403a9047001600ac502807d135100460a981fb025a3fdc000801d02be081c3c780a708a6003406e83f30c460abc6cf800b14a500260018153001e3fdc000801d02be030c0fd81c30e220b4410380a7001a001c010801715aa188c06e80750af6083400d8d1f04de031c24b90471cbe39240c78d67098a1efc004400f80060aac00880d7143e00d400880d7143e084c001801101ae287c50e800104a6008400b89990026003c4e58061017a072421281570032006c01240138022266400089b3003e004c127401f8006004406b8a1f201627d40008021002e10946e089cb0062281a00cc03b03bd000600180f100023c140a980dd0002006400f8a1d02b202aa00fc00301ba000400c8a1d005e055c0554005800a0a4a00cc207024e08bc0eb810719de10140114009801a125c00690470f120494731400180120002005c003034100260a98127005a054c093814102a6000c02980170166002c103800d0012037400c822512ba05940148787090a0c8c6598259003d002600181530b12005c00582070f1e0b44053800d0f26064401387eb0012270c50b8a53135211240978205006d002e1038127038607740eb8107004500060018001133207141554001800600cc06e80391366281c224800b02ca25f409982050446214c42088dd00f6245c635859b0f2203ec50f8197000211ec041811c8073000c0a981c300660aac87680c101ae320c3578a1f0f3a098c3b38220806700cc0018191005d00ce00181c90555002e0a98127001500be50f80d7055500b60838148802b270c102898c8023000c078400f815a337a001c003002a003c00887ef140d00460a98003001e00b40088149043200ba00ac02d0006285c007cf050029000e0a9802d0022003c1c180391d460f9c1e1814902fa178c10c82af024e031c24f8007208e125c7248003040a00cc4e18a53140a40e419a80510541000e0a980391d4600b40088149055e127c00785e304320f9c0be80c7092e411c72e8127000606c201cc039005a003c2018015007200b400881bb03ae086410681e706ce0794097827500ad00e600880150376287c0168a27001e25f40eb8219041a26640f3842702f60d9a01bc1011a4d00d603a80dc8017002c0a040298016170a00fc00d02ca006400b80dd0f0e007a011c4e3026a064c0059079017e17ba00cc00d052d002600280750011004e00581c88013) (ReplayFast.packedGroup 0 0x1800f002e029c15380050002003c0038d1f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34075 : (runProg 6 (evenMask 217) (s34075,get4 s34075 0) p34075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h35 h60 h64 h72 h80 h84 h98 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),(R (R Z4833 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5728 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z7029,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3547,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1038 84),Z4930,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u98 Z1753 98),Z6114,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2531 49),Z7313,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z472,Z3767,Z472,Z472⟩,⟨Z1196,Z5117,Z1196,Z1196⟩,⟨(R u35 Z1983 35),Z6470,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2778,Z7539,Z2778,Z2778⟩⟩,⟨⟨Z576,(R (R Z4742 u8 8) u72 72),Z576,Z576⟩,⟨Z1359,(R Z5484 u103 103),Z1359,Z1359⟩,⟨(R Z2237 u99 99),Z6831,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3366,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4853 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),Z5779,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z7088,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z267,Z3591,Z267,Z267⟩,⟨Z1106,Z4979,Z1106,Z1106⟩,⟨(R u35 Z1823 35),Z6210,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u49 Z2588 49),(R Z7405 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z506,Z3873,Z506,Z506⟩,⟨Z1231,(R Z5168 u103 103),Z1231,Z1231⟩,⟨(R Z2052 u8 8),Z6622,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u127 Z2831 127),Z7680,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z599,(R (R Z4761 u8 8) u72 72),Z599,Z599⟩,⟨Z1392,Z5530,Z1392,Z1392⟩,⟨(R u60 Z2256 60),Z6884,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R (R Z4874 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1554 29),(R Z5970 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 Z2455 64),(R Z7191 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R Z299 u72 72),Z3680,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1137,Z5006,Z1137,Z1137⟩,⟨Z1861,(R Z6307 u80 80),Z1861,Z1861⟩,⟨(R u84 Z2673 84),(R Z7463 u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z539,(R (R Z4014 u8 8) u72 72),Z539,Z539⟩,⟨(R u93 Z1287 93),(R Z5250 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6713,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2860 64),Z7805,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4780 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1412,Z5596,Z1412,Z1412⟩,⟨(R Z2291 u124 124),(R Z6933 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1021 84),Z4904,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1606,Z6046,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z7278,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3724,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1158,Z5047,Z1158,Z1158⟩,⟨Z1948,Z6382,Z1948,Z1948⟩,⟨Z2754,Z7493,Z2754,Z2754⟩⟩,⟨⟨Z559,Z4534,Z559,Z559⟩,⟨Z1330,Z5418,Z1330,Z1330⟩,⟨(R u98 Z2180 98),Z6753,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z718 u80 80),(R (R Z4815 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u84 Z1444 84),(R Z5655 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2315 109),Z6965,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z781,(R (R Z4839 u8 8) u72 72),Z781,Z781⟩,⟨(R u93 Z1490 93),Z5736,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z7054,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z218,Z3566,Z218,Z218⟩,⟨(R u29 Z1044 29),Z4952,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6127,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2552 113),Z7325,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z483,Z3799,Z483,Z483⟩,⟨Z1200,Z5138,Z1200,Z1200⟩,⟨(R u35 Z1996 35),Z6486,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2783,Z7543,Z2783,Z2783⟩⟩,⟨⟨Z580,(R (R Z4746 u8 8) u72 72),Z580,Z580⟩,⟨Z1368,Z5510,Z1368,Z1368⟩,⟨Z2242,Z6856,Z2242,Z2242⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4859 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5803,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z7115,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3613,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1112,Z4984,Z1112,Z1112⟩,⟨(R u35 Z1827 35),Z6238,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u113 Z2602 113),(R Z7419 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z510,Z3878,Z510,Z510⟩,⟨(R u84 Z1238 84),Z5209,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2056 u8 8),Z6646,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 Z2845 64),Z7715,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z606,(R (R Z4766 u8 8) u72 72),Z606,Z606⟩,⟨Z1396,Z5536,Z1396,Z1396⟩,⟨Z2264,Z6894,Z2264,Z2264⟩,(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z968 84),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1565 29),Z5986,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u128 128),(R Z7199 u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z316,Z3688,Z316,Z316⟩,⟨Z1142,(R Z5013 u103 103),Z1142,Z1142⟩,⟨(R Z1869 u99 99),(R Z6334 u80 80),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2708 113),(R Z7470 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z544,(R (R Z4033 u8 8) u72 72),Z544,Z544⟩,⟨Z1304,(R Z5260 u103 103),Z1304,Z1304⟩,⟨Z2136,Z6718,Z2136,Z2136⟩,⟨Z2872,Z7819,Z2872,Z2872⟩⟩,⟨⟨Z671,(R (R Z4801 u8 8) u72 72),Z671,Z671⟩,⟨(R u60 Z1417 60),Z5604,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2297 45),(R Z6941 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3500,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z1025 84),Z4909,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u64 Z1625 64),Z6058,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2512 113),(R Z7293 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3735,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1169,Z5063,Z1169,Z1169⟩,⟨(R u98 Z1956 98),Z6402,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2762,Z7504,Z2762,Z2762⟩⟩,⟨⟨Z563,(R Z4590 u103 103),Z563,Z563⟩,⟨Z1337,Z5434,Z1337,Z1337⟩,⟨(R u35 Z2191 35),Z6774,(R u35 Z2191 35),(R u35 Z2191 35)⟩,(R u113 Z2934 113)⟩,⟨⟨Z722,(R (R Z4819 u8 8) u72 72),Z722,Z722⟩,⟨Z1451,(R Z5681 u103 103),Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z6975,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z789,(R (R Z4843 u8 8) u72 72),Z789,Z789⟩,⟨(R u93 Z1496 93),Z5745,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),(R Z7075 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z4959,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u35 Z1770 35),Z6150,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7371,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z491,Z3823,Z491,Z491⟩,⟨Z1210,Z5142,Z1210,Z1210⟩,⟨Z2032,Z6510,Z2032,Z2032⟩,⟨Z2787,Z7554,Z2787,Z2787⟩⟩,⟨⟨Z584,(R (R Z4753 u8 8) u72 72),Z584,Z584⟩,⟨Z1380,Z5517,Z1380,Z1380⟩,⟨Z2246,Z6863,Z2246,Z2246⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3405,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z905 u20 20),(R (R Z4863 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1531 93),Z5858,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z7152,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z290,Z3642,Z290,Z290⟩,⟨Z1120,(R Z4994 u103 103),Z1120,Z1120⟩,⟨Z1837,Z6266,Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z7430 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z519,(R (R Z3978 u8 8) u72 72),Z519,Z519⟩,⟨(R Z1251 u72 72),(R Z5227 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2073,Z6666,Z2073,Z2073⟩,⟨Z2850,Z7721,Z2850,Z2850⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4772 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1403,Z5549,Z1403,Z1403⟩,⟨Z2273,(R Z6902 u80 80),Z2273,Z2273⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z972 84),(R (R Z4885 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1582 93),Z6010,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2486 u80 80) u128 128),Z7212,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z323 u8 8),Z3708,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1146,Z5017,Z1146,Z1146⟩,⟨(R u45 Z1886 45),(R Z6342 u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2720 113),(R Z7476 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z548,Z4081,Z548,Z548⟩,⟨Z1315,Z5273,Z1315,Z1315⟩,⟨(R u98 Z2164 98),Z6725,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2879,Z7825,Z2879,Z2879⟩⟩,⟨⟨Z686,(R (R (R Z4805 u8 8) u72 72) u103 103),Z686,Z686⟩,⟨Z1425,Z5615,Z1425,Z1425⟩,⟨(R u45 Z2303 45),Z6947,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3506,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1030 84),Z4917,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1654 u128 128),Z6082,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2519 113),(R Z7301 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3741,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1180,Z5089,Z1180,Z1180⟩,⟨(R u98 Z1962 98),Z6426,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2769,Z7509,Z2769,Z2769⟩⟩,⟨⟨Z567,(R (R Z4733 u8 8) u72 72),Z567,Z567⟩,⟨Z1348,Z5455,Z1348,Z1348⟩,⟨(R u35 Z2209 35),(R Z6787 u80 80),(R u35 Z2209 35),(R u35 Z2209 35)⟩,(R u60 Z2959 60)⟩,⟨⟨Z746,(R (R Z4824 u8 8) u72 72),Z746,Z746⟩,⟨(R u29 Z1468 29),(R Z5709 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6986,Z2329,Z2329⟩,(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z798 u8 8),(R (R Z4849 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u29 Z1502 29),Z5772,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),Z7082,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z255,Z3581,Z255,Z255⟩,⟨Z1095,Z4969,Z1095,Z1095⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6178,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u49 Z2576 49),(R Z7399 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z498,Z3860,Z498,Z498⟩,⟨(R (R Z1226 u8 8) u20 20),Z5152,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2041,Z6606,Z2041,Z2041⟩,⟨(R u127 Z2815 127),Z7625,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z591,(R (R Z4757 u8 8) u72 72),Z591,Z591⟩,⟨Z1385,(R Z5524 u103 103),Z1385,Z1385⟩,⟨Z2251,Z6871,Z2251,Z2251⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3422,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z921 84),(R (R Z4869 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1535 93),Z5954,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2450,Z7174,Z2450,Z2450⟩⟩,⟨⟨(R Z295 u72 72),Z3651,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1128,Z5002,Z1128,Z1128⟩,⟨(R u98 Z1857 98),Z6286,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2651 u20 20),(R Z7441 u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z531,(R (R Z3998 u8 8) u72 72),Z531,Z531⟩,⟨(R u29 Z1261 29),Z5243,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2083,Z6682,Z2083,Z2083⟩,⟨Z2856,Z7797,Z2856,Z2856⟩⟩,⟨⟨Z618,(R (R (R Z4776 u8 8) u72 72) u103 103),Z618,Z618⟩,⟨Z1408,(R Z5560 u103 103),Z1408,Z1408⟩,⟨Z2281,Z6914,Z2281,Z2281⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3467,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u84 Z1017 84),(R (R Z4892 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6030,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2494 49),Z7245,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3716,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1151,(R Z5032 u103 103),Z1151,Z1151⟩,⟨Z1924,Z6358,Z1924,Z1924⟩,⟨Z2748,(R Z7484 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z555,(R Z4158 u103 103),Z555,Z555⟩,⟨Z1322,(R Z5288 u103 103),Z1322,Z1322⟩,⟨Z2175,Z6741,Z2175,Z2175⟩,⟨Z2889,Z7840,Z2889,Z2889⟩⟩,⟨⟨Z695,(R (R Z4809 u8 8) u72 72),Z695,Z695⟩,⟨(R Z1434 u20 20),(R Z5630 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2308 45),Z6953,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3540,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1034 84),Z4926,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6102,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2524 49),Z7307,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z3760,Z455,Z455⟩,⟨Z1190,Z5106,Z1190,Z1190⟩,⟨(R u98 Z1968 98),Z6450,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2774,Z7517,Z2774,Z2774⟩⟩,⟨⟨Z572,(R (R Z4738 u8 8) u72 72),Z572,Z572⟩,⟨Z1355,(R Z5465 u103 103),Z1355,Z1355⟩,⟨Z2222,Z6798,Z2222,Z2222⟩,Z2979⟩,⟨⟨Z767,(R (R Z4829 u8 8) u72 72),Z767,Z767⟩,⟨(R u29 Z1476 29),Z5721,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),Z7016,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 (R u60 Z3282 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z774 u80 80),(R (R Z4834 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5730 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z7039,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3550,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1039 84),Z4931,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u98 Z1754 98),Z6118,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2549 113),Z7314,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z475,Z3773,Z475,Z475⟩,⟨Z1197,Z5127,Z1197,Z1197⟩,⟨(R u35 Z1984 35),Z6474,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2780,Z7540,Z2780,Z2780⟩⟩,⟨⟨Z577,(R (R (R Z4743 u8 8) u72 72) u103 103),Z577,Z577⟩,⟨Z1360,Z5490,Z1360,Z1360⟩,⟨(R Z2239 u99 99),Z6832,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z2992⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3368,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4854 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z5781,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),Z7089,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3593,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1107,Z4980,Z1107,Z1107⟩,⟨(R u35 Z1824 35),Z6214,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R Z7408 u80 80),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z507,Z3874,Z507,Z507⟩,⟨(R u84 Z1232 84),(R Z5170 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2053 u8 8),Z6630,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2836 u103 103),Z7705,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z600,(R (R Z4762 u8 8) u72 72),Z600,Z600⟩,⟨Z1393,Z5533,Z1393,Z1393⟩,⟨(R u60 Z2258 60),Z6885,(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3451,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z959 u20 20),(R (R (R Z4876 u8 8) u72 72) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1555 29),Z5974,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2457,(R Z7195 u80 80),Z2457,Z2457⟩⟩,⟨⟨Z300,Z3682,Z300,Z300⟩,⟨Z1138,Z5007,Z1138,Z1138⟩,⟨Z1862,(R Z6322 u80 80),Z1862,Z1862⟩,⟨(R Z2675 u124 124),(R Z7465 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z541,(R (R (R Z4018 u8 8) u72 72) u103 103),Z541,Z541⟩,⟨(R u93 Z1292 93),Z5254,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z6714,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2867,Z7809,Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4782 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1413,Z5599,Z1413,Z1413⟩,⟨(R Z2292 u124 124),(R Z6934 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1022 84),Z4906,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1620,Z6050,Z1620,Z1620⟩,⟨(R u113 Z2508 113),Z7280,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3725,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1160,Z5052,Z1160,Z1160⟩,⟨(R u98 Z1951 98),Z6386,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2757,Z7494,Z2757,Z2757⟩⟩,⟨⟨Z560,Z4538,Z560,Z560⟩,⟨Z1333,Z5419,Z1333,Z1333⟩,⟨(R u98 Z2182 98),Z6757,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z719 u80 80),(R (R Z4816 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1445,Z5658,Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6966,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3333,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z783,(R (R Z4840 u8 8) u72 72),Z783,Z783⟩,⟨(R u93 Z1491 93),Z5739,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),Z7061,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3568,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1056 29),Z4953,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6138,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2553 113),Z7335,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z486,Z3800,Z486,Z486⟩,⟨Z1201,Z5139,Z1201,Z1201⟩,⟨Z2001,Z6501,Z2001,Z2001⟩,⟨Z2784,Z7544,Z2784,Z2784⟩⟩,⟨⟨Z581,(R (R Z4747 u8 8) u72 72),Z581,Z581⟩,⟨Z1369,Z5511,Z1369,Z1369⟩,⟨Z2243,Z6857,Z2243,Z2243⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),Z5812,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7122,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z281,Z3614,Z281,Z281⟩,⟨Z1113,Z4989,Z1113,Z1113⟩,⟨(R u35 Z1828 35),Z6242,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u113 Z2603 113),(R Z7421 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z511,Z3879,Z511,Z511⟩,⟨(R u84 Z1240 84),Z5211,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2067,Z6654,Z2067,Z2067⟩,⟨Z2846,Z7716,Z2846,Z2846⟩⟩,⟨⟨Z607,(R (R Z4769 u8 8) u72 72),Z607,Z607⟩,⟨Z1400,Z5538,Z1400,Z1400⟩,⟨Z2269,Z6895,Z2269,Z2269⟩,(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z969 84),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1567 29),Z5998,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2483 u80 80),(R Z7200 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z320,Z3689,Z320,Z320⟩,⟨Z1143,Z5014,Z1143,Z1143⟩,⟨Z1871,(R Z6337 u80 80),Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R Z7471 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z545,(R (R Z4034 u8 8) u72 72),Z545,Z545⟩,⟨Z1307,Z5262,Z1307,Z1307⟩,⟨(R Z2158 u34 34),Z6719,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2873,Z7820,Z2873,Z2873⟩⟩,⟨⟨Z682,(R (R Z4802 u8 8) u72 72),Z682,Z682⟩,⟨Z1419,Z5606,Z1419,Z1419⟩,⟨(R u45 Z2298 45),(R Z6942 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3158⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨(R u84 Z1026 84),Z4910,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u64 Z1626 64),Z6070,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2514 113),(R Z7296 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3737,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1172,(R Z5065 u103 103),Z1172,Z1172⟩,⟨(R u98 Z1957 98),Z6406,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2763,Z7505,Z2763,Z2763⟩⟩,⟨⟨Z564,Z4694,Z564,Z564⟩,⟨Z1343,Z5439,Z1343,Z1343⟩,⟨(R u35 Z2197 35),(R Z6782 u80 80),(R u35 Z2197 35),(R u35 Z2197 35)⟩,(R Z2942 u125 125)⟩,⟨⟨Z724,(R (R Z4820 u8 8) u72 72),Z724,Z724⟩,⟨(R u84 Z1453 84),(R Z5683 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2324 109),Z6976,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,(R (R Z4844 u8 8) u72 72),Z790,Z790⟩,⟨(R (R u93 Z1499 93) u125 125),Z5748,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2362 109),(R Z7076 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3574,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),Z4962,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u35 Z1782 35),Z6154,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u113 Z2557 113),Z7379,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z492,Z3825,Z492,Z492⟩,⟨Z1216,Z5144,Z1216,Z1216⟩,⟨Z2033,Z6514,Z2033,Z2033⟩,⟨Z2797,Z7555,Z2797,Z2797⟩⟩,⟨⟨Z585,(R (R Z4754 u8 8) u72 72),Z585,Z585⟩,⟨Z1381,Z5519,Z1381,Z1381⟩,⟨Z2247,Z6864,Z2247,Z2247⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3408,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z906 u20 20),(R (R Z4864 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1532 93),Z5864,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7155,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z291,Z3645,Z291,Z291⟩,⟨Z1122,Z4995,Z1122,Z1122⟩,⟨Z1838,Z6270,Z1838,Z1838⟩,⟨(R u113 Z2616 113),(R Z7432 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z522,(R (R Z3982 u8 8) u72 72),Z522,Z522⟩,⟨Z1254,Z5233,Z1254,Z1254⟩,⟨(R (R Z2079 u72 72) u103 103),Z6674,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2852,Z7724,Z2852,Z2852⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4773 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1404,Z5552,Z1404,Z1404⟩,⟨Z2275,Z6903,Z2275,Z2275⟩,(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z979,(R (R Z4887 u8 8) u72 72),Z979,Z979⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6014,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2487 u80 80) u128 128),Z7235,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z325 u8 8),Z3710,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1147,Z5019,Z1147,Z1147⟩,⟨(R u109 Z1905 109),(R Z6343 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2731 u125 125),(R Z7477 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z550,Z4082,Z550,Z550⟩,⟨Z1316,Z5275,Z1316,Z1316⟩,⟨Z2165,Z6726,Z2165,Z2165⟩,⟨Z2882,Z7830,Z2882,Z2882⟩⟩,⟨⟨Z692,(R (R Z4806 u8 8) u72 72),Z692,Z692⟩,⟨(R u60 Z1426 60),Z5618,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2304 45),Z6948,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3527,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1031 84),Z4919,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6086,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7302 u80 80),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1181,Z5092,Z1181,Z1181⟩,⟨(R u98 Z1963 98),Z6430,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2771,Z7514,Z2771,Z2771⟩⟩,⟨⟨Z568,(R (R Z4734 u8 8) u72 72),Z568,Z568⟩,⟨Z1349,Z5460,Z1349,Z1349⟩,⟨Z2212,(R Z6788 u80 80),Z2212,Z2212⟩,(R u60 Z2962 60)⟩,⟨⟨Z747,(R (R Z4826 u8 8) u72 72),Z747,Z747⟩,⟨(R u29 Z1469 29),(R Z5717 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z6989,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z799 u8 8),(R (R Z4850 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u29 Z1503 29),Z5774,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z7083,Z2382,Z2382⟩⟩,⟨⟨Z256,Z3585,Z256,Z256⟩,⟨Z1096,(R Z4971 u103 103),Z1096,Z1096⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6182,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z7400 u80 80),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z501,Z3861,Z501,Z501⟩,⟨(R (R Z1227 u8 8) u20 20),Z5155,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2042,Z6610,Z2042,Z2042⟩,⟨(R u127 Z2818 127),Z7667,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z593,(R (R Z4758 u8 8) u72 72),Z593,Z593⟩,⟨Z1386,Z5525,Z1386,Z1386⟩,⟨(R u60 Z2252 60),Z6874,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z922 84),(R (R Z4870 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1536 93),Z5958,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u64 Z2452 64),Z7183,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z296 u72 72),Z3671,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1131,Z5003,Z1131,Z1131⟩,⟨(R u98 Z1858 98),(R Z6294 u80 80),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u84 Z2661 84),(R Z7442 u80 80),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z533,(R (R Z4006 u8 8) u72 72),Z533,Z533⟩,⟨(R u29 Z1266 29),Z5245,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),Z6683,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2857 64),Z7798,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4777 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1409,Z5568,Z1409,Z1409⟩,⟨Z2283,Z6915,Z2283,Z2283⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3471,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u84 Z1018 84),(R (R Z4894 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1593 93),Z6034,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2495 49),Z7267,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3718,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1153,Z5036,Z1153,Z1153⟩,⟨Z1940,Z6370,Z1940,Z1940⟩,⟨Z2749,(R Z7486 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z556,Z4194,Z556,Z556⟩,⟨Z1323,Z5294,Z1323,Z1323⟩,⟨(R u98 Z2176 98),Z6743,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2891 u128 128),Z7844,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z696,(R (R Z4811 u8 8) u72 72),Z696,Z696⟩,⟨Z1440,Z5648,Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z6954,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3542,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1035 84),Z4927,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 Z1749 98),Z6106,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2526 49),Z7308,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,⟨Z1193,Z5111,Z1193,Z1193⟩,⟨(R u98 Z1969 98),Z6451,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2775,Z7518,Z2775,Z2775⟩⟩,⟨⟨Z573,(R (R Z4739 u8 8) u72 72),Z573,Z573⟩,⟨Z1356,Z5469,Z1356,Z1356⟩,⟨Z2225,Z6801,Z2225,Z2225⟩,Z2982⟩,⟨⟨Z768,(R (R (R Z4830 u8 8) u72 72) u103 103),Z768,Z768⟩,⟨(R u29 Z1477 29),Z5723,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z7019,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z778,(R (R Z4836 u8 8) u72 72),Z778,Z778⟩,⟨(R u93 Z1487 93),Z5732,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z7050,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z194,Z3563,Z194,Z194⟩,⟨(R u84 Z1040 84),Z4933,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u98 Z1756 98),Z6122,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2550 113),Z7317,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z478,Z3793,Z478,Z478⟩,⟨Z1198,(R Z5130 u103 103),Z1198,Z1198⟩,⟨(R u35 Z1990 35),Z6478,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2781,Z7541,Z2781,Z2781⟩⟩,⟨⟨Z578,(R (R Z4744 u8 8) u72 72),Z578,Z578⟩,⟨Z1362,Z5495,Z1362,Z1362⟩,⟨(R Z2240 u99 99),Z6833,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨Z35,Z3370,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4855 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5792 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z7092,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3594,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1108,Z4981,Z1108,Z1108⟩,⟨(R u35 Z1825 35),Z6218,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u49 Z2590 49),(R Z7409 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z508,Z3875,Z508,Z508⟩,⟨(R u84 Z1234 84),Z5179,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2054 u8 8),Z6634,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2840,Z7706,Z2840,Z2840⟩⟩,⟨⟨Z601,(R (R Z4763 u8 8) u72 72),Z601,Z601⟩,⟨Z1394,(R Z5534 u103 103),Z1394,Z1394⟩,⟨(R u60 Z2261 60),(R Z6886 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3452,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z960 u20 20),(R (R (R Z4877 u8 8) u72 72) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1556 29),Z5978,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2466,(R Z7196 u80 80),Z2466,Z2466⟩⟩,⟨⟨Z314,Z3683,Z314,Z314⟩,⟨Z1139,Z5008,Z1139,Z1139⟩,⟨Z1863,(R Z6326 u80 80),Z1863,Z1863⟩,⟨Z2681,(R Z7466 u80 80),Z2681,Z2681⟩⟩,⟨⟨Z542,(R (R Z4029 u8 8) u72 72),Z542,Z542⟩,⟨(R u93 Z1293 93),Z5258,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R Z6716 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2869,Z7810,Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4799 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,(R Z5600 u103 103),Z1414,Z1414⟩,⟨(R Z2293 u124 124),(R Z6938 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1023 84),Z4907,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1623,Z6054,Z1623,Z1623⟩,⟨(R u113 Z2510 113),Z7284,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z406,Z3729,Z406,Z406⟩,⟨Z1165,Z5059,Z1165,Z1165⟩,⟨Z1953,Z6390,Z1953,Z1953⟩,⟨Z2758,Z7495,Z2758,Z2758⟩⟩,⟨⟨Z561,Z4546,Z561,Z561⟩,⟨Z1335,Z5431,Z1335,Z1335⟩,⟨Z2185,Z6759,Z2185,Z2185⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z720 u80 80),(R (R Z4817 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u84 Z1447 84),Z5659,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2318 109),Z6971,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3335,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z784,(R (R (R Z4841 u8 8) u72 72) u103 103),Z784,Z784⟩,⟨(R u93 Z1493 93),Z5741,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z7068 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3569,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),Z4955,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6142,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7337,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z488,Z3811,Z488,Z488⟩,⟨Z1203,(R Z5140 u103 103),Z1203,Z1203⟩,⟨Z2030,Z6502,Z2030,Z2030⟩,⟨Z2785,Z7546,Z2785,Z2785⟩⟩,⟨⟨Z582,(R (R Z4749 u8 8) u72 72),Z582,Z582⟩,⟨Z1374,Z5512,Z1374,Z1374⟩,⟨Z2244,Z6858,Z2244,Z2244⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3382,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R (R Z4861 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1529 93),(R Z5824 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z7125,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z282,Z3615,Z282,Z282⟩,⟨Z1114,Z4991,Z1114,Z1114⟩,⟨Z1835,Z6246,Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R Z7427 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1242,Z5222,Z1242,Z1242⟩,⟨Z2068,Z6658,Z2068,Z2068⟩,⟨Z2847,Z7718,Z2847,Z2847⟩⟩,⟨⟨Z611,(R (R Z4770 u8 8) u72 72),Z611,Z611⟩,⟨Z1401,Z5540,Z1401,Z1401⟩,⟨Z2270,Z6896,Z2270,Z2270⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z970 84),(R (R Z4883 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1580 93),Z6002,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7207,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z321 u8 8),Z3691,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1144,Z5015,Z1144,Z1144⟩,⟨(R u45 Z1873 45),(R Z6338 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2714 113),(R Z7472 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z546,(R (R Z4042 u8 8) u72 72),Z546,Z546⟩,⟨Z1309,Z5264,Z1309,Z1309⟩,⟨Z2159,Z6720,Z2159,Z2159⟩,⟨Z2876,Z7821,Z2876,Z2876⟩⟩,⟨⟨Z684,(R (R Z4803 u8 8) u72 72),Z684,Z684⟩,⟨(R u60 Z1420 60),(R Z5609 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2300 45),(R Z6943 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3503,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1028 84),Z4911,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1627,Z6074,Z1627,Z1627⟩,⟨(R u113 Z2515 113),(R Z7299 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z429,Z3738,Z429,Z429⟩,⟨Z1177,Z5069,Z1177,Z1177⟩,⟨Z1960,Z6418,Z1960,Z1960⟩,⟨Z2764,Z7506,Z2764,Z2764⟩⟩,⟨⟨Z565,Z4702,Z565,Z565⟩,⟨Z1345,Z5441,Z1345,Z1345⟩,⟨(R u35 Z2198 35),(R Z6785 u80 80),(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z2946⟩,⟨⟨Z729,(R (R Z4821 u8 8) u72 72),Z729,Z729⟩,⟨(R u84 Z1456 84),Z5694,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2326 109),Z6979,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z793,(R (R Z4845 u8 8) u72 72),Z793,Z793⟩,⟨Z1500,(R Z5766 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R Z7077 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z244,Z3575,Z244,Z244⟩,⟨(R u93 Z1083 93),Z4966,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u35 Z1783 35),Z6158,(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7390,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z496,Z3830,Z496,Z496⟩,⟨(R (R Z1222 u8 8) u20 20),Z5146,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2035,Z6526,Z2035,Z2035⟩,⟨Z2803,Z7559,Z2803,Z2803⟩⟩,⟨⟨Z588,(R (R Z4755 u8 8) u72 72),Z588,Z588⟩,⟨Z1383,Z5521,Z1383,Z1383⟩,⟨(R u60 Z2248 60),Z6866,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z907 u20 20),(R (R Z4866 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1533 93),Z5907,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z7160,Z2435,Z2435⟩⟩,⟨⟨Z293,Z3647,Z293,Z293⟩,⟨Z1125,Z4997,Z1125,Z1125⟩,⟨(R u98 Z1855 98),Z6274,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2628,(R Z7437 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z525,(R (R Z3990 u8 8) u72 72),Z525,Z525⟩,⟨(R u29 Z1255 29),Z5236,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6678,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2853,Z7725,Z2853,Z2853⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4774 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1406,Z5555,Z1406,Z1406⟩,⟨Z2277,Z6910,Z2277,Z2277⟩,(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3464,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z988,(R (R Z4889 u8 8) u72 72),Z988,Z988⟩,⟨(R u93 Z1590 93),Z6018,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z7241,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z340,Z3713,Z340,Z340⟩,⟨Z1148,(R Z5021 u103 103),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z6350,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z7480 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z551,Z4138,Z551,Z551⟩,⟨Z1317,Z5281,Z1317,Z1317⟩,⟨Z2166,Z6728,Z2166,Z2166⟩,⟨Z2885,Z7834,Z2885,Z2885⟩⟩,⟨⟨Z693,(R (R Z4807 u8 8) u72 72),Z693,Z693⟩,⟨(R u60 Z1429 60),Z5621,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2306 45),Z6951,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3531,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1032 84),Z4922,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6090,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2522,(R Z7304 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1184,Z5103,Z1184,Z1184⟩,⟨Z1966,Z6434,Z1966,Z1966⟩,⟨Z2772,Z7515,Z2772,Z2772⟩⟩,⟨⟨Z570,(R (R Z4736 u8 8) u72 72),Z570,Z570⟩,⟨Z1353,Z5462,Z1353,Z1353⟩,⟨Z2218,(R Z6790 u80 80),Z2218,Z2218⟩,Z2965⟩,⟨⟨Z748,(R (R Z4827 u8 8) u72 72),Z748,Z748⟩,⟨(R u29 Z1470 29),Z5718,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z7010,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z802 u8 8),(R (R (R Z4851 u8 8) u72 72) u103 103),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u29 Z1505 29),Z5775,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z7084,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z264,Z3586,Z264,Z264⟩,⟨Z1101,Z4972,Z1101,Z1101⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6186,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u49 Z2579 49),(R Z7403 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,⟨(R u84 Z1228 84),Z5158,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2044,Z6614,Z2044,Z2044⟩,⟨(R u127 Z2822 127),Z7670,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z594,(R (R Z4759 u8 8) u72 72),Z594,Z594⟩,⟨Z1389,Z5526,Z1389,Z1389⟩,⟨(R u60 Z2254 60),Z6875,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z924 84),(R (R Z4871 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1552,Z5962,Z1552,Z1552⟩,⟨Z2453,Z7185,Z2453,Z2453⟩⟩,⟨⟨(R Z297 u72 72),Z3672,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1132,(R Z5004 u103 103),Z1132,Z1132⟩,⟨(R u98 Z1859 98),(R Z6298 u80 80),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2666,(R Z7461 u80 80),Z2666,Z2666⟩⟩,⟨⟨Z534,(R (R Z4010 u8 8) u72 72),Z534,Z534⟩,⟨(R u93 Z1281 93),Z5247,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2095 45),Z6694,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 Z2858 64),Z7800,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4778 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1410,Z5587,Z1410,Z1410⟩,⟨Z2286,Z6929,Z2286,Z2286⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1019 84),(R (R Z4896 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6038,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z7269,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3719,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1154,Z5040,Z1154,Z1154⟩,⟨(R Z1945 u34 34),Z6374,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2750,Z7489,Z2750,Z2750⟩⟩,⟨⟨Z557,(R Z4338 u103 103),Z557,Z557⟩,⟨Z1327,Z5299,Z1327,Z1327⟩,⟨(R u98 Z2177 98),Z6745,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z2892 u128 128),Z7846,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z714,(R (R Z4813 u8 8) u72 72),Z714,Z714⟩,⟨(R u84 Z1441 84),Z5653,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2313 109),Z6956,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3545,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1036 84),Z4928,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u98 Z1750 98),(R Z6110 u80 80),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2527 49),Z7309,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z460,Z3763,Z460,Z460⟩,⟨Z1194,Z5113,Z1194,Z1194⟩,⟨Z1974,Z6462,Z1974,Z1974⟩,⟨Z2776,Z7519,Z2776,Z2776⟩⟩,⟨⟨Z574,(R (R Z4740 u8 8) u72 72),Z574,Z574⟩,⟨Z1357,Z5477,Z1357,Z1357⟩,⟨Z2231,Z6813,Z2231,Z2231⟩,Z2989⟩,⟨⟨(R Z771 u80 80),(R (R Z4831 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5725 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z7022,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 Z3284 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,(R (R Z4838 u8 8) u72 72),Z780,Z780⟩,⟨(R u93 Z1489 93),Z5734,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R Z7053 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3564,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1041 84),Z4935,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6126,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7318,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z481,Z3794,Z481,Z481⟩,⟨Z1199,Z5136,Z1199,Z1199⟩,⟨(R u35 Z1995 35),Z6482,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2782,Z7542,Z2782,Z2782⟩⟩,⟨⟨Z579,(R (R Z4745 u8 8) u72 72),Z579,Z579⟩,⟨Z1365,Z5504,Z1365,Z1365⟩,⟨(R Z2241 u99 99),Z6834,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4857 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),Z5798,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),Z7107,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3595,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1111,(R Z4983 u103 103),Z1111,Z1111⟩,⟨(R u35 Z1826 35),(R Z6235 u80 80),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z7411 u80 80),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z509,Z3876,Z509,Z509⟩,⟨Z1236,Z5188,Z1236,Z1236⟩,⟨(R Z2055 u8 8),Z6638,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2844,Z7712,Z2844,Z2844⟩⟩,⟨⟨Z605,(R (R Z4764 u8 8) u72 72),Z605,Z605⟩,⟨Z1395,Z5535,Z1395,Z1395⟩,⟨(R u60 Z2262 60),Z6887,(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨⟨Z88,Z3454,Z88,Z88⟩,⟨(R u84 Z967 84),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1564 29),Z5982,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2472,(R Z7197 u80 80),Z2472,Z2472⟩⟩,⟨⟨Z315,Z3684,Z315,Z315⟩,⟨Z1140,Z5010,Z1140,Z1140⟩,⟨Z1864,(R Z6330 u80 80),Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R Z7468 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z543,(R (R Z4030 u8 8) u72 72),Z543,Z543⟩,⟨(R u93 Z1299 93),Z5259,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u97 97),Z6717,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2870,Z7818,Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4800 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1416,Z5602,Z1416,Z1416⟩,⟨(R Z2294 u124 124),(R Z6940 u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u60 Z3076 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1024 84),Z4908,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u64 Z1624 64),Z6055,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2511 113),Z7285,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3733,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1167,Z5062,Z1167,Z1167⟩,⟨Z1954,Z6394,Z1954,Z1954⟩,⟨Z2760,Z7501,Z2760,Z2760⟩⟩,⟨⟨Z562,(R Z4558 u103 103),Z562,Z562⟩,⟨Z1336,Z5432,Z1336,Z1336⟩,⟨Z2189,Z6761,Z2189,Z2189⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4818 u8 8) u72 72) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u84 Z1450 84),Z5676,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2319 109),Z6974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,(R (R Z4842 u8 8) u72 72),Z787,Z787⟩,⟨(R u93 Z1494 93),Z5743,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),(R Z7070 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3570,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z4956,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6146,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2555 113),Z7350,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z489,Z3813,Z489,Z489⟩,⟨Z1205,Z5141,Z1205,Z1205⟩,⟨Z2031,Z6503,Z2031,Z2031⟩,⟨Z2786,Z7547,Z2786,Z2786⟩⟩,⟨⟨Z583,(R (R Z4751 u8 8) u72 72),Z583,Z583⟩,⟨Z1377,(R Z5513 u103 103),Z1377,Z1377⟩,⟨(R u60 Z2245 60),Z6860,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z904 u20 20),(R (R Z4862 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1530 93),(R Z5833 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7147,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z283,Z3620,Z283,Z283⟩,⟨Z1119,Z4992,Z1119,Z1119⟩,⟨Z1836,Z6262,Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R Z7428 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z518,(R (R Z3974 u8 8) u72 72),Z518,Z518⟩,⟨(R u84 Z1245 84),Z5224,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2070,Z6662,Z2070,Z2070⟩,⟨(R u64 Z2849 64),Z7720,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4771 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1402,Z5547,Z1402,Z1402⟩,⟨Z2272,Z6901,Z2272,Z2272⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3460,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u84 Z971 84),(R (R Z4884 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1581 93),Z6006,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7209,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z322 u8 8),Z3707,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1145,Z5016,Z1145,Z1145⟩,⟨(R u45 Z1885 45),(R Z6341 u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2719 113),(R Z7474 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z547,Z4065,Z547,Z547⟩,⟨Z1310,Z5266,Z1310,Z1310⟩,⟨(R Z2162 u34 34),Z6724,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2878,Z7824,Z2878,Z2878⟩⟩,⟨⟨Z685,(R (R Z4804 u8 8) u72 72),Z685,Z685⟩,⟨(R u60 Z1423 60),Z5610,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2302 45),(R Z6944 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3183⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3505,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1029 84),Z4912,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1653 u80 80),Z6078,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2517 113),(R Z7300 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1178,Z5071,Z1178,Z1178⟩,⟨(R u98 Z1961 98),Z6422,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2768,Z7508,Z2768,Z2768⟩⟩,⟨⟨Z566,Z4714,Z566,Z566⟩,⟨Z1347,Z5443,Z1347,Z1347⟩,⟨(R u35 Z2204 35),(R Z6786 u80 80),(R u35 Z2204 35),(R u35 Z2204 35)⟩,(R u60 Z2958 60)⟩,⟨⟨Z745,(R (R Z4822 u8 8) u72 72),Z745,Z745⟩,⟨(R Z1462 u124 124),Z5708,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6985,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z796,(R (R Z4847 u8 8) u72 72),Z796,Z796⟩,⟨(R u29 Z1501 29),Z5770,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R Z7080 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z247,Z3578,Z247,Z247⟩,⟨Z1091,Z4968,Z1091,Z1091⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6162,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨Z2575,(R Z7398 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z497,Z3854,Z497,Z497⟩,⟨(R (R Z1224 u8 8) u20 20),Z5150,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2038,Z6602,Z2038,Z2038⟩,⟨Z2810,Z7612,Z2810,Z2810⟩⟩,⟨⟨Z590,(R (R Z4756 u8 8) u72 72),Z590,Z590⟩,⟨Z1384,Z5523,Z1384,Z1384⟩,⟨Z2249,Z6869,Z2249,Z2249⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z920 84),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1534 93),Z5935,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 Z2445 64),Z7165,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨(R Z294 u72 72),Z3649,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1127,Z5000,Z1127,Z1127⟩,⟨(R u98 Z1856 98),Z6278,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u60 Z2645 60),(R Z7439 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z528,(R (R Z3994 u8 8) u72 72),Z528,Z528⟩,⟨(R u29 Z1260 29),(R Z5239 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6681,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u64 Z2855 64),Z7730,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4775 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1407,Z5557,Z1407,Z1407⟩,⟨Z2279,Z6911,Z2279,Z2279⟩,(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1016 84),(R (R Z4890 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1591 93),Z6022,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),Z7243,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z343,Z3715,Z343,Z343⟩,⟨Z1149,Z5025,Z1149,Z1149⟩,⟨(R (R Z1920 u97 97) u103 103),Z6354,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2742,(R Z7481 u80 80),Z2742,Z2742⟩⟩,⟨⟨Z554,Z4150,Z554,Z554⟩,⟨Z1321,(R Z5286 u103 103),Z1321,Z1321⟩,⟨(R u98 Z2171 98),(R Z6733 u80 80),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z2887 u128 128),Z7835,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z694,(R (R Z4808 u8 8) u72 72),Z694,Z694⟩,⟨(R u60 Z1432 60),(R Z5628 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2307 45),Z6952,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3539,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1033 84),Z4923,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6094,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2523 49),(R Z7305 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1187,Z5104,Z1187,Z1187⟩,⟨(R u98 Z1967 98),Z6442,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2773,Z7516,Z2773,Z2773⟩⟩,⟨⟨Z571,(R (R Z4737 u8 8) u72 72),Z571,Z571⟩,⟨Z1354,Z5464,Z1354,Z1354⟩,⟨Z2219,(R Z6791 u80 80),Z2219,Z2219⟩,Z2978⟩,⟨⟨Z750,(R (R Z4828 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1473 29),Z5719,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z7012,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3359,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z803 u8 8),(R (R Z4852 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u29 Z1506 29),Z5777,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2384 45),Z7087,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z265,Z3589,Z265,Z265⟩,⟨Z1102,Z4975,Z1102,Z1102⟩,⟨Z1818,Z6202,Z1818,Z1818⟩,⟨(R u49 (R u35 Z2587 35) 49),(R Z7404 u80 80),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,⟨Z1229,Z5161,Z1229,Z1229⟩,⟨Z2047,Z6618,Z2047,Z2047⟩,⟨(R u127 Z2828 127),Z7676,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z595,(R (R (R Z4760 u8 8) u72 72) u103 103),Z595,Z595⟩,⟨Z1390,Z5528,Z1390,Z1390⟩,⟨Z2255,Z6876,Z2255,Z2255⟩,(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3433,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z934,(R (R Z4872 u8 8) u72 72),Z934,Z934⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨(R u64 Z2454 64),(R Z7188 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z298,Z3675,Z298,Z298⟩,⟨Z1133,Z5005,Z1133,Z1133⟩,⟨(R u98 Z1860 98),(R Z6302 u80 80),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u84 Z2667 84),(R Z7462 u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z536,(R (R Z4013 u8 8) u72 72),Z536,Z536⟩,⟨(R u93 Z1286 93),Z5249,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2096 45),Z6702,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2859,Z7803,Z2859,Z2859⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4779 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1411,Z5588,Z1411,Z1411⟩,⟨(R Z2289 u124 124),(R Z6932 u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1020 84),(R (R Z4899 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6042 u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2506 113),Z7275,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3722,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1155,Z5043,Z1155,Z1155⟩,⟨(R Z1946 u34 34),Z6378,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2751,Z7490,Z2751,Z2751⟩⟩,⟨⟨Z558,Z4354,Z558,Z558⟩,⟨Z1328,Z5308,Z1328,Z1328⟩,⟨Z2178,(R Z6749 u80 80),Z2178,Z2178⟩,Z2893⟩,⟨⟨Z715,(R (R Z4814 u8 8) u72 72),Z715,Z715⟩,⟨Z1442,Z5654,Z1442,Z1442⟩,⟨(R u109 Z2314 109),Z6959,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3546,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1037 84),(R Z4929 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 Z1751 98),(R Z6111 u80 80),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2529 49),Z7312,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z471,Z3765,Z471,Z471⟩,⟨Z1195,Z5116,Z1195,Z1195⟩,⟨(R u35 Z1978 35),Z6466,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2777,Z7520,Z2777,Z2777⟩⟩,⟨⟨Z575,(R (R Z4741 u8 8) u72 72),Z575,Z575⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨(R Z2236 u99 99),Z6824,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z2990⟩,⟨⟨(R Z772 u80 80),(R (R Z4832 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5726 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z7024,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34075 ok34075)
