import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s37001 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 882796796832153638) (lf 57349)) (node (lf 125906229502117) (lf 1008911880586788928) (lf 7674674287159932289060) (lf 125906229502117)) (node (lf 12953575609) (lf 9371954881531346681884) (lf 12953575609) (lf 12953575609)) (node (lf 7047274535) (lf 9371954894725486215220) (lf 7047274535) (lf 7047274535))) (node (node (lf 1188989884648439812) (lf 3244369) (lf 1044949473161969744) (lf 1188989884648439812)) (node (lf 846771849111306380) (lf 10470227996) (lf 9076861034940148318264) (lf 846771849111306380)) (node (lf 130305886822541) (lf 94569274867756) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 16107044936) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 107213927677996) (lf 9076680864566774104072) (lf 12013707411)) (node (lf 134702322573461) (lf 12080840756) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 1144046258022760560) (lf 1777753) (lf 1777753)) (node (lf 13724936101521842143284) (lf 1130494775062216712) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7969822186296669536392) (lf 139651064332414) (lf 9076473705580984451092) (lf 7969822186296669536392)) (node (lf 94905178124558540946620442) (lf 6715326497336932417564) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 8855256906177794457646) (lf 6376054815) (lf 6376054815)) (node (lf 139104664527069) (lf 1098963530759962638) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335435) (lf 3457325) (lf 138001057775664) (lf 1335435)) (node (lf 100617059360903) (lf 131954482479176) (lf 9002983975657512042532) (lf 100617059360903)) (node (lf 117111747289221) (lf 783713201413275678) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621357445551800420) (lf 138550679928886) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624270987) (lf 3539297) (lf 1130538760896692312) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 963857191877132318) (lf 8560262142076933308496) (lf 91277957943850287122169894)) (node (lf 132506252353741) (lf 1008901985317683246) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788374758) (lf 139651667968076) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516339626117) (lf 117658684162134) (lf 6125057699778824273932) (lf 99516339626117)) (node (lf 31339772796967) (lf 105563317403712) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272217) (lf 9371756731943835041836) (lf 15101272217) (lf 15101272217)) (node (lf 2023543) (lf 1130534357481406472) (lf 2023543) (lf 2023543))) (node (node (lf 14832345237) (lf 1135001675037114412) (lf 7674728321559367811092) (lf 14832345237)) (node (lf 1548349) (lf 8264916049926136627228) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764496) (lf 8265060175009817395246) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8523849825) (lf 972862741596012564) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 138005219033136) (lf 9463472261)) (node (lf 128104447385737) (lf 16912449571) (lf 882806686598234160) (lf 128104447385737)) (node (lf 7047094345) (lf 8855256897381701435422) (lf 7047094345) (lf 7047094345)) (node (lf 16040960235) (lf 1144019866924679232) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611119757) (lf 3285391) (lf 1130538762238869612) (lf 11611119757)) (node (lf 62126769446957) (lf 131952670867568) (lf 9076897092324469669996) (lf 62126769446957)) (node (lf 64327135043605) (lf 105564391145536) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194665) (lf 138552827412566) (lf 7584194665) (lf 7584194665))) (node (node (lf 118209782161559) (lf 13087506460) (lf 8707745985290935238668) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 139648178307144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 963864884029227052) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 1130511268005314572) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1581215) (lf 864790095440904244) (lf 6789149499130388987926) (lf 1581215)) (node (lf 12685058205) (lf 9297978754052024352796) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 9298239972726016966702) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 936833944711200790) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 936856485035114564) (lf 1543626759)) (node (lf 1417261) (lf 1144037463741677664) (lf 1044953867785797680) (lf 1417261)) (node (lf 15772262603) (lf 117658348077086) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 8855392024062220468288) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783713206178758790) (lf 3441021) (lf 882780298319101960) (lf 783713206178758790)) (node (lf 1482805) (lf 810743600639279150) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 1008918477992099916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507124957392) (lf 9298240000213807661152) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10268893321) (lf 107214062026798) (lf 7674593210272011567118) (lf 10268893321)) (node (lf 12416639157) (lf 1135023664531472468) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 9371900847131911159852) (lf 8389369885) (lf 8389369885)) (node (lf 135256306680024) (lf 747682759824424974) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 352291) (lf 13087719478) (lf 7231871364596804927524) (lf 352291)) (node (lf 8523341855) (lf 7822338307344378200092) (lf 8523341855) (lf 8523341855)) (node (lf 7852564517) (lf 12080185396) (lf 7852564517) (lf 7852564517)) (node (lf 3244303) (lf 882795697320525860) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 972868789379727398) (lf 155659)) (node (lf 8412526037914533249156) (lf 1135012670153392192) (lf 7969876235535350530084) (lf 8412526037914533249156)) (node (lf 1663171) (lf 783718704742776862) (lf 1663171) (lf 1663171)) (node (lf 974951) (lf 105565330604086) (lf 974951) (lf 974951))) (node (node (lf 10268778631) (lf 3539285) (lf 1130534362313244752) (lf 10268778631)) (node (lf 8707709974640019669132) (lf 1134992878205894684) (lf 8781587035567761784900) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 963864889532268588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007367613317292) (lf 1135023662652096584) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7748434236364146507923) (lf 107214464548916) (lf 8781587002582412951560) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 1080962876816883764) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 783720897994670124) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576213) (lf 1130504670667014152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286299) (lf 864785697394393132) (lf 7231862348601457147924) (lf 1286299)) (node (lf 1548443) (lf 8264852999531353325596) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 105564793733166) (lf 15101321375) (lf 15101321375)) (node (lf 1139548161054572732) (lf 1130485979774369812) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 138002668585008) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 13691805772) (lf 9076861023945032040484) (lf 8486322024707362447522)) (node (lf 1026937276495052932) (lf 8264925058224903012382) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621357445551784008) (lf 8855401025763917086774) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 42333143932939) (lf 3178857) (lf 1130534363923857512) (lf 42333143932939)) (node (lf 105015105872015) (lf 1144001176972279838) (lf 9076770976141740277840) (lf 105015105872015)) (node (lf 131956429430988) (lf 819754099502661684) (lf 131956429430988) (lf 131956429430988)) (node (lf 1144046262788341934) (lf 8265105227498765598796) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7822230218758660702340) (lf 131952335323248) (lf 7674584201973245181964) (lf 7822230218758660702340)) (node (lf 65424767508519) (lf 963875883574804544) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 8855256905078282829868) (lf 680011) (lf 680011)) (node (lf 13798732086116386390070) (lf 1130538755527983112) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 34636696838159) (lf 864786796906020910) (lf 8560226080294565445652) (lf 34636696838159)) (node (lf 8389140541) (lf 8264925057125391384604) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 117659421818926) (lf 827427) (lf 827427)) (node (lf 8523620417) (lf 1071941933398343700) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 1130517868027969592) (lf 10000375941)) (node (lf 1044928033423917192) (lf 1008922877850550356) (lf 1071957873766367280) (lf 1044928033423917192)) (node (lf 7047028745) (lf 105563719991326) (lf 7047028745) (lf 7047028745)) (node (lf 9224444023324234301610) (lf 8265060184905422045248) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 3309941) (lf 7231754255613330292744) (lf 112711552835717)) (node (lf 1369155863667154990) (lf 810742501127651372) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 134704470319301) (lf 1008911880922333248) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129722499121) (lf 139653010145376) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118209782210711) (lf 1080971123422527516) (lf 9076861010750892507148) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 1080976070956417100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 7822338316140471222316) (lf 1663131) (lf 1663131)) (node (lf 140204310192311) (lf 1130531059214909452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12953297049) (lf 963877534721294388) (lf 1107967979624464406) (lf 12953297049)) (node (lf 16980091037) (lf 105563585773596) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 7896026217641687826484) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 1062934734277804054) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3293509) (lf 1044942876092203076) (lf 188423)) (node (lf 59926403964965) (lf 1144046259834699888) (lf 1062977062656868400) (lf 59926403964965)) (node (lf 59928820162629) (lf 139648580960286) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 9298122889031309770816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171593) (lf 3383707) (lf 1062924286098276360) (lf 1171593)) (node (lf 64324987412517) (lf 918829991696367662) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401623) (lf 17047027838) (lf 5973401623) (lf 5973401623)) (node (lf 16577896691) (lf 85221278965768) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307280507017) (lf 107215269986368) (lf 972855590743572494) (lf 119307280507017)) (node (lf 12416639129) (lf 1135024764043100246) (lf 12416639129) (lf 12416639129)) (node (lf 15101304989) (lf 9371909854331165917228) (lf 15101304989) (lf 15101304989)) (node (lf 135255501242552) (lf 828747553117241358) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1400995) (lf 1008913531129298998) (lf 9002758795676143108132) (lf 1400995)) (node (lf 17114341567) (lf 117658213859356) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 112162266251316) (lf 15638241477) (lf 15638241477)) (node (lf 3211543) (lf 1044925283906158628) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1062940781927301158) (lf 1204357)) (node (lf 10847144907794593103878) (lf 112155286896675) (lf 7969930278730879074340) (lf 10847144907794593103878)) (node (lf 42336097181701) (lf 6641602572536254922782) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577798375) (lf 1008906378532159542) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342520453) (lf 3277145) (lf 1130538760359821392) (lf 11342520453)) (node (lf 26941189349391) (lf 783713206781984798) (lf 8707836088069808390212) (lf 26941189349391)) (node (lf 1712209) (lf 1144008874627416108) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995246) (lf 1144031961552699464) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46731190509573) (lf 107215269855296) (lf 8781623031379431981064) (lf 46731190509573)) (node (lf 134702322458773) (lf 100065759264822) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549291054346960968) (lf 8855220876281263800364) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16980549813) (lf 1130517864806744072) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 918828892922937388) (lf 9002758786880050085908) (lf 1286173)) (node (lf 1564827) (lf 819747501627588636) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 8855301942174068244526) (lf 1843297) (lf 1843297)) (node (lf 8523800687) (lf 85222083657748) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 138004279394352) (lf 2483101701)) (node (lf 101716168335525) (lf 1080976073842098252) (lf 1107976775717486630) (lf 101716168335525)) (node (lf 179227241021446) (lf 7084360459103108497438) (lf 179227241021446) (lf 179227241021446)) (node (lf 16175145189) (lf 9298239977124063477814) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887797112474035109892) (lf 3309929) (lf 1130538761970434152) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 100066833662006) (lf 9076843033735778336848) (lf 855780147877691534)) (node (lf 16309199059) (lf 1008905283852566580) (lf 16309199059) (lf 16309199059)) (node (lf 7584211053) (lf 9371954907919625748556) (lf 7584211053) (lf 7584211053))) (node (node (lf 30238650327059) (lf 139648916717694) (lf 828739301008605196) (lf 30238650327059)) (node (lf 93696104730989123407855654) (lf 1144019868669952064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 7896071249239915102252) (lf 1810643) (lf 1810643)) (node (lf 16577880279) (lf 738675560435449868) (lf 16577880279) (lf 16577880279))) (node (node (lf 10671546511) (lf 11678277678) (lf 6789140491931134230550) (lf 10671546511)) (node (lf 4094009373) (lf 7084360458003596869660) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 7896161322331974303790) (lf 1892581) (lf 1892581)) (node (lf 7584096321) (lf 738675561106538518) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 1062950677531951160) (lf 13221666949)) (node (lf 1400875) (lf 1008923977362178134) (lf 1044942872669356080) (lf 1400875)) (node (lf 57730333745221) (lf 9298023791147809767454) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 116561118134336) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603750407) (lf 3277175) (lf 6789077433839769534472) (lf 25840603750407)) (node (lf 3691405331) (lf 918828892184739884) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771093) (lf 112161460944968) (lf 134704738771093) (lf 134704738771093)) (node (lf 7583965233) (lf 9298122900026426048596) (lf 7583965233) (lf 7583965233))) (node (node (lf 7896026205551489900690) (lf 783713199668355102) (lf 738668407435853838) (lf 7896026205551489900690)) (node (lf 1405158271937331252) (lf 14362542166) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510321741) (lf 116559775957036) (lf 6510321741) (lf 6510321741)) (node (lf 16577896633) (lf 1130534357749841932) (lf 16577896633) (lf 16577896633))) (node (node (lf 1581209) (lf 1080971125033140276) (lf 7969876227838769135638) (lf 1581209)) (node (lf 4362592303) (lf 8855301932278463594524) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 105565196386356) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 1107970730551590934) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 1071964473856475204) (lf 11208302727)) (node (lf 59926403915789) (lf 92369446961180) (lf 7969876246530466807864) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 8855401012569777553438) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 9371954901322555981888) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14026907785) (lf 3539327) (lf 8560117987306438590472) (lf 14026907785)) (node (lf 64324987297813) (lf 1008901984243941422) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 1008923975550238806) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056519836713138) (lf 698136016694919176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563877013) (lf 1597608) (lf 7969930266636251168782) (lf 14563877013)) (node (lf 106115288604825) (lf 1144037460855996512) (lf 106115288604825) (lf 106115288604825)) (node (lf 16980353229) (lf 9372026947921477763116) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 936833944174329870) (lf 2072827) (lf 2072827))) (node (node (lf 10773348923200854310916) (lf 1135014320695902262) (lf 936838887815643172) (lf 10773348923200854310916)) (node (lf 12819226783) (lf 139648446742556) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 117659824472116) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 1098968479434702884) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1098969578946330662) (lf 1204359)) (node (lf 96218610196615) (lf 116561319460936) (lf 9002947946860493013028) (lf 96218610196615)) (node (lf 11953940561512800755716) (lf 7822194193255813709854) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16577781927) (lf 116560447045686) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3375457) (lf 1130533263338471512) (lf 1006739467)) (node (lf 25841409253391) (lf 86871619731486) (lf 9003056050843736145988) (lf 25841409253391)) (node (lf 62128917192777) (lf 95668786495534) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 117661435084876) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 1335448) (lf 9003074032256896827400) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 1008906382290452534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 7822230229749414133804) (lf 15101272279) (lf 15101272279)) (node (lf 139104664461525) (lf 1130531058946473992) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038606868) (lf 1008900885470511148) (lf 1071938082557001748) (lf 10478164998020038606868)) (node (lf 2056371) (lf 1144006674798854172) (lf 2056371) (lf 2056371)) (node (lf 15101321425) (lf 1008901980485648430) (lf 15101321425) (lf 15101321425)) (node (lf 1148555360443547838) (lf 882790749048438804) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 138004682096688) (lf 4630618117)) (node (lf 128105521160359) (lf 14362894422) (lf 8707800042780114944038) (lf 128105521160359)) (node (lf 5973286981) (lf 8855247890182446678046) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461608) (lf 963875879145504832) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13758472331) (lf 3309933) (lf 1130537662727225452) (lf 13758472331)) (node (lf 1071961176664227982) (lf 1376408) (lf 9076861052532334362712) (lf 1071961176664227982)) (node (lf 1744981) (lf 12215189558) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 138552693194836) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777044238822162438) (lf 878297595318222876) (lf 1098955282677366796) (lf 10256777044238822162438)) (node (lf 135802102669463) (lf 117657945423944) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 9371810775139363586092) (lf 1827027) (lf 1827027)) (node (lf 17114783927) (lf 85221546786828) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140077751713934) (lf 1080959579020197934) (lf 8560027923010472411158) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 7084369465202851627036) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 9371900848231422787630) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 137998776008726) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1098979474550980664) (lf 1006706695)) (node (lf 15772000427) (lf 1080987068958376032) (lf 972891874627551280) (lf 15772000427)) (node (lf 48933703852041) (lf 112160789856286) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016382146554406048989228) (lf 138551351017536) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1215997190170861574) (lf 3187075) (lf 7969732104954111623176) (lf 1215997190170861574)) (node (lf 12282388627) (lf 1008900884732313644) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 131952670539848) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 9371954913417183887446) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893333) (lf 1080971123556745246) (lf 7969732108252646506510) (lf 10268893333)) (node (lf 171528109367350) (lf 17046896766) (lf 171528109367350) (lf 171528109367350)) (node (lf 8389369941) (lf 138550008840236) (lf 8389369941) (lf 8389369941)) (node (lf 16443580633) (lf 698139315632504846) (lf 16443580633) (lf 16443580633))) (node (node (lf 1008911880251736216) (lf 1144021519816441908) (lf 9076734915458884042774) (lf 1008911880251736216)) (node (lf 4228309023) (lf 954848888547246108) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 8855301945472603127860) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 90170355744804) (lf 3178765) (lf 3178765)))) (node (node (node (lf 747680011046158471) (lf 3162443) (lf 1107993270875504708) (lf 747680011046158471)) (node (lf 90673421238059478307651596) (lf 819740904289386524) (lf 7969930289725995352120) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 9372026940224896368670) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 13690830920) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 107212988153886) (lf 8560172030501967134728) (lf 1204243)) (node (lf 101716973740197) (lf 819754098428919860) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 1080987067146436704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781798484) (lf 698140414741495816) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12416393353) (lf 131954482937968) (lf 6051207677487115059220) (lf 12416393353)) (node (lf 7084382990303170461848) (lf 756691609286066204) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510338135) (lf 7084369475098456277038) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 1130531059349127182) (lf 2072701) (lf 2072701))) (node (node (lf 99517145063557) (lf 918841539252813888) (lf 1071946878650023972) (lf 99517145063557)) (node (lf 1581121) (lf 9371900838335818137628) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 139650057355316) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 91269867372582) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 1130511269750145062) (lf 90117)) (node (lf 6641602578041397330052) (lf 1008913531800387648) (lf 7969822192339821985828) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 9298239962830412316700) (lf 12953559225) (lf 12953559225)) (node (lf 7986864231) (lf 9298239976024551850036) (lf 7986864231) (lf 7986864231))) (node (node (lf 1188989884648439812) (lf 3375445) (lf 1130531063778312272) (lf 1188989884648439812)) (node (lf 1062952877763674276) (lf 963856092365504540) (lf 7969930296323065118788) (lf 1062952877763674276)) (node (lf 130306960629901) (lf 918828893258481708) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855504637150434525356) (lf 16912449608) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 95668451606574) (lf 7969930263337716285448) (lf 14161191059)) (node (lf 103916265447589) (lf 954862087250280500) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 1144052855092527228) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549875) (lf 85221278351368) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269787) (lf 783720904101576748) (lf 6125057704176870785044) (lf 1269787)) (node (lf 1564861) (lf 7084261378811794538524) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9297978763947629002798) (lf 8523603999) (lf 8523603999)) (node (lf 139104664527037) (lf 1107970730014720014) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597579) (lf 3506477) (lf 107762541953072) (lf 1597579)) (node (lf 127005875364007) (lf 138551552344136) (lf 9076770951952484466724) (lf 127005875364007)) (node (lf 1026937276964839618) (lf 95668115193886) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13282160193960349040712) (lf 8265096208204882935862) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 1062977065811017832) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 1008893188150919198) (lf 8707836094666878156880) (lf 91277957943850287122169870)) (node (lf 15101206733) (lf 1080959579355742254) (lf 15101206733) (lf 15101206733)) (node (lf 9372026984762366017710) (lf 8265096220299510841420) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6641530511650192507012) (lf 117660831645782) (lf 738667307924226060) (lf 6641530511650192507012)) (node (lf 31339772796951) (lf 918839887301017664) (lf 31339772796951) (lf 31339772796951)) (node (lf 1008925627905638552) (lf 7084369473998944649260) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 65428660084791) (lf 1098963530357309448) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 103914386137229) (lf 1135014320024813612) (lf 7969876226739257507860) (lf 103914386137229)) (node (lf 4362575925) (lf 9297933718055750565916) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 8855355985369596788782) (lf 843877) (lf 843877)) (node (lf 8523849793) (lf 1044920335634071572) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 882806692436803640) (lf 10000343173)) (node (lf 128105521160329) (lf 16913031292) (lf 936849882931986480) (lf 128105521160329)) (node (lf 5436416009) (lf 9297978755151535980574) (lf 5436416009) (lf 5436416009)) (node (lf 15906726059) (lf 112163071557696) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758603405) (lf 3482023) (lf 1099009161364930670) (lf 13758603405)) (node (lf 1369129474381430828) (lf 138549740634236) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726248130400632900) (lf 12886278208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 139652339056726) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118208171532435) (lf 954870333855924252) (lf 7969930265536739541004) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 13691453516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 1008900880974020652) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 936833944040112140) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843359) (lf 878307492533633076) (lf 828744798566744086) (lf 1843359)) (node (lf 16980091061) (lf 9371765730346996776988) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 9372026949020989390894) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 1130517865746268182) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 1130517868833275972) (lf 2617368583)) (node (lf 26941055131685) (lf 1135039058432458864) (lf 1062968266563715120) (lf 26941055131685)) (node (lf 13758980235) (lf 123155906297886) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 9298113881832055013440) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722761) (lf 3473789) (lf 936823494652854280) (lf 9597722761)) (node (lf 31339638579237) (lf 819750799894036526) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1080976072030158924) (lf 1761367) (lf 1761367)) (node (lf 132506990739664) (lf 9372026976508780085344) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12416393367) (lf 98967322124340) (lf 7969741115451901263886) (lf 12416393367)) (node (lf 12953526455) (lf 1144030863786229844) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 8265105209906579554348) (lf 15101305045) (lf 15101305045)) (node (lf 135256306679992) (lf 1130494775464869902) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 417827) (lf 954870335600754742) (lf 7674593222366639472676) (lf 417827)) (node (lf 12953575607) (lf 8855355975473992138780) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 963869282075738164) (lf 6778560549) (lf 6778560549)) (node (lf 3424531) (lf 936838892849070116) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 9518673074317735018500) (lf 3260709) (lf 1130522264866586662) (lf 9518673074317735018500)) (node (lf 8412526040113556504708) (lf 1135014321366990912) (lf 8560172045895129923620) (lf 8412526040113556504708)) (node (lf 1728707) (lf 918826693564137502) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 8265006136212335362102) (lf 7986798631) (lf 7986798631))) (node (node (lf 11342520455) (lf 3359063) (lf 1098992668690514000) (lf 11342520455)) (node (lf 1062952877763625100) (lf 1144000077460652060) (lf 9002947964452679057476) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 1008900885806055468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1144030862041055304) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 100066498117686) (lf 9076734907762302648328) (lf 1220629)) (node (lf 103915996881045) (lf 1135006072345428020) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549291054346977364) (lf 7527055302971760164908) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 139104664576181) (lf 882790748243132424) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 94568939323436) (lf 7674584206371291693076) (lf 1302683)) (node (lf 2056381) (lf 8855148809891132719132) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 7822284274044454305838) (lf 17114587351) (lf 17114587351)) (node (lf 1139548160517701820) (lf 1130493676355878932) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1089541) (lf 3506479) (lf 118757658394672) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1008918477656555596) (lf 828753594659766310) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 8855220868584682405918) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145191) (lf 9298122883533751631926) (lf 16175145191) (lf 16175145191))) (node (node (lf 42334217674757) (lf 3211625) (lf 1099005862830047336) (lf 42334217674757)) (node (lf 131404458746023) (lf 94569275523116) (lf 8707908152260916215888) (lf 131404458746023)) (node (lf 5839167571) (lf 864790095776448564) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 8855401037858544992332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957683957892) (lf 131954482806896) (lf 7969732107153134878732) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 1008911879848591424) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007699) (lf 864785691287486508) (lf 1007699) (lf 1007699)) (node (lf 13798700558169410289718) (lf 698136016963354636) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551816850382935736334) (lf 878307492130979886) (lf 9076861015148939018260) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 8855220867485170778140) (lf 4094074925) (lf 4094074925)) (node (lf 843811) (lf 123156980039726) (lf 843811) (lf 843811)) (node (lf 8389533793) (lf 1098963531162615828) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 1130522266074546232) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 1080980471888609364) (lf 1107986671322202160) (lf 8560118005452542083208)) (node (lf 48933703852101) (lf 7822284265248361283614) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 8855355995265201438784) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 3342709) (lf 7969624018563054534664) (lf 7527046286980775231620)) (node (lf 1369155863667154988) (lf 819749700382408748) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 117112149942421) (lf 1080969474960392256) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161873) (lf 138554572243056) (lf 7584161873) (lf 7584161873))) (node (node (lf 118209782145159) (lf 1135014318951071772) (lf 6051198666989325418510) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 1135019266484961356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 8265060173910305767468) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372058511608756486326) (lf 1062934733606715404) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1581213) (lf 1008905283517022260) (lf 7231952421693516349462) (lf 1581213)) (node (lf 9298023808193998979228) (lf 7822284264148849655836) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990819) (lf 8855256909476329340980) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1071941933532561430) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3342661) (lf 1130531062973005892) (lf 319495)) (node (lf 26941055082509) (lf 1144052854756982908) (lf 1099008059235991600) (lf 26941055082509)) (node (lf 44535388872717) (lf 8265096195010743402526) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 9371909865326282195008) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14026924169) (lf 3408255) (lf 1098953083654111240) (lf 14026924169)) (node (lf 31339638464533) (lf 11678187566) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 1008922876038611028) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 129752774959212) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007063) (lf 11275624520) (lf 7674728318260832927758) (lf 119309428007063)) (node (lf 12953526453) (lf 1144031963297857622) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 8855446056262632734764) (lf 14832804045) (lf 14832804045)) (node (lf 134155989614776) (lf 1130504671069667342) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1466531) (lf 1080963977066709046) (lf 9076545771971115532324) (lf 1466531)) (node (lf 12819292335) (lf 123155772080156) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 8855355988668131672116) (lf 15638241445) (lf 15638241445)) (node (lf 3277079) (lf 1062939682415673380) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1130533259983028262) (lf 1335429)) (node (lf 10847144912192639614982) (lf 112163272884296) (lf 8560226089090658467876) (lf 10847144912192639614982)) (node (lf 46734143692805) (lf 7084324430306089467934) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257831) (lf 1135007169977581622) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325701) (lf 3342681) (lf 1044953871208480856) (lf 92919001325701)) (node (lf 26941189316623) (lf 810734804546256926) (lf 8781623064364780814404) (lf 26941189316623)) (node (lf 53331750395977) (lf 810743601713020974) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 1135030259721961544) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801187861) (lf 10939990088) (lf 9002983960264349253640) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 918834389742878774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 9371729710346070769708) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443547861) (lf 972862740790706184) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537050976269) (lf 918841537910636588) (lf 9076545763175022510100) (lf 33537050976269)) (node (lf 2056383) (lf 864783497901375516) (lf 2056383) (lf 2056383)) (node (lf 6510288977) (lf 9298023799943902789678) (lf 6510288977) (lf 6510288977)) (node (lf 115457101795695841518534718) (lf 137998641790996) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 129752774836272) (lf 4630585349)) (node (lf 92919941079177) (lf 1135019267223158860) (lf 7674728331454972461094) (lf 92919941079177)) (node (lf 1468229559387750406) (lf 7527082316872943042590) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 132506789388457) (lf 918839882200711232) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270128132100) (lf 3342697) (lf 1071986464089030764) (lf 9887797121270128132100)) (node (lf 1071961176664260774) (lf 105564391800896) (lf 8781713142954398154832) (lf 1071961176664260774)) (node (lf 14295916691) (lf 1080962877890625588) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 9372026965513663807564) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 47830836371475) (lf 139651064201342) (lf 882782497342357516) (lf 47830836371475)) (node (lf 93696104730989123407855638) (lf 112160387203144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 8265006130714777223212) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 1130493675819008012) (lf 16577880247) (lf 16577880247))) (node (node (lf 12819095703) (lf 13087653934) (lf 7231862349700968775702) (lf 12819095703)) (node (lf 8389107757) (lf 98966515908636) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 8265096203806836424750) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 1130494776001740822) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 1130533261190987832) (lf 13221798021)) (node (lf 3154485291) (lf 1080981571400237142) (lf 1062957271447273520) (lf 3154485291)) (node (lf 48933166948361) (lf 9371810767442782191646) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722466349) (lf 117660629778496) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961448981879698046982) (lf 3309943) (lf 7674521149379438624776) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 11543969836) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 1376328) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 9371909876321398472788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026202252887867526) (lf 878307491057238046) (lf 6789140487533087719438) (lf 7896026202252887867526)) (node (lf 1405158271937331252) (lf 15033630816) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8389402717) (lf 117659287601196) (lf 8389402717) (lf 8389402717)) (node (lf 16577798361) (lf 1098963530625744908) (lf 16577798361) (lf 16577798361))) (node (node (lf 1843353) (lf 1135006073083625524) (lf 8560172038198548529174) (lf 1843353)) (node (lf 4362592287) (lf 9298023790048298139676) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 7822284277342989189172) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 1130538756467507222) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 1130534361507938372) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 774704908015599644) (lf 8560172056890246201400) (lf 90671650296583557193433100)) (node (lf 100344827885064449117683724) (lf 9371909846634584522782) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091565) (lf 9298239982621621616704) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1712269) (lf 89620667891740) (lf 8707691939896383438856) (lf 1712269)) (node (lf 93089501971846011145191444) (lf 1080959578282000430) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653068439) (lf 1080981569588297814) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 1130481580922486792) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 116561320149076) (lf 8781587005880947834894) (lf 101715094446217)) (node (lf 12953526441) (lf 1135039057694261360) (lf 12953526441) (lf 12953526441)) (node (lf 14832738461) (lf 7084360467899201519662) (lf 14832738461) (lf 14832738461)) (node (lf 2089211) (lf 1130517865209397262) (lf 2089211) (lf 2089211))) (node (node (lf 10773348927598900822020) (lf 1144014371850010678) (lf 972867685371478052) (lf 10773348927598900822020)) (node (lf 17114325167) (lf 8265096193911231774748) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 123157382692916) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 1130537657895387172) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1130537658029604902) (lf 1335431)) (node (lf 127005338443943) (lf 117660831105096) (lf 9076734923155465437220) (lf 127005338443943)) (node (lf 11953940565910847266820) (lf 8264916051025648255006) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1108016365787996326) (lf 117659958689846) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9597722763) (lf 3408225) (lf 1071975468972752984) (lf 9597722763)) (node (lf 34637770711055) (lf 918821195603345438) (lf 9076843027138708570180) (lf 34637770711055)) (node (lf 1513271052884082760) (lf 11678318638) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203907735727) (lf 123158993305676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 1597592) (lf 9076861008551869251592) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 1080963976328511542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 8264952087519248678956) (lf 14564384921) (lf 14564384921)) (node (lf 139104664461493) (lf 1062934733338279944) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038606860) (lf 1008913530458210348) (lf 1098959680723877908) (lf 10478164998020038606860)) (node (lf 1400987) (lf 774704902646890524) (lf 1400987) (lf 1400987)) (node (lf 15101305049) (lf 1080959575597318190) (lf 15101305049) (lf 15101305049)) (node (lf 1148555359906676926) (lf 1130511268542185492) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 134150821412912) (lf 2483200005)) (node (lf 128104447402121) (lf 15033720928) (lf 8781587019075087368230) (lf 128104447402121)) (node (lf 7047028805) (lf 7084369466302363254814) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 1008911876090298432) (lf 1925227) (lf 1925227))) (node (node (lf 10537246853) (lf 3342701) (lf 1108015258624950299) (lf 10537246853)) (node (lf 35737416622125) (lf 116559508078676) (lf 8781713156148537688168) (lf 35737416622125)) (node (lf 64327403610181) (lf 1008906383364194358) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211025) (lf 139652204838996) (lf 7584211025) (lf 7584211025))) (node (node (lf 10256777044239291965446) (lf 878301993364799516) (lf 7674728317161321299980) (lf 10256777044239291965446)) (node (lf 135801968418967) (lf 123155503644744) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 918828887084433452) (lf 1827019) (lf 1827019)) (node (lf 16577781975) (lf 137998104920076) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302685) (lf 1135014320159031342) (lf 9002749780780306956310) (lf 1302685)) (node (lf 12953559197) (lf 100066027552796) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 8265105211006091182126) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 828747553654112278) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1130537659237564472) (lf 1543577607)) (node (lf 11745452171) (lf 1135030262339436640) (lf 1044949469739221040) (lf 11745452171)) (node (lf 57729796874249) (lf 7822338308443889827870) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824868412175078228012) (lf 139650862661696) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11745222795) (lf 3219847) (lf 8707601867903835865096) (lf 11745222795)) (node (lf 16308953267) (lf 1080958478770372652) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 138549740404808) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 9298239994716249522262) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84122774184073) (lf 94569275613228) (lf 8560027918612425900046) (lf 84122774184073)) (node (lf 171528109367348) (lf 963886878691082324) (lf 171528109367348) (lf 171528109367348)) (node (lf 6241820701) (lf 139649520484396) (lf 6241820701) (lf 6241820701)) (node (lf 16443580601) (lf 698140415144149006) (lf 16443580601) (lf 16443580601))) (node (node (lf 1335331) (lf 878307492667850806) (lf 9076861016248450646038) (lf 1335331)) (node (lf 8523341879) (lf 1008892084880998428) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 9298023803242437673012) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 137999715532836) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3457357) (lf 1130538759554515012) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 864776900563173404) (lf 8560226100085774745656) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 783720904437121068) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 1008918473160097864) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 11275624600) (lf 8707745983091911983112) (lf 1543675923)) (node (lf 101716973740181) (lf 864790094702706740) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068054) (lf 1135030262674980960) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13724936101522781798452) (lf 1130485978969063432) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14563877001) (lf 138549740724348) (lf 6124994653782087483412) (lf 14563877001)) (node (lf 499755) (lf 6346391615862070296604) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 100067235512366) (lf 8523620447) (lf 8523620447)) (node (lf 8389566573) (lf 1062934733740933134) (lf 8389566573) (lf 8389566573))) (node (node (lf 125906229469349) (lf 13087801408) (lf 1098968476816900132) (lf 125906229469349)) (node (lf 4362592313) (lf 8855401011470265925660) (lf 4362592313) (lf 4362592313)) (node (lf 7449944167) (lf 9371900851529957670964) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 137999849750566) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 936839992360697894) (lf 155653)) (node (lf 8412526040113757855906) (lf 1080969474624847936) (lf 8560118002699601379364) (lf 8412526040113757855906)) (node (lf 106115624304824) (lf 9372026939125384740892) (lf 106115624304824) (lf 106115624304824)) (node (lf 909415) (lf 9372026952319524274228) (lf 909415) (lf 909415))) (node (node (lf 145140366778374) (lf 3391829) (lf 1062963871671484496) (lf 145140366778374)) (node (lf 1062944631225090188) (lf 1008892088639291420) (lf 8560226106682844512324) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 11544100908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368015970476) (lf 17046683720) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013723795) (lf 98966247473187) (lf 8560226073697495678984) (lf 12013723795)) (node (lf 101716973625493) (lf 963869286505037876) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603593) (lf 6641611587432091074604) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662549) (lf 137997836484616) (lf 16443662549) (lf 16443662549))) (node (node (lf 237595) (lf 878297596391964716) (lf 738671705970737172) (lf 237595)) (node (lf 1548467) (lf 7822131141761518780444) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 864786790799114286) (lf 15101321431) (lf 15101321431)) (node (lf 1139548161054703836) (lf 1130538755930636302) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335443) (lf 3359023) (lf 138001863180336) (lf 1335443)) (node (lf 127005338427527) (lf 139651063988296) (lf 8707908128071660404772) (lf 127005338427527)) (node (lf 954875284410613892) (lf 7822203200455068467230) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1621353597059760200) (lf 8855392018564662329398) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1155085) (lf 3195235) (lf 1130533264412213352) (lf 1155085)) (node (lf 96218744414351) (lf 1080950782188978206) (lf 8781623070961850581072) (lf 96218744414351)) (node (lf 16174948557) (lf 1135002774884286510) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913796782) (lf 8855392030659290234956) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822122132367603810436) (lf 123156242301024) (lf 6789140486433576091660) (lf 7822122132367603810436)) (node (lf 34638441930775) (lf 12886147136) (lf 34638441930775) (lf 34638441930775)) (node (lf 761931) (lf 100067101294636) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 1130537656016338952) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8117414155484147122316) (lf 819750800632234030) (lf 8560172037099036901396) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 7084333436405832597532) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 9371864819434403758126) (lf 876645) (lf 876645)) (node (lf 8523751521) (lf 1130531059751780372) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 1130511270958104632) (lf 11074084997)) (node (lf 828755251310133384) (lf 17047249022) (lf 972878680487821360) (lf 828755251310133384)) (node (lf 7047159881) (lf 864777994706092062) (lf 7047159881) (lf 7047159881)) (node (lf 16040943819) (lf 7822338327135587500096) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758734477) (lf 3195253) (lf 1108016360619688046) (lf 13758734477)) (node (lf 11216124835161333678124) (lf 139649252262014) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762089264516544363790356) (lf 954868685393788992) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194641) (lf 131956428636256) (lf 7584194641) (lf 7584194641))) (node (node (lf 118209782145171) (lf 963877533110681628) (lf 8707800028486463782924) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 954875281389813836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 1080958476085690412) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 972862741059141644) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15101075615) (lf 107214463893556) (lf 972859988790083606) (lf 15101075615)) (node (lf 12684992669) (lf 864776895194464284) (lf 12684992669) (lf 12684992669)) (node (lf 1925315) (lf 9372080992216517935150) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 1044920335768289302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122887) (lf 3195205) (lf 972885282054144068) (lf 122887)) (node (lf 26941055131661) (lf 1135039060579942512) (lf 1071975465952673840) (lf 26941055131661)) (node (lf 1053954476615417994) (lf 131951999451166) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 8265105220901695832128) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171597) (lf 3539325) (lf 972852292208689160) (lf 1171597)) (node (lf 31339638579221) (lf 864786796167823406) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401683) (lf 15033761888) (lf 5973401683) (lf 5973401683)) (node (lf 1990771) (lf 9372081019704308629600) (lf 1990771) (lf 1990771))) (node (node (lf 14563877015) (lf 100066833752118) (lf 828740400520232974) (lf 14563877015)) (node (lf 101717107875993) (lf 1008923974476496982) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101305037) (lf 8855401020266358947884) (lf 15101305037) (lf 15101305037)) (node (lf 135256306548920) (lf 85221681004558) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1351843) (lf 963870386754863158) (lf 7969741127546529169444) (lf 1351843)) (node (lf 12953575599) (lf 9298077833243826683932) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 1135006070465953844) (lf 15906709733) (lf 15906709733)) (node (lf 3195157) (lf 1130517866685792292) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1044926383417786406) (lf 1106053)) (node (lf 1368103) (lf 1144019869408149568) (lf 8707745998485074772004) (lf 1368103)) (node (lf 1613893) (lf 1008898686111711262) (lf 1613893) (lf 1613893)) (node (lf 843815) (lf 8855301946572114755638) (lf 843815) (lf 843815))) (node (node (lf 92919001325703) (lf 3424599) (lf 1130537660848177232) (lf 92919001325703)) (node (lf 1433647) (lf 92369581178910) (lf 9076734940747651481668) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1080958479844114476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 1008923970718318664) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004465171) (lf 107214598766646) (lf 8560262102494514708488) (lf 29139004465171)) (node (lf 134702859460773) (lf 1144013271600185396) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549287205854937160) (lf 95669054717996) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16980549861) (lf 1130511267736879112) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269907) (lf 107213927022636) (lf 8560027921910960783380) (lf 1269907)) (node (lf 1564851) (lf 9371657643955939688476) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 7896071250339426730030) (lf 14967038111) (lf 14967038111)) (node (lf 9335178535360133824700) (lf 747682760227078164) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3178801) (lf 138003205521456) (lf 872488965)) (node (lf 8486322021408760414342) (lf 1008918479804039244) (lf 936839987327270950) (lf 8486322021408760414342)) (node (lf 179227241136200) (lf 9297942726354516951070) (lf 179227241136200) (lf 179227241136200)) (node (lf 132506789404841) (lf 9371909859828724056118) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 3228009) (lf 1130537662458789992) (lf 42334217805837)) (node (lf 131403384938639) (lf 95668787150894) (lf 8781695128555888640080) (lf 131403384938639)) (node (lf 5704933395) (lf 98967321378868) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 9298122895628379537484) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309060) (lf 138549405089916) (lf 8560027917512914272268) (lf 7822230220957885309060)) (node (lf 65424633159703) (lf 1080969473886650432) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 105564659515436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113039213249465437307715638) (lf 698139315498287116) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10551960982613777399830) (lf 107214061240366) (lf 6125057705276382412822) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 9297942725255005323292) (lf 4094074909) (lf 4094074909)) (node (lf 942187) (lf 131953073193006) (lf 942187) (lf 942187)) (node (lf 8389533761) (lf 1130537656821645332) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 1044936279022436408) (lf 13221601413)) (node (lf 1044936279962468488) (lf 1135023667417153620) (lf 936856480001851440) (lf 1044936279962468488)) (node (lf 57729796874309) (lf 8265006123018195828766) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478797) (lf 9298077853035035983936) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1171471) (lf 3211639) (lf 7969660047360073564168) (lf 1171471)) (node (lf 1466419) (lf 864785696656195628) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 1135012670488936512) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584161841) (lf 139654083887216) (lf 7584161841) (lf 7584161841))) (node (node (lf 6715326495144419672198) (lf 1144021518205829148) (lf 6789068429939049660430) (lf 6715326495144419672198)) (node (lf 1515577) (lf 1144026465739718732) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 8855355984270085161004) (lf 1810525) (lf 1810525)) (node (lf 16577896681) (lf 1130533258238197772) (lf 16577896681) (lf 16577896681))) (node (node (lf 1843357) (lf 1008913530995081268) (lf 7969822184643240591382) (lf 1843357)) (node (lf 1564735) (lf 7896071240443822080028) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 864790089333997620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 1130534358420930582) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 1062957274601717828) (lf 9597689991)) (node (lf 59926672416805) (lf 1144052856904466556) (lf 1108015258624950320) (lf 59926672416805)) (node (lf 59928820162573) (lf 8855392005370522796062) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 8855446067257749012544) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1712271) (lf 3441023) (lf 7231952413996934955016) (lf 1712271)) (node (lf 64325255864357) (lf 954858788715397166) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986667543) (lf 1080980470076670036) (lf 7986667543) (lf 7986667543)) (node (lf 16577880275) (lf 698134917183275016) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876937) (lf 13087604808) (lf 7969876223440722624526) (lf 10268876937)) (node (lf 12416622761) (lf 1080987066072694880) (lf 12416622761) (lf 12416622761)) (node (lf 16980353237) (lf 9371954890327439704108) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 882790748645785614) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 1080971125167358006) (lf 828752495148138532) (lf 1351717)) (node (lf 12819292319) (lf 131951865233436) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 9371864822732938641460) (lf 16443613413) (lf 16443613413)) (node (lf 3326231) (lf 1130533259848810532) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1071947981182058534) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1335368) (lf 8707800041680603316260) (lf 88859811120685952352403462)) (node (lf 11953940565911115726917) (lf 774706002158518302) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16577847527) (lf 112162400469046) (lf 16577847527) (lf 16577847527))) (node (node (lf 11342651529) (lf 3359067) (lf 1130531064315183192) (lf 11342651529)) (node (lf 61026184060967) (lf 819742003801014302) (lf 9002983993249698086980) (lf 61026184060967)) (node (lf 62127843418185) (lf 819750800967778350) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 1144037459110920264) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981059645083369476) (lf 13087473736) (lf 9003056017858387312648) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 12215058486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 7084360466799689891884) (lf 14564384981) (lf 14564384981)) (node (lf 16443547829) (lf 1130522262853320712) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237020685) (lf 11544059948) (lf 828743699055116308) (lf 51129237020685)) (node (lf 1466539) (lf 1008898685977493532) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 9371810776238875213870) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678942) (lf 828747553519894548) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 138004547862576) (lf 1409392645)) (node (lf 128104447402149) (lf 1135019269370642508) (lf 7969876236634862157862) (lf 128104447402149)) (node (lf 179227241136134) (lf 7822230222052832739358) (lf 179227241136134) (lf 179227241136134)) (node (lf 15638241449) (lf 12885491776) (lf 15638241449) (lf 15638241449))) (node (node (lf 10537246859) (lf 3195245) (lf 1130534364192292972) (lf 10537246859)) (node (lf 1071952929991475342) (lf 11275534408) (lf 9076861048134287851600) (lf 1071952929991475342)) (node (lf 16309215443) (lf 1144013272673927220) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 123159530176596) (lf 7584211049) (lf 7584211049))) (node (node (lf 47832446984211) (lf 92369916755996) (lf 936825693676109836) (lf 47832446984211)) (node (lf 101717107859607) (lf 1245256) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 8855301941074556616748) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 747682759690207244) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014031999119) (lf 1008901980485435427) (lf 7674584207470803320854) (lf 105014031999119)) (node (lf 8389107741) (lf 8264952078723155656732) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 8855392014166615818286) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 85222217875478) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 1071957876786708536) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 1135024766928781398) (lf 1071964470836232240) (lf 11745468587)) (node (lf 57729259970569) (lf 10603790366) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 123158187999296) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1215988393071165446) (lf 3342711) (lf 7231862342004387381256) (lf 1215988393071165446)) (node (lf 12148170899) (lf 954857689203769388) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 116559507521608) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 9371954912317672259668) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551489900678) (lf 13087522846) (lf 7231862345302922264590) (lf 7896026205551489900678)) (node (lf 1405158271937331252) (lf 16107372656) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510321693) (lf 123156845821996) (lf 6510321693) (lf 6510321693)) (node (lf 16577798329) (lf 1130537656284774412) (lf 16577798329) (lf 16577798329))) (node (node (lf 15101075609) (lf 1135014320561684532) (lf 7969930271034297679894) (lf 15101075609)) (node (lf 8523358271) (lf 9371810766343270563868) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 7896071253637961613364) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 747687708499165220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 1098986071620747332) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 783712107270357020) (lf 8707746009480191049784) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 9371954882630858309662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 9372026958916594040896) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1712265) (lf 107212853936156) (lf 7674728314962298044424) (lf 1712265)) (node (lf 93091568025198314593337364) (lf 1135002773810544686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568621101266) (lf 1135024765116842070) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727329415221) (lf 698139315229851656) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 119307280490633) (lf 123156577935456) (lf 8781623034677966864398) (lf 119307280490633)) (node (lf 12953526425) (lf 1144046256949018736) (lf 12953526425) (lf 12953526425)) (node (lf 16980353181) (lf 98967723868206) (lf 16980353181) (lf 16980353181)) (node (lf 2056435) (lf 972862741193359374) (lf 2056435) (lf 2056435))) (node (node (lf 99517413531813) (lf 1144021519950659638) (lf 1044925280483147812) (lf 99517413531813)) (node (lf 17114325151) (lf 8855392004271011168284) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 131953475846196) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 1107975678689460260) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 1130538757541249062) (lf 1597575)) (node (lf 127005875314855) (lf 123151745351715) (lf 8560262117887677497380) (lf 127005875314855)) (node (lf 11953940565911115702276) (lf 8855211861385427648542) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1908841) (lf 123157516910646) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3473761) (lf 1130534362850115672) (lf 11476770955)) (node (lf 61026049777679) (lf 10604445726) (lf 9003074065242245660740) (lf 61026049777679)) (node (lf 1513271053890756684) (lf 954858789789138990) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 140203773485231) (lf 131955086458956) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525703317) (lf 116559172534356) (lf 6051171644292049518604) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 1135007171857055798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272277) (lf 8855247897879028072492) (lf 15101272277) (lf 15101272277)) (node (lf 139104664330421) (lf 1130533257969762312) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663780156267462668) (lf 1080958479508570156) (lf 8560117993903508357140) (lf 85837127663780156267462668)) (node (lf 2056363) (lf 7527046286976412385308) (lf 2056363) (lf 2056363)) (node (lf 15101305041) (lf 1144009971320029230) (lf 15101305041) (lf 15101305041)) (node (lf 9408965512754617893054) (lf 936833944576983060) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 138005084799024) (lf 4630683653)) (node (lf 101716168319113) (lf 15033983072) (lf 8781623047872106397734) (lf 101716168319113)) (node (lf 4899512329) (lf 7822239229252087496734) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 1080969471201968192) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 3162479) (lf 1108015261108060268) (lf 11610988677)) (node (lf 62125695688749) (lf 117659019706454) (lf 9076861061328427384936) (lf 62125695688749)) (node (lf 48933972254741) (lf 1080963977402253366) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584210993) (lf 123159664394326) (lf 7584210993) (lf 7584210993))) (node (node (lf 100615582834835) (lf 107212853280796) (lf 7969876222341210996748) (lf 100615582834835)) (node (lf 135802505322647) (lf 131951596798024) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056415) (lf 11543314476) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 828747552983023628) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100797085) (lf 819754099167117364) (lf 9076536757075279380502) (lf 15100797085)) (node (lf 16980123837) (lf 8264961085922410414108) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 8855401021365870575662) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 1130504671606538262) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 1107986673805738040) (lf 2617319431)) (node (lf 15772016811) (lf 1135030264486920288) (lf 1062963868517138480) (lf 15772016811)) (node (lf 57730333745161) (lf 8265060166213724373022) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623227781164) (lf 7896161332227578953792) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11745222791) (lf 3391869) (lf 7674593206973476683784) (lf 11745222791)) (node (lf 16308920467) (lf 1135001674298916908) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 139649252048968) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124990184) (lf 9372026971011221946454) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 101715094462613) (lf 107213927809068) (lf 8707601871202370748430) (lf 101715094462613)) (node (lf 106115288719541) (lf 1008922874964869204) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 8265096202707324796972) (lf 8389369933) (lf 8389369933)) (node (lf 16443449529) (lf 1130485979371716622) (lf 16443449529) (lf 16443449529))) (node (node (lf 303139) (lf 107214598111286) (lf 747687701318516772) (lf 303139)) (node (lf 4228243487) (lf 1144000075715379228) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 9371810779537410097204) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 828752501791981604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 145136138895364) (lf 3178833) (lf 972891879123910736) (lf 145136138895364)) (node (lf 90673421238059478307602444) (lf 85772108103708) (lf 8707836081472738623544) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 810742502201393196) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 14362001480) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82814444134824463330082835) (lf 13087604888) (lf 8781532959386884407304) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 98966247637044) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568621101206) (lf 1144037461929738336) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 13724936101522781667380) (lf 738675560167014408) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14564139161) (lf 138551552704636) (lf 6789077440436839301140) (lf 14564139161)) (node (lf 516139) (lf 6420178592157042720796) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 7896026214343152943150) (lf 6510338079) (lf 6510338079)) (node (lf 8389500989) (lf 1071941932995690510) (lf 8389500989) (lf 8389500989))) (node (node (lf 125905424130181) (lf 954870336271843392) (lf 1107975676205858852) (lf 125905424130181)) (node (lf 4362543153) (lf 9298122869240100470812) (lf 4362543153) (lf 4362543153)) (node (lf 7986815079) (lf 8265105214304626065460) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 828753601303609382) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 1130517866820010022) (lf 286725)) (node (lf 8412490009117514285188) (lf 1080971125838446656) (lf 7674728330355460833316) (lf 8412490009117514285188)) (node (lf 1614019) (lf 774711505488019486) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 7527136373262611120182) (lf 7449927719) (lf 7449927719))) (node (node (lf 145140366778372) (lf 3424597) (lf 1071971070926241872) (lf 145140366778372)) (node (lf 1062952877763674252) (lf 1080949682677350428) (lf 8707800059272789360708) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 954857690277511212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 1080980466318344264) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 98966986489908) (lf 8707800026287440527368) (lf 14161207443)) (node (lf 134702591025317) (lf 1008905282778824756) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 7084333445201925619756) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662517) (lf 828747552714588168) (lf 16443662517) (lf 16443662517))) (node (node (lf 253979) (lf 810742501865848876) (lf 6789140490831622602772) (lf 253979)) (node (lf 1548459) (lf 7895918118056491204636) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 7527136368864564609070) (lf 17114603743) (lf 17114603743)) (node (lf 1139548161054703804) (lf 698140415546802196) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597587) (lf 3408175) (lf 114359611818032) (lf 1597587)) (node (lf 6715398561535624495238) (lf 13691543628) (lf 9003056033251550101540) (lf 6715398561535624495238)) (node (lf 1026932878448541828) (lf 7895990176750040891422) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1621357445551800392) (lf 8265105215404137693238) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 24740957888523) (lf 3342691) (lf 1071984265065775208) (lf 24740957888523)) (node (lf 131403384971431) (lf 1134993977717522462) (lf 9002983999846767853648) (lf 131403384971431)) (node (lf 16175079633) (lf 1144009974139043886) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262788374702) (lf 9371900864724097204300) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230220957885309074) (lf 123158389784672) (lf 7231862344203410636812) (lf 7822230220957885309074)) (node (lf 31339772698647) (lf 954868684320047168) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007709) (lf 8264961094718503436332) (lf 1007709) (lf 1007709)) (node (lf 13798732086116386390102) (lf 1107970729612066824) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1302559) (lf 864786790262095907) (lf 7969930269934786052116) (lf 1302559)) (node (lf 4362575901) (lf 95667980976156) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 116559910174766) (lf 942181) (lf 942181)) (node (lf 8523751489) (lf 1062934734143586324) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 13221568645) (lf 3309881) (lf 936849887965347896) (lf 13221568645)) (node (lf 1044936279962468516) (lf 963886881576763476) (lf 1062950674377408560) (lf 1044936279962468516)) (node (lf 5973286921) (lf 7527136360068471586846) (lf 5973286921) (lf 5973286921)) (node (lf 16040943787) (lf 7896125303430559924288) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093893) (lf 3277173) (lf 1130538762775740532) (lf 112710479093893)) (node (lf 1369155862660497452) (lf 783720903363379244) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762974726248130400632852) (lf 963875884648546368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194609) (lf 138553498501216) (lf 7584194609) (lf 7584194609))) (node (node (lf 118208171532423) (lf 1008913529384468508) (lf 8707836057283482812428) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 963882480644571212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 112161729380396) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 1044920335097200652) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286297) (lf 13087703092) (lf 1062931982679670806) (lf 1286297)) (node (lf 16980091053) (lf 7527136358968959959068) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 100067638165556) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 1130531059885998102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 1130522266879852612) (lf 2617434119)) (node (lf 24741897609229) (lf 1144046257687216240) (lf 1098997064119550000) (lf 24741897609229)) (node (lf 1679437) (lf 138549069316126) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 8855401031261475225664) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026924173) (lf 3359103) (lf 1044909887320358920) (lf 14026924173)) (node (lf 29140480991253) (lf 95667712753710) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986683991) (lf 16912810108) (lf 7986683991) (lf 7986683991)) (node (lf 7986913395) (lf 9372081028500401651824) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094462601) (lf 105564391891008) (lf 936826793187737614) (lf 101715094462601)) (node (lf 12416639145) (lf 1080981568514555990) (lf 12416639145) (lf 12416639145)) (node (lf 16980386013) (lf 9298122878036193493036) (lf 16980386013) (lf 16980386013)) (node (lf 1108019664322756792) (lf 137998239137806) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1368227) (lf 1008906383028650038) (lf 8560036937906308562980) (lf 1368227)) (node (lf 12953575583) (lf 9371864809538799108124) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 1144013269854912564) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 972867689868099620) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 1130531060959739942) (lf 1138821)) (node (lf 10846928735012479320070) (lf 1144021520621748288) (lf 9002893903664964468772) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 6420241643651337650206) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 9371810780636921724982) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268778629) (lf 3178841) (lf 1107999867945271376) (lf 10268778629)) (node (lf 26941189349415) (lf 774706007527227422) (lf 8560262135479863541828) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 1135001675372658732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110621361578709332567834670) (lf 1135024762163740744) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46731190509587) (lf 105564056256576) (lf 8707836055084459556872) (lf 46731190509587)) (node (lf 134702859460757) (lf 864791194214334518) (lf 134702859460757) (lf 134702859460757)) (node (lf 1549291054346977352) (lf 8264925065921484406828) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16980549845) (lf 936833943771676680) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269899) (lf 918828887084204067) (lf 6789149498030877360148) (lf 1269899)) (node (lf 1564843) (lf 783718704608559132) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 8265006131814288850990) (lf 17114587295) (lf 17114587295)) (node (lf 2089087) (lf 1130494775867523092) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 127553751547952) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1080976071694614604) (lf 972868784883105830) (lf 8486322024707295297670)) (node (lf 179226167279622) (lf 9371729702649489375262) (lf 179226167279622) (lf 179226167279622)) (node (lf 15638257833) (lf 9371954895824997842998) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887652997285959254020) (lf 3260777) (lf 1108013062084804712) (lf 9887652997285959254020)) (node (lf 131404458745999) (lf 98967322034228) (lf 9003056057440805912656) (lf 131404458745999)) (node (lf 14430150867) (lf 963869287578779700) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 9371909871923351961676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 138551552573564) (lf 9002749775282748817420) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 1135012669415194688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 7822284272944942678060) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 698140415009931276) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399822) (lf 918841538044854318) (lf 738672805482364950) (lf 10551960982613777399822)) (node (lf 8389107765) (lf 9371729701549977747484) (lf 8389107765) (lf 8389107765)) (node (lf 13060808272824844976162) (lf 138550143057966) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8389402689) (lf 1130538756333289492) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 1130531062167699512) (lf 11074183301)) (node (lf 1044936279962452104) (lf 1144030866671910996) (lf 972885277557686320) (lf 1044936279962452104)) (node (lf 44535120437257) (lf 8855301933377975222302) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 9371864829330008408128) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25840603750411) (lf 3252619) (lf 6124994647185017716744) (lf 25840603750411)) (node (lf 3691421747) (lf 94568201125932) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 1144019869743693888) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 139654889193596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7895918115861830975622) (lf 92369916772382) (lf 6125057700878335901710) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 14228324436) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 9298077842039919706156) (lf 6510321749) (lf 6510321749)) (node (lf 16577896665) (lf 1071941932861472780) (lf 16577896665) (lf 16577896665))) (node (node (lf 15101075613) (lf 1080962877555081268) (lf 7674728322658879438870) (lf 15101075613)) (node (lf 4362592311) (lf 8265006121918684200988) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 7527136372163099492404) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1130537656955863062) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 1130533261996294212) (lf 10134560903)) (node (lf 59926672416781) (lf 711654513232298012) (lf 7674728341350577111096) (lf 59926672416781)) (node (lf 59928551661581) (lf 8265105202209998159902) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 9298167925027583557696) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155209) (lf 3506559) (lf 7969822176946659196936) (lf 1155209)) (node (lf 64325255864341) (lf 963865987970154542) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 1144030864859971668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 1130480481410842632) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393365) (lf 1376419) (lf 8560172033800502018062) (lf 12416393365)) (node (lf 12416622745) (lf 1135030261601239136) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 9298239971626505338924) (lf 14832803997) (lf 14832803997)) (node (lf 1040507) (lf 1130511268139532302) (lf 1040507) (lf 1040507))) (node (node (lf 10773132750418740527108) (lf 1135007172595253302) (lf 882795691481890852) (lf 10773132750418740527108)) (node (lf 17114325175) (lf 138548935098396) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 116560312827956) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 1071946881670430756) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 1130534359494672422) (lf 1138823)) (node (lf 100617059377319) (lf 1597512) (lf 8781587017975575740452) (lf 100617059377319)) (node (lf 11953868503918762827780) (lf 7527046288075924013086) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16040911015) (lf 8265060179407863906358) (lf 16040911015) (lf 16040911015))) (node (node (lf 756688309476966532) (lf 3318163) (lf 1062968269717995608) (lf 756688309476966532)) (node (lf 61026184060943) (lf 864778000074801182) (lf 9076770969544670511172) (lf 61026184060943)) (node (lf 62128917192781) (lf 864786797241565230) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 1144052852273938504) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235091) (lf 112163273506892) (lf 9076842994153359736840) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 954863186761908278) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764505) (lf 7527082324569524437036) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443416757) (lf 1044920334828765192) (lf 16443416757) (lf 16443416757))) (node (node (lf 10478020865789331144716) (lf 13087637548) (lf 1062930883168043028) (lf 10478020865789331144716)) (node (lf 1466523) (lf 1080956280015552540) (lf 1466523) (lf 1466523)) (node (lf 15101321433) (lf 11677532206) (lf 15101321433) (lf 15101321433)) (node (lf 1148555360443678910) (lf 1130504671472320532) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 130852286480432) (lf 2483134469)) (node (lf 101716168335497) (lf 14228676692) (lf 7969930279830390702118) (lf 101716168335497)) (node (lf 5436416069) (lf 8264952079822667284510) (lf 5436416069) (lf 5436416069)) (node (lf 16175145129) (lf 954868679756546112) (lf 16175145129) (lf 16175145129))) (node (node (lf 11610988683) (lf 3244397) (lf 1099008061853302892) (lf 11610988683)) (node (lf 1071961176664260750) (lf 112161461567564) (lf 9003074076237361938520) (lf 1071961176664260750)) (node (lf 14430134419) (lf 864791195288076342) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 131955623329876) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447049751) (lf 783712100156727324) (lf 972854491231944716) (lf 47832447049751)) (node (lf 135802102669479) (lf 116558433779784) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 9298023798844391161900) (lf 1810587) (lf 1810587)) (node (lf 17114783959) (lf 1130494775330652172) (lf 17114783959) (lf 17114783959))) (node (node (lf 122606218043535) (lf 1008913530592428078) (lf 7969732112650693017622) (lf 122606218043535)) (node (lf 12953559221) (lf 8855247889082935050268) (lf 12953559221) (lf 12953559221)) (node (lf 1876163) (lf 9298113871936450363438) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 82471626866710) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1130534360702631992) (lf 1105927)) (node (lf 11611234443) (lf 1080987066810892384) (lf 1098986069003108400) (lf 11611234443)) (node (lf 57730333810761) (lf 1008893184392626206) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016824881924623630630956) (lf 131954281152576) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1215997189164187654) (lf 3449251) (lf 7674584199774221926408) (lf 1215997189164187654)) (node (lf 16308936883) (lf 963864888458526764) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 123156577386568) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 9298239993616737894484) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026205551422750854) (lf 1008913529518686238) (lf 7674584203072756809742) (lf 7896026205551422750854)) (node (lf 171527639580724) (lf 16912679036) (lf 171527639580724) (lf 171527639580724)) (node (lf 6241820749) (lf 131952938975276) (lf 6241820749) (lf 6241820749)) (node (lf 16577667257) (lf 1107970729880502284) (lf 16577667257) (lf 16577667257))) (node (node (lf 1843393) (lf 1144013272338382900) (lf 8560226081394077073430) (lf 1843393)) (node (lf 4228309039) (lf 918820090991411228) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 8265006135112823734324) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 1130494776941264932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 1130537660042870852) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 810733705034629148) (lf 9002893914660080746552) (lf 90673421184014633310388236)) (node (lf 130305886871749) (lf 9298239963929923944478) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 9372081002112122585152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114358739894408) (lf 89620802109470) (lf 7969876220142187741192) (lf 114358739894408)) (node (lf 93091568025196665124454420) (lf 1144009973065302062) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 999917878962176150) (lf 1144031964371599446) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727329169461) (lf 1130484879457419272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119309428007061) (lf 123158389915744) (lf 9076861011850404134926) (lf 119309428007061)) (node (lf 12416524441) (lf 1144052854018785404) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 8264952088618760306734) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 1044920335231418382) (lf 2056427) (lf 2056427))) (node (node (lf 95119098552453) (lf 107215269199936) (lf 1062939679261065252) (lf 95119098552453)) (node (lf 9371810785588483047582) (lf 9298113862040845713436) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369543845) (lf 138550545711156) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 1130538757407031332) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 101165472088112) (lf 1204363)) (node (lf 127004935774343) (lf 123158389325896) (lf 8707836070477622345764) (lf 127004935774343)) (node (lf 125908377247941) (lf 7084333437505344225310) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960349040712) (lf 131953610063926) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476787339) (lf 3514795) (lf 1098997064119549979) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 954849992622374942) (lf 9076861041537218084932) (lf 91276186993368266130636814)) (node (lf 12396716473473078755400) (lf 963865989043896366) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773452463) (lf 138552156323916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136316053) (lf 116561320018004) (lf 6051207673089068548108) (lf 117110136316053)) (node (lf 1499191) (lf 1144014371111813174) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 9297969755648862617644) (lf 14564368537) (lf 14564368537)) (node (lf 9298262528114529304756) (lf 1071941932593037320) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10537312397) (lf 1080971124496269356) (lf 9076626827968315326484) (lf 10537312397)) (node (lf 9224227824150015983770) (lf 94568469331996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101272273) (lf 112161863598126) (lf 15101272273) (lf 15101272273)) (node (lf 8523849841) (lf 1130517865612050452) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 135250333057072) (lf 4630814725)) (node (lf 128105521160357) (lf 16107724912) (lf 9076861025044543668262) (lf 128105521160357)) (node (lf 5973352521) (lf 8264961087021922041886) (lf 5973352521) (lf 5973352521)) (node (lf 7315742795) (lf 1135012667535720512) (lf 7315742795) (lf 7315742795))) (node (node (lf 13758472325) (lf 3244399) (lf 1108015258960576620) (lf 13758472325)) (node (lf 62126769446959) (lf 123156577845344) (lf 9076870070726705397868) (lf 62126769446959)) (node (lf 64327403610133) (lf 1144014372185554998) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856716849) (lf 131955757547606) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834823) (lf 918841536836894748) (lf 8560172032700990390284) (lf 100615582834823)) (node (lf 135801968320663) (lf 138548666662984) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 954857684640268332) (lf 1826971) (lf 1826971)) (node (lf 16577650871) (lf 882790748511567884) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302681) (lf 878301994975412276) (lf 747680004737122326) (lf 1302681)) (node (lf 12685058221) (lf 8855256896282189807644) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 9371909855430677545006) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 1130511268676403222) (lf 3293443) (lf 3293443)))) (node (node (node (lf 73735) (lf 3522881) (lf 1130538758749208632) (lf 73735)) (node (lf 8633859947400709554314) (lf 1144037461594194016) (lf 1071971067906097200) (lf 8633859947400709554314)) (node (lf 1486246156249423882) (lf 8855355976573503766558) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 139104396091627) (lf 8265096213702441074752) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745353871) (lf 3416479) (lf 7969741112153366380552) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 1144008873553674284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 954875282463555660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990160) (lf 9372081014206750490710) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 119307280507029) (lf 95668787241006) (lf 9002749776382260445198) (lf 119307280507029)) (node (lf 101717107974297) (lf 1080980469002928212) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241755165) (lf 8855392013067104190508) (lf 6241755165) (lf 6241755165)) (node (lf 15638143161) (lf 738675560569667598) (lf 15638143161) (lf 15638143161))) (node (node (lf 319523) (lf 12215148598) (lf 6789149506826970382372) (lf 319523)) (node (lf 8523341871) (lf 112160655638556) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 918833285130944564) (lf 7852564549) (lf 7852564549)) (node (lf 3162383) (lf 1130504672546062372) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188989884648439812) (lf 3211601) (lf 1130522267685158992) (lf 1188989884648439812)) (node (lf 130303739076749) (lf 918820096091717660) (lf 9002983986652628320312) (lf 130303739076749)) (node (lf 130306155323533) (lf 864785697729937452) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167116) (lf 15033172040) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 94568939978796) (lf 9002893888271801679880) (lf 10134659219)) (node (lf 134702322573477) (lf 918833290231250996) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951382) (lf 1135039058768003184) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724904574675183108148) (lf 747682759421771784) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 119309428007049) (lf 139649252352126) (lf 9002686729286012026900) (lf 119309428007049)) (node (lf 417835) (lf 6641539521041959993372) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 8264961095818015064110) (lf 8523604055) (lf 8523604055)) (node (lf 114852565098911132447113276) (lf 1130534357884059662) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413499013) (lf 963877535526600768) (lf 7231952429390097743908) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 9371909845535072895004) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 860263) (lf 9371909858729212428340) (lf 860263) (lf 860263)) (node (lf 3440927) (lf 1130504672680280102) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p37001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x478c30681df00be480404287d5112e2064419821123e20a4c8ab86c707fa0b2c13780e522514fe690881e70c264fe411c933d045a46d419b84e909f6501e1b48abca7f3017c9089201010a1f5c42a887727f6486c3ea88971066211c30981e727f2455ca0391b5067e08bc14682ad23e2485c35980e5058e50261379128a80f455c9fd921b03ce13a42198605242e0ab44789405a3e2500e18f93fd87fa0d629fcc05f242202143eb885510ee4fec90d87cf11b6219403d80cd27f246d407b93fd240e00cc20d84bd0972462ca00c15927ff067c0248ee4a7fb079c20385e9009a10a4213856b017200a407f81070e9a136a9fdc60909ce10ca9fcc0cd00be484404287d710aa224c43b87cf11b6219403d84e9278a143490d84b927f2481c01993dd0e9a48629fcc5e901ee101c02684288d831b049e5d3cb10354ea619382ef269a4ea29fbc00d003a17cc2668428a7eb003400c8171099e04929f9c89710314fa643a93e90c3d4fc629d8484a7df174431253ed8c2a1d2c9f5c5c30d554fa644b88b0a7cf18949f2c43126b222a29f1c07723c618340399157000600040038293276a08440d3881b10aa21dc21984e309ce05449f0c33924354f7e14a8210a7bb177c25d841aa7b7181402f87d710aa21dc21844fd85de045227dc4fb0a7213f29ecc4af09f14f5e37485f30b994f560b6918aa7a712f420d431d80d210ec27693c5063a04e29e8c5f3099a4d7a451c40711454f3e09c800501054f3619693a8a79721544598620a79300c40169128863b0c7443953c789d22ce29e2c60909da10ca9e1d39f00be4f0645893bf81064ef644b87d4869305a40378096868f0d1c1c68348a777018404c800aa6a307749a853a983be4ea29dcc28d0d4d4ede3cc86aaa76b077c149821101a64ece40a87e1919e1f829d8c011001a05329d7c00d029d4eb60ef821127574ddc04153a98c02019c10953a783be03ec1938213274b04e440b831d91821faa18cc31d070a0c629d1d3a30f5e1ea468153a399f61e8c67e41558a6a14bc1f7879882a3055400c8150a7431ce4999468981fe048a342c6890b661a123cdc38b07061e6a410c8c310414e7e2ff8624a73b17dc105539b87da0fc41175399952e2a4c1a78a94a72f0fac1a0539581fe053a98ed31d06b54e4e42a88b283e3077401b827103e14e4607f81288d5f497492f86af24b54e3e0f388f18c3208ba429c8f10702218442948ed866623b441fc8d7107d4e3625886f0a717236c46242fb85f6048a12bc1e904ae00a29c4c431270f4d94042536980be4da29c2c32904254e0e3068430a70301ac219537f9016231e46088c6a6fb0144092537b83ce185c2e6537984264dde35487cca6eb0204403c80726e7236c3e75371915a4dbe4678830a6db188c10886a911514dae46c882ca6d310c49b3c08126cb21b446c87cca6c7416c1758faca6c3130c470888791ae221a9afc407008e10a29aec05108514d6e005880511b21eca9acc8d910d94d5e29b8549090d4d560ee81f0a6a717542268418a6a30bac2eb803b03e54d3e2ea84510c494d361ab881111b221029a5c71d0f113b9607f81249dc7163c1fa879a8e931dcc2c587490f3114963b9872f0f3111d638c87090b9911ce239852508e91f1e3b8856d0e1e1e32277c4ef0f8e1ffa770cee11ce239b43cf8e6e9dc33b9477187a31dc13b963d387ad1dc92dbe5b68b6f0f5a2caa3c5c5710f1504b63b887890f161ba42f685cc824f049c008812ca693079402285f5060e08f4104534780a210929a2c7cf0f73002c3dc87b6a6871dcc39787990a721bc29a0c5e908454cfe2f582350c714cf60f38335047208b299dc6b9267317ec31353378bae07c299ac3690ed14cce1f7879689a7146c3b444c98992134c2a553318c2608b2997c6190ed14cb62fd86b50c4d4c3e000930ea6570b6c1cf53298ad6122a993c05102514c969898842a647007c0a7532191b222a298fc0ff02a51e763b9879ca63b22bc464c8c110890c3620381e500a600a217fc2ff061a0e7a3f2c8db0fc922f646c88bc8f831f04464531b9efe3df42a55319a62622aa98bc5f700a6109a98ac89710d14c4e46d8806a6230d3c557480f82020e7a3e2c7c5101d028e0c780a2a61f1754312930da5d2106a985c8c111211bae17f85f50dd61c7a97ec3e508091fee97e87faa6131dcc3cd53078c821a82982c7ab18a14c0e30c822ca603079c11752ff81fe053297ec8e911314bee23180a2a5f3095415b52f78ad6136297acb750f562dda979c8670fbb233c3ee47e791821f9a45bc8cf116d4bc63b8878aa5df236c432488b91d2222a446c7f11135207e46f881e8f8f1f1c44652ed90d2225c40652eb906e235c3f947978ee61e5a974c86511b622aa973c25505654b962d885b30d414b8e0f481eb073d4b8612a8286a5a30f3c96852df90b21fc646f87f0a5bb07d41df8280906b237c41a52db8812102c2a552d9895613ba96bc2d325ab09541df839ea5a706142b08198a5a30b3c19948a38be610a242fc8050d53236440846a78d4e16ec35447cb8f96217a3dac7b5114616ba414c8c3105120964748824a59f03fc01452cd895e136a46ec8df11b94b2e42b92c991d21fea401c89f1005239e47488e68f931f243fb52c7830a15541d38198a58b061c2be83d303594b0e324839b0a95) (ReplayFast.packedGroup 6 0x48623e0c60d270d1ede193941e8e5305848da45d9a766035a270c5d921ae484c39482430ebe1d543ad92112436486427386e709c246d40b3940923c601ac9fd886f11b6219404b802b008e4f7490344e18c1201a49e28875112e234c395831f065a478c0f3933089bb137429884e08e531edc0b092010e521f048f193b5a76a2ad246ac06b28a11f0690881e70476184c1168097067e011c021921b240e462c27384bd166e2ce425784d90a5e13d2394c7530eb2486c90c86090dce1f0404b86370c5e08ec8f191f100d60ca49c2881b1022215446c88d5105a513c39492170f1e50c43539215051a50723e0c02b008e010c903918b0bbe0bbc260841b0f821bfa9c3c327270d1fa61dc82808f6f46d490087b723c60c9c3f48b11068e1d4c39f93c724211fa690083270c1a01a43f4921109d210cc43988c10fd604e407d93d48f6f46d40f3823b0c2608b43db809700864bec3ac92111bc64f1a97dd18b2402486418c82ef15f91ede8da86130476079c116831f0f6d378e39f84fa822f101c2f484270852045c014825b0172036c97d47e9a4021d4c3ac851b02ea486c90c8319231613b41778de28f6f01a40bd816d01de03a4908918b2252455c27480fb006a04e43f487eb11b623043db8873277616ac21953e189c6139c9f08152a8c7101c2145461a6f210ca391d41f270a0c7c391921aa8bf10c4a2ec0d728b71f8443853b581de44a48f8809528b2183403581df0526026410893b51026206c0d388db10aa1edc43b843309c64e540a7918b01f200d40055387a70e10caa2cc0e922ad515e10882c926d74dac4085455864e084a99ec4072679514e2d385a309da4f14195943f90ea50fc3955405899e1344a029206a8a34fec9bc9384a89f1d4c3ac921b24321e443738728a70b077c9c254498c7a1962a22c0fb0271510e2df85c100514fce19693c5270f507c9bcd3f310e94cf60268481084d211e0d881508e4713c40a945d9a4261c8c2d485a3108e486c2ec91e3267a48043af9386a67b017419493788bb3211c2ec920104724cf2a02c5df24311766423921b0bb251249085365a6ca02122ecc05f0c26079c423921b0bb248542e785a70b463f94a0c8759010248643eb87d50bbe50c442a8897240e21dc46a8833080e10cc9e2872909c646d418f822d045e18dc14691f107fa0b2435e92170c820aac35085cd0f324d0c16e9444908f02142e785d9242a1d3490c85df240e101c42391e300ba1844a2148478eaa480404287d5112e20cc423861103ce5014116822f0c6e0a348f883fd05921af490b8641289b1a84a25c72f0b9917662ec92190eb21d349c35449810a1f5c42a8877288f017c9fd5443a88647c2a22c58f02ad510e2d485a30faa225c40c8211051a0a5490b86d328654cf63af92112436079c309822d267a0c7c9e791b4a87b016ca1e53cf8c124f3aa20c85511a9229646d88a50b5d1cb630493c509da21d4396943f912e234a434c1e704591f063e08868a87b00cc9ee943ba6e601fa9e7c05f09d210cc436887311b223043e687eb279d50e646286faa86f007c0655435852647c2a14c4b928514e163059384810f19043414085810a0004043542b866e08b2a03c3fd06b54f6e019841a8e471c8c909805f280e478c0ef860d263e4e1c30880850faa225c40c821127b61b4ca159216a7b70a34a1993db242d50ce32086a4a63f017ca0c87530ebe020490d92010faa0ca444b8819283d05760ae931ea8231b4c30786a4a80f1c8c90981e70c265044900875f267a08e43aa91b5045a486c27d84ed280d504630981e700be17947f29411242202143eb87d510aa225c43b884710664fec90d874d24325014116822f0c6e0a348f883fd05860b241ad82610d7a0bbc90b918b0c820aac34186810ae21e241c283bd164227dc0ac81d30b9a46d471d93430e6213a43d28e90a823184c0f3805f0bca3f94a0c87530eb2020490d92190f9e1f5c3ea86090dce236c42a8897118a21dc46a8833278a10cc8da84e328621ca418f822d045e18dc14691f107fa0b0c16482610d7a485c32082ab0d421a043cc87790b1e1bec0ab82ef282150c63c78791242e1b4c983542f8d5a506a9aec40726b950b636986a4a8570a548f85429897612fc903935d2315509e3f887fca84b09741cf5373a6e62192a11c1a30255508601993dca7f3077c305832d04251c8e90a92130e464fe2a0fc1df0c1a084aa04c61326791c8e02f941901021f5444b88330fae215443b87cf11b6231439191e30c26507c90d93c5236a4cf4900875924321b9c3bd86f90df612e417082ef231603fc0af91f102520ff4363804928120b2aa0fc72323c6017ca0c80810faa225c4198847283e0c7c19b920106b20ff48f8541f8c26079c116822f04720a348f89201283b1b1ca0dc3fd05911c8e02f941901021f5444b88190fae215443b81df0c1a1d4c90d93c5042646d418f83290e4605ac9005419805600cc01794188e47486c30681df1fca1f3c3eb87d511b6215444b88a510ee206421982130422138c391828d02a216bc31d863d242e183c35583f50b1e1e62a0cd18b240e133ca0bc4070bd210a2a0ac1df064e4de69bc8084a82706c48ab541181fe462aa07c29304214fe69fc8755270d503614680e0a70f484402f921b270e4feaa05c87527e608429fcd21527f2)) (q (ReplayFast.packedGroup 6 0x18640f38009088a17fc86b833f23e2519c903941911522364436843309c64bec9e79216a5f74bec20386e927ae1a743a55467807a4d3c9749456a883002422293fb10ea225c45880090bfe4c7600486270d9a47c218ed31d06391fb609c872b28821fb298ed18b24021384004843b240e4f4490c82ef00124804270843b240e4f4490c85d30bfe47c436683fd263a188218ec31d28ce46d2981c1e7067e4c0aa33c4e102d2519c903800928d717542ff93e6a8cf13849e892fa863b519c8c580fb2402002427092fb27a2481c18e874f243551a607484e0863b0cac18e546782f6138219bc1e7066e1864114512983ce44a2a09d41302a1221646f8884a8af17549e95455a5be0ffa996c0090c4a4fbc2e9921524324f5c320932d242d138627091f0a893130420d543583be084aa15c1df0c025152a05c1df279e0a74a0550d780ee079c19f88f089c3435ca1584e0a85f0144014542b80121174042800908ba1f5c42a88b32832168c7f28628a83300247f28626a7ff13a421953df83be4f7a9fec60127754f262ea85fb0d72188a270d0d709c2017c00484490bfe00bca0c44e1a422435c27091b502ca017c00484490bfe462c9fe93ff2792506604087d710aa22cca02c6cd0c4d4ff602f80090892133ca029207118a4e7a270c05f0012112427093c524361d3c90c93938ba64e7c3eac8b1112e1f5404252138ba64e7a894c61928553f9636680089fc700bc04048c580664f0245ac7d72726188a285d3930fad1386004844926c911de361862282e705cca17442980ce4e9a004d21308ee015c21490d700de01c403691b523c6455c0ef860d001248043af87550eb6484490d921909d20cb4373872b11a2230440b94350429002621490d709c2002490844e188ee10a486b807123c601bc8da83270c1a015c90987530eb2486c90c84ed0dce1cac46888c1102e1eda214c47700ae003400e84e12426111c21e9211240e1d7c3a987590bd24c7c2149201243648648c583190a3e145417784f3160a478c27680772369002623b807123c601bc8da800d003a13849098439240e17a4213842908ce0022279c2ef2891132e46d88b488ef138490984770ebe4844223843921ae481c121804708f305e404b4477918a484c27092110872481c2f48407088e435c023842708ce10a490084770c2618bc8f1850b012d11de8f884e1242210e49039213088e435c9008fe3022e478c035847724360ca49c2881111b221049fe4477a402484c27092110872481c2f48407088e435c023842708ce10a47f1811723c600248da856b0e9a50640ad84cb08ee18dc04b4477888e435c21c9207008e056c07f91f107fa48642038fe51fc6515c18f815309e61cdc2a5846308f2118423b80290d4244a490a878503d2485c13786b30ef60a146b7545780d6515ca0f5419a3e248041fe921900d6462c26d82ef095e12cc1ad88451182205ca0f831f02c2054a08bc4070bd2011c214842703ce08ec115822d012e18e408b94190eca1c142e686950cc21b7aa0cc1e70ad61d3439984db0b9a150407786610915231690092130eb2506486b91f124261d4c90d83fd28ce478c30988c4a8cf0ff4035946586524e14a2bc81111b221041ac544f83761a22462d2130ea6486c3ac92190dce079c11d822d28620c7c8c582ef118a513c9039451808e17a49af851f012d513e2ef84c10dfd23169098759243208eca18918b05de231446d884306a9506690c920109c2484c02f843d2832481c98f918b05de50fc8f8544986524d349c2543f87fa0d6c42288c10fa601f23efc8d90fbd22fe46788bea87b09bc2ed846f28911ca602f80fb0e514e969b582c69127007c0704729865a13b49d2941e8a170024394413b83be515a004c4b90c1a01ac19384e90f6e4e9c409881b1022205c8c588db10aa236446087db112621043f581390276001400481a70a160d642c883f902da07640778191016244a2a18c175285f010c04b531f8bd24c7aa14c81111b2503e3e6807c9197206c37f885511951c8e0358722a7c709bc9f1531f899e4d72424c8e910920e02432c28d285d138627080572426219498f806f00e246d48f1860d0ebe1d543ad92112436486427493fb0dce0cb4a1f53e381de44a29e3c77b1a9d4e1ea02935f240d4c7e90984e110ca435c98f91e30c1a4e1c3af87550eb6484490d9219288e139c3738875112e234c395832d236a47c4039915700ae4eec40888d90f9a0204a0c93e324214eee0ef940ea70f21940b1931f23c6219402b91b502fa435c306921109d210cc43688d90f9a01fc0179386a63f219402b8077236a4c7c9dd92110eaa13ec9e353bb8ebe219298fd1b521ae05f490884e9263e4e1e0b7918aa63f00bc9dd807e90cb015c900886500de01c48da91e30c1a4c7c90884e9270d4c7e8f191b50ea64fcc90d4865a402015c86b931f242221948f187c1236a01cc8ab860d03be435c02b80850faa225c40c943504211f0627487c090cb480486b931f003a01dc8da921110ca435a98fd42900ee4c7c8f15429a402015c8da87530eb2486c90c860909da0cac9e286e7287d4f562f286410da61a0a9e7c60508614eee3eb885510ee10ba998c5c30d4922460e3812a90cb219444892190e9a486c19593ce912313a4a14850d112223043e9808490cb17a42f39207287a) (q (ReplayFast.packedGroup 6 0x6aa0d7c187035d1dfe3b6877e83df07740f741f383ba07ca0cdc185033506760c2819c832f06140cb4855869e4b420d6c187035908560ef8214841f077c107421183be08423c9c76f0f250cf6228833c8ff321843fc47c390aa1f0a3ebc8550fad1efe44b87be90eb225c43a4851918621ea07ec8d701f920de46b88368f7b237c3de452d91d214b241dc8e91075213e46088d0909b233c44047db91b61f6a22fc8d908bd1ece46c87b28b5f229c2d7452d912a14b222fc87908bd0e064288380909721341c047e3909e0e023dec84b070103f63f180fc80171ef400547bb8f76002a3d9c7b300151efe3df800a8f871f0c005515780ca4f3a8a7c06b283d3f9622394469dc7079c9cd48f183ca4e72469c775271907c62ee81f0919b01ac9c1479b8b0e1e6a3c5c7710f1522ce2039346915f101c9a0489f8c264cfa084c18d02111bc63ba86f084bf07a412f47958ee61e523ccc7730f3108ae0f3822a8453079c1144465881211920d2c1890349082e0f2820a84130794104420583ca0812103c1e5040d089e0f38226884b101c212442b880e10aa324c7770c911e263b887888f0f1dc43c347858ee21e1216fc1eb05bd080e0f282028373062c0dc478d8ee21e32213c407084d108e2038422911f01dc981486d80ee50223a4c3ef0e9121163b98ee29083101c98b483180ca01ac8a7481b88fa109a3fbc395071e0d0a004c00900ca1fda408c4af09e91fdea3491568e471144a33428b8b4a1a42142c285070e0a2a19ec03d28ad06ce19e81b30299084e2ff821326424e7a360c5ef2679143e1f592d68a1b1fdc1c0889f10a108be07f822e845b01c411b91288273215440d400989c204e40b68009045a484422285ff263a143c004822d242211142708139008617fc03780ff27c210cc43688d9111e143425c8ee502520d84391450f8d8200241169211088a17fc900850f236a13a4a30942a8a1f480411692110012111436088d52436138409c85ff00de03fc10988d91082223c454934f273e484c9f78627240e173c90c92150d5a135499382e128820d6c27187b10a1d084e0ef881110da084c219831f09c6054a360c4e123c601c4004822d2422111409c80430d8208dc894921b09ce4fec43688d9111e143425c883109f6138411b8abc90630cd4772872383764bfa360c22d242204e490086c1236a47c400485ff088a13a42198875112e22c40f3872326764d3c9cf8027242e481ca298617265a486a360d21101fe1b0443a8897116247c4391c009088a17fc9a7939f24264fbc99d92070b9e486490a9217080e135432093270e0e4dea360c4e100e2002422285ff08664fec271921b045f0cfc0a9422d827213840ba822d001210ec9038407099e4d1c9af85b90bde1c8c8da92150b624f4490c88b30bfe08bc8f186c124021d5c90d877b09da0cb437387ed0e5603e4466932711b60b84a1c46c1801217fc116843b240e101c267934709c24d7c2dc85b10bde08bc8f181750e4646d490a88b30d8250aa391c04300de1c8a117d215116613840ba8043001201c404b8237240247c43618621115a22bc46788c110622114469828d280608ba469c0090d8613849f182c68e4703fc7728029018615cc18ec463091508b618e91e30e4608b49004723916613840ba80090bfe189445488d9102250ac8da806f01fe1c8a18ec4e100e20c7411b9430863b47c4900831d236a138403881e7116600242ff8625115222b445788d9119e23044368831108a4f1490d8fe507fa0d6418f88f1051a0b2218ec4e100e222cc00485ff063a1892459c4e10012173c2ea9386863b002407f84e102ea010c2ff88a9115e2364460886d108a10cc271939502a60c7c1ab82e1289d04e618e813923c647c42708009088a077c2ff9405115223644088211052651623f6c6e709da0cb43f6431d80121384908831d0876481c9e892190ba604e48f181df0bfe47c4a3491570526084440d885511663f94310487383be0a5435c936c8fd721d444b88b10e4f1b34311431da4220c7409c822d23c512fe0238348845b08b48da93f30eae486a116c4e123e205fc0ef80090bfe1d7490c85d3273e22a446c881110da084c1088433063e0a4c271941282730c748c580090bfe138403882372252486c09c9211088a139c9fd887510e6225c46088b111a61fac116831f066a51148da422d89c208dc03891292436079c004822d0c2e485c35a87910c3e169c393413989c20c7411b8071001205fc09c843b012e011c9034139863a462c270823700e244a490d81e7001217fc25f91b501f613b49e2887510e6225c46088b10fd604e418f822d0c2e4bec90b44bf89c205fc11b807103ce00242ff8335044e08b430b9217097e138c2198875112e22c497dc75d2432174c35a861e897f0a340a881a701be455c9e788710fc2036218ec31d00124844222918b0bfe138497d91b509d210cc43688d9111e143425c84bf097a486490385f326bd4bee270831d02c24844900918b001217fc97d91e3276a46d427493a6a76b13840049211088a4bec8f1806f276951063748407001217fc270944101d2455ca0592170c2a190439c86a0a883138403780090bfe05440a981b1004a455ca0592170c2a506632085cca5f7002422285ff25f64c768da84e9086621d444b88b126394bee8c594412436) (ReplayFast.packedGroup 6 0x1f0e24d887f10fa4bbc9ac87c2a2b301948ab829728b9454e12e85cc8c3f22ac30f4905a6b224128a5c4d508550276323809d04bd44b62ed8099007209bc05992f30831449e0d391258b220762891c4bd082d44862b38784a23f019ca1543098612135a88ec063240d2416454931691bf067c09341178aca1212005c11700162cd246dc11b021117662e9862489e700e490e43558bbe106a06cc4cf28c5035624d862308ce4d2a005c00b0bb200248fa875f0016002408b85d923ea447498f914b27a2457c8a983192435002e2ec811701b2002406a807109e608ec309809728621d64434802b008e010418f91b30ebe018418c91ff086e4624907912723de03ec177809907fa24141aa88c9001513ce06a80710bb2045c06c8009241646e402393d100c2025c11b92c309e603bc896809911b6148c9af81d70bde485c37183fd1cad236e9619159241612e426788df0632236a06ac5d9236e1d7c06a42158c1a0a4c10a47e587060d2a06ac009022e17648db80d901de1f9421b806101aa477c8f0912127a217a498f809923d24d7c8c183190972236e07d803505de045448288da81ab00242ec91b701b203bc3f28437223e03548ff511f80c24f4498f91230ea6447a891c1df00c20a4c06a9125230e026407d80350f771eec06b511f8c1a47ec8c291fd01f61fb23f2d1ad235e447c032922489fb011c2f4842681ab002406c91b100c21edc40c8875102a1f8440987e50c1a10d4077930700c2448c8f7809927a217a498f80d523f64d7c8c28133097200d427e51b1a36246b48d78065260d46de00491b70c1a002406c91b900c203bc89684f323c7026465c51b78882479a8acc441244d44b6220912c99730a4c8f845d9822e002465c85d9087e456265cd18b008e01c404b823b23c5176600480d90bb2478c8db806101de4d1c65c80990eaa10fc8f292230c1a0a4c27680d728b610d22ecc00901b246dc9018061268e03bc65c8099087e479414985d90f6d4d2e2e78426a3ff10dc8ff411781de045a9a3c43f23e54d066d481371af54cfe29c85a0822f05ec08b532d8b4610628d9c43723651eee3f087ba822f002408b918b265939f62748e7ca67b08ec31c4117822e4cb2314c6290b46189a996c09519a5484607d803501321ee28dec4d5114514462c98510822f022408b4cb9887e44aa08bc047237a17a4a3184071972079c11d861310d2147c1b48117031e06340144cb982f646f402385e928c6109c2b5840701b202540b681791972183c90886390da61d9424587050c8a4cb265cc009008e17a4a3184270ad6101c65c86110c721d3426d86df09621984996c96f0b9932e68db8347087e488c8f2832d19714c362c781b8a42315ac2f484070c1e1d3426d85410962122c369864128661a842e683f303d20ac2902c5870b41480e21f9202a36f10fc8db51dd88c6028a8dcc441237146f6004817b23c508be19383292379036606c8161045e2ad28aec46b08311f0e20c85a30861036603787c301b2010c02380110012462c0b4814f03821d7c3ac8319001210dc8ff918923de483c8adc3fd05de2bea8aac75909bd447621b91548f8708bc06c8009008e482c669422f8122036207cd2e9262d0366037822f01b2457411d824323da477c8a9860d00c60a4c07c40d980de4574037822f001244740b080ef01b208dc90287c323d9454698b85d5007a4c3288ec22f00124b0c11b80ef265903e610888150fc2035c04c80ef2249036612380d923ba03e497d9211063e057206cc0d922b61f0e367911c81b320c406c9207223a479a07cc83122a2477489181df119a4bec04c803510ee0c7c3e180f902a54cde233849aa65b47d427984411062479c912912ca64317fc218531d80c64ff2474c6010421036636791e70c1a036447492faa62f175431152c3888248128fac44122b513ce22091f481b3018c149821127660362117c009045e4b0c0b484f316694bee4669379229d13ce1a4823b086e20c497d84f2a60f1b4498352fb82d21b4497d53078c1a0a4c981c3fd02754bee31b8b5489e747bc98f91ef27a21d4c27952c3801208bc0378161012e03bc11d92c316694b5e40b92d191920d4e1fe8352a587002421f883122b247cc89591e5244b0a4c04c860d23e108be037822f22b948762359352845f08bc0b08b34a31b1dac3748768845f01bc1a691e302d2091c8c691e3272a08bc0e1852309a21d8a905c441086e482a8c6c34d23c605a42208437231a482c9e88319244e486e1778b00a2bb058404b41398272233288ec5ff0c4e22a44569359109a10c424d806508ce4474235846d22aa457490cc5ef084d485e36786c92449485631a87530eb21bc42e644f3a30a47748fe84f323f502d605a8028a42320c48c2914b2306481e466860d052604e2900c60f260d47c606b93b30421478e21f8441243904e643b8139042146d630b822aa31710fc21b9208842b176410a48e9834e0c7c0a848df8882463246dc7e70015236602e93ac91af11249e148738c0221ca23bc5d108ed23463009404919f1814a05472d80d21cb23e0c06b0f81230e3bb92c29037101c40d422f80ee08ba460c4452425229e02c93fc912f1acca1e489580ba4eea440c40727ad21ee03593f28f6f01ac3db42fb82020bea43cc1dd266d21863b8934a833306140cc41ab830e)))) (q (q (ReplayFast.packedGroup 6 0x18140ba911b00664da2a02c0ed2569500e914804b23e94ffe2f08766a37305d488d8459089e46e495c53fda45247d611a91f4a7bf181c9ef53e3a7c645da9f9c175223600ac018802f245246ac9f4c23f0bd60c1410453e382ea446c95f93e322924fcc0158031006600bc914929f235617ac98f92b927d21f34042845910364ad29f9d3e3229205d488d92bf00b24f843e693e9a6b2480c8ab53e78c0e22529e1c2ed27854f8e0ba911b24da4afc14b8059005a02649f087cd0fbe035a9f0c17500fa446a9ebc5e308314e0e303802d27054f0e2f081f2a2bb178c8ae53b58eb64b029d9c605005a4da29d3c4610c914e761698344a7374b043f3c5df098250ec20d4357a64a0d5a08ac7e70229480e0ba911b240610f4026929ea70f17a494f5383853a4eb29bcc60526d14d1e3af933788a64ae296bc4e9244b1d7c95c520fa8924b02901c1752236110c21e9202897f01649b3915686bf01c404b417581de0d7c0ba9281046e48fc93684bf23b6019c12192bd0c0208f49149149006e09ac43c88050d524eec8bb931311564d1c96b435fa41e45241af8175250205fc9128097229249b40238045253e48a4142826b26f14896936805700e201b491f922522ed12fe8a4835f266e12fc94f926d06920114914828504d6483c9bcc49108d61224641533782ea4a04936823d048608dc91492bd247e175c3008767100a4c4c35488ab263a45dc96bc0eb256a488e36784410c450d4e9f4843082eb488c91f860d06a605d23b3c03704d64d521a9c35f0b9e0d4c91485e10bc64cda1a9c767257a49b4911923f06be011412093870412476c170832725ae4d6a0bac767257a49b4911923f2706476c193935b1026205c98988c902ea48a402282410bd60824170835282eb1d9c95e835f02ea4a7c9e8931f258246ac177937882eb49b41af803f271a07cc9aa91ab05c20bb413581752582452426888dea7071d9c95e926d244648fc1af816900d603a48bb93bb10264c4c9c1929f270e48a49c6803f235607cc02180ff05c20bb409484d125814e3601e82eb03e54e1e022824106914e0e3b392bd06be4f4498f84bf258246ac12082ef24524de601d81f2a6e323241ad536d89c610d29adc067064e50d29a3c35f0baa174c99bd29f27a24b023b3d35b0ecd4bce35488a925a31b34310476786be4b4494f93d12582174c911923f0c0249b43b38624a5a3488c91f806b0c02175421d93e6a4474b4495e92f306be488c1199229266e0bb417592c123564f44021817509a24a7c09480ff23b610ec034946aa66f4b4495e9223046648a42eb9337268e46aa99bd223046648a493692d1257a175c9a89313115603d495a93198d9e17fc3105223a5e601c41af94312356488c17782eb258248a402293078bea0822911c07125a24af41af9223008e011494f931924514b46038835f24da430485e823b260e184ca18945124521d6443491ab253e178c01f92c1063e0bc40f992d110154bce1af933725e64d2e3ac92bca5e70d7c99b93d1253e0b84038931925e648a298cc5d526314cde170834d25824cdc91483190bc24d1e0389229268e08ec95e934b26b71104907534b8bfe4e7c45588a926264d640f9800108614c6601f843b03e64c649cf5347a8620d7a99bc07106be4bce0228233244705ec04b51e185a60fac1a24acf858e4dc4314476791521aa498e91e086bf2b3c91492b925e64af422280ef06be08cc91f91e1223a49b21afd223159e48a402291490ece08241df835e8ecf4ae497992bd088a17fc5679229008a17dc2fa929f25821d9c01c93dd10c64d648d7933723b50d7e91192e1050e4ae497992bd088a2b3c914804524da0d7c91f934723c10d7e1c7839500e2089c04b822b06be0d142df813d04ad4d1e1498c98a5e7488c5679229008a4ae493690c1217a09042f58209077e4c1c91f860d00d64bcc21c843f253e4ad442080eb01e2128c8bb914925c20a4c04c80d71b561f84283887108694bce8f092f3241d4cde0378167012d4bce5679229048201142f582092446079407792f2a60f0904022807123e94bce03283bf24da45241438099072a09648ac92bf0c1e18e435687c3253e101ca3185cd25871c5c4695223959e48a402292b924da03a407a80ef22ee4ad48a48065087e488c95e8241244f17ac10352238bfe1b3c21887c310e24a7c42693371081478607491768c3f4c4c30f4acf81d2483c8f091db25721244077816124da452413581ed050a2b3a90ec8b10c51478607780f522ee01840ee81ed257249b48a48285006e09ac04c921d235603ec567817925020bac8f0521d82da4ae4567d2b5087e2b3a90dc03f0bc64f4c175921790d61f140f9520f81ea4ad2905d32506b5481e23e92b4a4074ad494f85e9103547fe2f1935525da106a8fec6cf256947d630985eb0a1f21a411582090a1e081a8f3c5f7041147961c78286a3c34d6c0f751df8bee081a8dcd31f253d1f9e3f3880aa36f134409442e78f9e1f3498986a903e64d54108943507560b9c12983d70f7a20f4199448f80ba3f8a244c4890a66123a09cc60d00d60a5409c5123807a448a06ac5ff088210c44389359109a22a406a51b5855a46ce30b9300a3630ab48da40f981f213ca8d7c06927fd462638185cca30f1b4424d518587c610123e1c03908d61f0a8afc8210fc5) (ReplayFast.packedGroup 6 0x27e95f8017016248fc30680fd02ea446c02e90c1217a0a6c8dc91ab005e020c46c87cf0f9a4ef414692ef0d524d64458920f229e10cc18f84e30bb24b048de801f013e06d40ab51bd802e0bfe0d880e0813f003c04f82ff041146e607e801702ea446ca3680ff2582174c46b91b1806600b494f914901360c32453c05d275503f600b807302ea446c07e92bd08920a6c95f80b1247e229c0ba911b0892017418291ab22ef00bc04187cd157b4d6446648a782ea446c07e92bd001a08242e784e58bee4a7c01988d685374afc00b80b1247e18348ed817522360174a0a928081fb4afc00b80b1247e01cc8ed800d0bd6082417080fd25021edc193934c81fb00342f58209002e01cc3af836f157902c603a91b0802f005c91f860d01fa05d488d917700b202c494f803301021f343548017266e48fa101c601269d03f60ba911b016210f494f40b18406005c91f8175223645dc02c90bb217e02c48a480fd25724c7c26792bd09ca48a4018829b0102116c90388b28537175c018860100b21f3c3e693130d5221e40f988a711d250d416783ab05320a6c40ec849103a09e2272c20300a203f495c84cf0bee518a07ec0b12292080c27292bd28124ad48dc80fc89cb05d488d845d01fb514c00b923f02ea446c8bb87cd0d5203f495e88a724d903f63e69359016245241018017247e502495a91b9119902c61018051002e48fc8bb8175223603f495e8601237a4b042e980b12572117499c850b0c4902c607e92bd040601448de92c10ba6005c91f860102ea446c8bb8099099e518c21285f708ce48a4058881309c902c60ba911b005a1f6c98980b1278607cc0c8928105c205dc093484b8b7a4cc2272c89524d903f6101931f257205d488d8447002e48fc30685e922ee026401680510216077c02c90bb217e109c23393390f9e1f343ed87b90d524d6405980b10422453c8d7843307620a6414d82d109ca03f44255347805e114c9e95337a77649b28fac2eb03dd080e10191aa91bf17dca2442fb8dae4ad2101d26d22ee005c91f8175223600bc02c807d0f9a1aa430693ba802f05d488d917700b2080ca3092bd11be4a049f9875b2582005c8d591f5054f17841789472802f518495e88df250208e410192bf0c2e067c9148017270d067e02793e8802f518495e88df25024fcc0ba911b22ee016400b880d277a4d1c0404017a8c24af446f92810eb64b042f093f324da4d543b391490092518495e88df250208e400b820324da4afc86090bd15820af41608aad15660aac153819f08060bec1cf48df802e518495e8175223645dc9368059269648a401893e10f9e4bbc98993c325824d74a1f929f05c20bac2f191ab0ece4cdc46f9148a697518495e8203113d2af68ed92b909f613a455e4017a8c24af4101917724da005c94f934b250247d49aec5e9287e0bac17691ab258213549ae534b8bd24afc30b82390c71005ea3092bd040605d488d917700b24afc01980172582177c9a59281280648a403e87cf25de4c4c0f982f1235605dc95c845327b9500e11c86170bd60da41b78869001a08229a5c175223600cc9f087cf26264f0c8fac89f2451005ea3092bd040645dc936875b25024d2c11a9229287e05d488d803322ee0164936820328c24af4a3b807f0f9e4bbc989934b046a48a42f1841908ce1d6c940876722924d5413082eb235647d4024801728b94d2e95f86170bce18e28fad461257a430485e91f50bc6500a8fac2e102ea446c019917700b2518495e947700fe1f3c98992ef218242f420d84190972119c9a592b927a646ac02491f524524d54130819f286e04aa9a5d461269551de0ba911b08a61d6495c533782ea446c01984b909a24cdc20d543f82ea446c0188059287d508e0249422a8b35164042520f8b9e17dc2fa920f253d51d603b833510d151ce0f99471901a51be9de807ca8db013c2fa8311041151aea2c8080a8d30134212546781024ef445886cd262d51860ba911b24da1124a299459a77a22c496bc6cd0c51080e0ba911b0d5a080ca2c92d6a8b7175c3b353fd8bee014c21552d78c6e4af2101c6ad22ee49b495f945b257a1b5c95a8203250221b48ed8175223601640ba911b08864fcc04087cd26b24b5c217420382ea446c95f861700b20ff49fe8017001a110c04287cf0f9a1f443e9931326b24dbc42688c908620b24165849b0b460a34130846704520c7c1a882e1040648a43b382eb229246aca2ec19f01954ff60ba911b257e185c86090bd04560a341648833277a4f84015803127f9516e356817522365166224921da43a0212a2bc081243b4ef490e544f8bfe112401885d728895106323825ea7c705d488d843d270f4e1c31c5339805a016404052bfa7c64af495f944f28ae4ef44589441257e4f8c99c92bca8af5104a29c175010a446aa28c02d0101513e35c926ca893014ca315447805a17ec35b9445916a0202a20c17522364f8c22492bc822b04540f9543d88ce106290bc1750102446a344c049033e500434484b905c2485c20d5439860a048aa15c5f72815507e26a92b911824b021a9c5fb0d6e0d4aa04c5e928154f8e9f1817522365024a02c4432809502695f926d281204e491f5409a8124a7c95f860502ea446c9f190c1217a01d4a0f922900624da2a0fc05323e9504e02891bca817013440d5409a57e)) (q (ReplayFast.packedGroup 6 0x6341868f3f008a3bb422a87d50c4521862b683c310c152361838204a91702b40cd4365842e0d94126548986ee18dc0c0804f049d521e330866d0b99521620584f6a90717bc2f684d6a9030f242ba944925e21c0ca39485b907e216aa3fc6450a9551f60f481e7056151ee0a18147005151e61889440a8ef101c2048484a8e719ac32f85cca8c31c2c38d85cc86f715e42bd8e6a84fb0694a098488818f17cca099463018e069213bc27d06f609daa2ed285087a4412043c6d5010d514e2b7870f28930f243c452b98aea4ae294fc095253d50161d282bb280951062fa820aa87f1cdc31b8768a83f0fcc15cc7370b161e6215ac2b9071e0ad2a02c25304f1500e3388484a7e7085c1a353e98d364ed29f1c7f705654f862c393b587e64c22114c61904514e6e37b82f4a70f0ef4978535d8be2081a9a6c3b10aae1bdc3fc88e525794d2e13182f2a66f1bbc17d53318e220c52967c7390f314b062fa85f10f194afe12982bd04f14af632a855d0efd4ae61e492f0a56b1a6c9d0529f86ee18dc12752818e221e22936c5ed010d48fe33786630b9946de2b383c70b0e0fbc97887992612199c8db51db878e476a05bc0bd016e00a2914c53b0915489624392178bde518a907c3c7240f159c3c45203823e136a8fec83f0ffd476e2b391aaa37b185c11451b98d360fcc1598075056d46de30a812c91131fe444451b1895e13da41cc5611071170e2da85c286630a3c19851ab8ce64bc28bbc675018a0a1a429c76f0e4a0b3c4294839859e0ebc37b811305ea20e441b87c911c206743bf80a50c960a1a8a4c3950505446e25784d6a19f0e3c141485390a61e4a13dc2e904f5155e1d58557015a044c0ce50bf89b6135c85dc0512431170e2e1867e9127085c15848078bd608123f1c05f00d601a486747c180ba111c30688928d13178c3b344e58bd60d5e022820686a34f0c176835685cf016403e42afa71a095e4038084836b03fc0af8049236d05d601f93c325da4f7204fc1590d11005e00b8175223613948a487c1013e1f8c157926c813f027c8d587e30bc6178494f94132581027e3f187c109ca095c04f8175223642ec85f914906a24a0411c923f0c1a06d48bb82e7010145de1a892810fc6095c2f093b4836b027c12b8351250208e491f860d22921f042728175036a446a1a8d1490fc607b43e092bf002e139404f817522360bac04187d311920d441fe926c86a30d341a8831f061609128a4c01702ea501488d47e3802e05d488d940504ae027c914823f250205d488d8017046a48fc30687c109ca485c46c87cd051a1aa49ac87e28f83005c12b809f02ea446c0158031006600bc01693f324524a7c8d591492502079411a8407263e026c901923f25721f048ed90c180e64b3a85ec60d04211f8e3db914f08661f8c8ed4893a6ce10ca3f3d3750ecd1f8e18f864789c60c0a272c17500be446a12bc1752236017c12b42fb82020b7a12bc25724524af40ba911b05f600ac019802f253e46ac2fb864709ca518a323d2bd02ea446c313c4490fa91396267941e86ab51041cf430b80ea46d2181c1b100e6224c0ab42fb82ea446c95e8449242e4ef4458926d257a005c0ba911b089217fc07692b50d9e189a0dbc5d700621f3c3e693130d5221e40f988e90756094c0db4257a57a095c8a481752236017c224926d054700c49ba945a84af05d488d805f257a005c93680e723fa513a0dbc60100ba23a4a1a82cf07ae0a8c41487e2820f0fd42c78798813f041c04f9229036e4af412b92b524da0bec2f092c10eb61d6494092b907fa164c17fccc103ae335a17dd2bf24da005c058923f02ea446c02e8107013e48a401882af81021f3c989876701ca452212bd2bf0c1e1b5c31c85cf04ad0a6e2c38798836f027c91492bf002e02c491f81752236017414d92b5036e041c3658cd88537027c91485d704af041c0ba911b013e48a401892bf002e02c491f805d0102039c3e7926d22924c4c3b341b78d5a513a083c1752236112495e92bf0c1e05d488d844305f64f8a04fd2bf02ea446c04f844908864af495a860f0bd603f636b8638813f03f495f8017016248fc0ba911b013e4af42f581b7235600bc14d8107055e0c1c18192c105fe081c18582fd253e101c186825701360a1a185c175223600bc02e943a85ff05d488d802f00ba014c3f3929e855f0a6c0ba911b036e46ac017809f257a17ac95f8017016248fc02e820900a64a7c3ad939a836b020c3e69359235e4892083c29b02ea446c0db91ab005e027c95e85eb257e183c00b80b1247e03f40f2805d218242f4008820905f20c1c18192c1020e042425980830f9e4bbc17e9463253d041e013801f020e1bc42e68647073e0abc0da80e0853705d488d81b7235600bc95f8017016248fc30680fd05362364146830b003e0bfa185d2bf002e02c491f860d02ea446c02e81b7235600bc04187cd26b210cc27186a9229e0c7c14d80fd0362055a17ec4c106a906de04f92bd0bd64afc30780fd02ea446c00b80b1247e017402793e904120a6c17e830b01fe06dc3e691b1010506de07f92bf002e02c491f860d02ea446c02e90c1217a1aa49ac914f042210cc18f828d09c6055c0da81b7073e191c9db409f82ea446c04f91772356013ca368305258208242e984e4a2ef4afc00b80b1247e05d488d805d22ed) (q (ReplayFast.packedGroup 6 0x3b477854a98f6a07c440693bd060a528e01588c380be01f23dad49507120e6c14383050a162614a4885370a7e15242a288c300563cc477685dd26aa201435494a30f6a3cd402e93de8f6b18f43598f310bba00ac9aa9313115620140ee8013002a0e241cb94a91e8e184c11c8f3d0c0a1ed437285cd0bce18cc7a9831505da3472a54c5fb0892188aa51c38907360a1c0c7818b296231eaa4ac38907360a1c182850b130a5244a4a8f310bba011c359863d00564d5440488b726de1964a4e80eb29423caaa4ac5370a920c14023848d07120e6c143850b130a1acc31e9491292a17740f88809116e4dbc44b8659293a52840758f6ca9430a5c1635495808e3f84a49c46f1a1702446414985a922152429b8f4f1fde26146858f1f008e524a685cf4f005607c4404880d0fba342aa49c48d20e2523e2378c829a174ef468580ed05ce3df2685cf4f0a9214dc68549858bba3d3c01581f1101a4ef498a8985008e523c78f4d0b8916421c2368d0aa91f152429f85370a8a063c0c582e72819342e2a4853f0a6e15140c7818b1a16305c05980cf281b038498d49859e9e00ac2a48537091a41c42378419087a3c7c0498ad08a170c141c4839b050e15240c681890a6e15140c7830d009e123428590711e9e3ea4237826f173a320c0fc8d1702263524568851f09b122e6309822a8a1714dc2a4818f031a0c342468305008a00ac1c4839b050e1acc45c89851e7e3bb42ed850b1e6a08ac2fc8613291e3d1a4c2c26f130a11bc6a3498584de3c2c49c90010456184c8348449190124e614a8c7a91731acc0278045031e0634186802b03f224e413788b91e16261480089af852a181c02e82c726d608424c2c18f031a0c3411a90690bf611243ea8476917309bc0c4846f0bb6225c6858b9d1a2e22e414a9315083210740898f8d1dea08d422a8fa292731acc022818f031a0c340158f3f1dda176c2858f35046a3d1c2fd948e8a17063c0c582950c0e01741088819277a03841738f2a860b0e241cd82870a9206341c88537031e0c144c281e503da0c34a3394a900521234a06850b04de52547a78f3f1e6a524c15982951e8e0904776843d1359142e29b8549091a0e6c0c483911e9642cc836850b0566404414a89af015a24e2285c605007208cc11a8f1b214610f402f80810d72142c98b549b81da0ada4c8c0ed1ef52616182838907360a1c0c68391031e52aca5194911322261415b82b303ce00a420394a129223d2ca4d8fea930b52444c2818f031603840c6818f295e079c4cb8028a9630a5c0708f2aa92352c4a488f4aa94752ac182838907360a1c2a4818d072214dc0c7848d080e00a40f382b3295a52bc4c294b129463d2aa58c26b04de3faaa57d4af052e0a4c80a54af8a9214fc29b85451ec20a5498d54ad831e062c07054ab860a0e241cd82870a9206341c88537031e062c8198f39206e3f64a558271091a101c01481e705663fe44c2829d293303847b2430587120e6c1438549031a14dc0c7830520663ce4a548fd904e252aca4c848ca9573f64138818d031e26442379023080e00a42dc8426a9533ce4819838907360a1c2a4818d0a6e063c0f2830d28ce00a4246902308de284ca52c43b087a40bc1208f02a9473cd47958f31052609b44c25467831a063ca514305860a0e241cd828728ce15240c68537031e5034136826f1e6207941868029091a3cfca52949d1e86529e21b8a12a94b09bc0c7818d04da3cc41868f3f0a6e15242468f3507360e44a5382b11e5652941498655135d529e035860d01d63bb4019843d2759529679a839b07120e4429b82b11e560a4c97889baa75b063c0c580e1051a4eb2a51c20703ca16dc014540d87120e6c143940ca94303b4a4e4991831a063c4c8899300515276a4e846d08d23cfaa4ecf4308de4182a06c18d031e265ca065499880e50364ca8028860b0e241cd8287031a063c7a58305005207947f5826b13290c161c4839b050e519c8088f4b031e062c203906d0072183403583051fd609ac2f19355281a2012182d01100d61834203906d007216dc0c7818b040e082c18290a304823c6c21e80810f9a503635493bb042250347bd4305a02201ac306840720da10ec2ea8305293221d421854998c1a2064458931d24463dec0759084860b101c836843b0c3a404403580391e360934182830701023e9c85b87cf25de0bf2a33c18d031e079c01484070b6e52647a5906d007252747f58207046608d478d90a308aa017c2ff9466a93b09aca4dd49d2146101c83685e304d600e44ae823b1e3610f4a4d549d880e41b421d898ca93314dc2a48407091a525413685dd1326526479f803f293a3d1ca4fc6c30bfe10ec30f8878a93b14dc2a48407091a09b44c994991e7e11a4a4e8f42a93309b4203803708de11b4830949920d2527636b86c7133d526e02f87e6a93309b42ee86c30bfe21e4a4bd31311561882a4ac5b7080e5254137899308de3f841038233046a3c2c83484491319525679f8f310bb6081c11982351dda3d1c019845500be1b0ca22c5ff2889524e7a78f4b0ba20e241cd82871e7206341c8818f1e6a0acc14a898504da3cc41868f3f00d610ec4394985831a063c4c28983005152461368f30a77f063c0c6830d1e7e17ec0f3948f005216dc103843b0466188c77688b10066017c9df548f831e) (ReplayFast.packedGroup 6 0x12340578f39206611bc182802b07120e6c14382e71e063f6423785db03e2203498a843d08310b9e7ec80431f22117c17582e7203d117e1c4839708bd0b9e0bc8ad0815f0c141c4839b050e02bc173906d09963c6c022949101ea421421b8d3c8e4f03d484244cb815e0e241cd8287060a0b9c8368f4b0056132c7f5804f0f8e428c3938455031e062c02f85ff01024ef407093ad116240449e482ad21651c9e057838907360a1c18282e720da00ac7a584cb1fd6013c3e390a308aa17547bd9339277a22c42ff87268f8f41b421e906d1f4e142c3e792ef05fa42dc3ac8fa720da062429b8545212e136489184bd1a7e02b45ec450b80be0202265c689101a4ef402f843d01010b9e0158053008e0144a488feb1e363e9c17394a2895b016c03e42e79e961f3c989935528b647d42f090a320a21d6c85b40af860a0e241cd828709960b9c68580ae88bf2b4468b8179062502be057838907360a1c18284cb05ce142c1378f1308be12b423788c31e16177402881f1262622ac3e38f170d8617fc22286228f8f119c29b8545115e1f1c26d44ad85ce132c182838907360a1c28580af08be3c4c137802b095a230c0f888090fba52ac32ec099016512b62a48537081a10e42468d3a88bf3c4c137838907360a1c2a4853f0a6e122c787846d0b42164c6a540af87120e6c143830509960b9c285826f0a9214dc68580af09163c3c364846d08be230c78585dd1a7607c44048441116e3c5c32e88af099a1dec791445f84de11b421b8d3a815f0b9c1c4839b050e0c142658d0b1dd21404285826f005615240c181890a6e062c24880af081a176c237848d131e2e7460b859f01da352c778857d0aaa165404c889901661f643ee8867083a35243d984ad0a5a18fc22f40af87120e6c143830509960b9c685850b04de00ac4618f0b03da077402881f11a9203b47788099015d352603294aa815f3bd41c48397100a20243d987dd01f602bc77c810f021a059456a8ac9099a0c6a685c50b0a9214dc023848d01ea011c137949d1a15142e01585490a6e3bb402380450086123479f94911e6250ec7a3850b1d0e52743ac8f2d1e7e14dc2a28f4509b212f46a44e879e5a3cfc29b85450dae1d647a284d90d8e10e425e8e868a173cb47988f3f071214dc1cb85451ea60c6c26f850aa877176ca4f4d6f8bfe188a173c2e709960c14015838907360a1c29b93bf1e8e50ec21e8443088e3cfc7a18f4500a61b5ca4887590f1a35bc7a9543b80564efc7a3805f01021f3c9779313288a3cc42ee943aa88b00ac0c6818f061a013c79f8f2d0bb64d1c17e8f450eb23d4aa1dd49126aa3cc29e3c05f031e062c07082ad1e6a22d630693ac85cf132c182802b05ce017c45a93bf1eee52b414682ad201a183410893ad102610f4989906903e2014c7f453bf80be1b0c2e88449288922d602f802b116a4efc83480531fd251c40f853bf887a225a45ac6c30ba211242ff88b5267144b69bb93389f431b8c6a642e785ce0c142ee8767101a4ef4a514d6f8d8e1dec6b74d4f8886111c83e47c788ce22bc1c4853f07221b5c3ad874d0f8e10143cc86c71ade34d43d18d70991f0ff469a42e7899609bc182802b07120e6c1438549031a14dc0c782e7191e44b4186804f03f208fc2468d4f1f4211bc821900100ba01f43e686a9270a1d3483c4fa183122e7468b85370a8a3e840898d490eb213627d0cf990eb234ec2298fa09a9f14dc2a4848d071206242a2878d09be4efc68b8b9d1a9e35247d5c6f702263eaa9dfc46f293a410c83a8f990dae0bbc68e864f1a3d44b6137807b07120e6c14385370a8a09143ad878d1fe244b4233846f1fc21d7c02884db115d44b689686d706ee1b1c56d512d8a9214dc24593c69a3350ec20c4c8f84de132c1c4839b050e152429b8c8f0d8e323436b848b001211b46414c8f84de132c1c4839b050e15240c68537031e0c342f5848d1a3244b4a46878d1906323ca4e864f0dae3232896c26f291e410a68cc26f07120e441a68405159f0ff463f42e784de01ec265838907360a1c17380b101ee1b5c3638c8c85cf132c11a82e7130b063c0c582ad01c10b9e265826f00f60c140158f5f01ee026436b82e70f9e1f6c4c280b285cf00ac173498588ce12a42cf81d31fce1b1c2238b3c912f11bc89648338e0e0c5a3dac0e9056d142e26082f11a31132e1cd850b051a0c141c482870f6a00ac41986b309963bb402380451e7e524479885db058e4d54989882e89971acc13782c7105e132c989889703e2230e4618053008e3bf2461cf0b008a3f82419c5490a6e3d3c78f826f008e1234a4990708f6b142c1468305005620cca4887b50bba4d54404936f0d8e0b1a419c39b0722142c159830507120a1c2a4818d0a6e063c186848d009e063c0c6830d051a00ac02f88c30d662614567826f058e51bc4194acf887a3cfa4c2c6b3031e063418680810f9e1f44977936f058e09bc79f8f2d0bb64d1c17e8f451ea64efc3ac8f4691870a347a7907104de11bc6418235214e1b0c22a8ace8f6b00aca488fef0d660b1c41993bd1185142e28594950f6a3bf41c4839b050e0c144c286b32922063c0c594a30fa24dbca5094a8a96310f47f054a981c23d7a3dac5dd0f6a52541c4839b050e0c1428589850d6618f4a4881f1101222dc9b78659294211b4a548f0f2957))))) (q (q (q (ReplayFast.packedGroup 6 0xc24091491382d640bc057850b0fae35240c6818f080e244c0144d4988a2115c68fd023144e409a3ebc50b02d61f5a22fc45f08ba11447818cdf808e408a22fc6011a16189419ec8ab11624bbc9de833d08bd305e04287cf25de4f743a8903a9667016c22e8d0b0056014c0288fd91f223f8c3e793bd262622c40f982f1207633543a8903e90ef190498447d780563ed481785ff088a46bc034886f10ee4bbc3eb833d00fe3c0a19ec0470086408c19e8f908a1705ac817850b1666305c2248f02982f011c811844d01ea409a599c16b205e142c8158f390a9214dc60b8047008a010c07a90231fb23e44813848709e611ac43587c526a2407c0bf8b32982f05ac817850b1a1600ac8158f0300be020460b8cdf203d342e2ea85d72046014c7ec4cdf99be1d5c81f4cdfa77a22c466ac5fd0c4932a60ff8280982f4ef445887cf26262e7481185d5273d2e7602980511fb24d447c8450ba056142c0b58b9d015d2f660c6818902e204925ced02f144e408c2ea8f39007203d446b8f02944f17bc4eec47b084d142e0b5902f1e7202bc1cd818d0712063c813850b005207940f385b90b8e0a047ec8ff9006e175c30089dd144e110431188ab262607cc90b84cf099a3e44178903a944f05ac81786cb204d27768138f390a9214dc8118487089a03e435686828a17409c0b5902f1e72152429b84072046121c22684cb88d6284a0b5cf390a92063429b818f02d6132c01484072046142c813848708d6529a31dc98f0cfd142e79c818f031a05ac2658029080e408c01c85c50c0602bc2f2839b07121b6431d902b087227741408fd90d06178c233841910d61f5c07a850b1e0527762039023205600e421c8639113e09047fc8f0300d60d461a880828c771b6420390230b8a17941cd8389072214dc1cb86390eb21d4c3af8789207e407c3408281113e52947fc834306522772265c0af0bca0e6c1c4853703ca171c140863b2056132c36c8681131f1d643c444cb8c7640ac0b580af0bca3ce42a48537204e132c811848708d6289a265c1e51fb200dc1c48397263e3e44a3184cd20760c6c178896303ce3fe42658f03012a241a31dc16b015e18ec0f38ff903ca3f641c4839b0502171c2f2818d03120e4429b8397131e1b6434087890eb61d343878711203e0d0c81f812b06523e4417589bc931f07941c4839b0502171c2f285370c6e1a0c340935728c6230e38787888c7705ac30180af0bca25ac21f86390db2409a301c18d031e510a2d7c5e50c710d4622987cf0f9a4bbc9ac94211fca40ec3a6903e84af0acc070416b82d6408c01580af0bca0e6c1c4825720560d4436986410c1e16bc781804500860a047ec8f910d06178c25e8467083a21ac31c87c504864e3480f45af86a2183c05785e50026005432085cd04ae40ac0b5902308a6021402f84530f9e1f34977935928424fec81d86e9207d0d460b5902304ae40ac2d78f0308a640dc0158f39031214fc1c88351009e3f642f180850f9e4bbc989942108324d5481d80ad26121d3481f879117b90d460b5902304ae40ac2d78f0308a640dc79c839b072214dc2a28f9100aa136425e8cd5046a3fe415983508b5f095c815816b204602bc2f285370a8a010c7c884d9097a16bc36c86030c264cf2301d03707360e447fc82b301d63d9414e8091193916be0b5902304ae40ac0218f91097a151429b84d91e72409c9ab846b0122337a12bc16b20463ce41cd839104ae183c30990371ff20acc1a88f0301ea409c9ab846b086e0244668435180d6063c0c5843d2706526212bc16b204600ac0098015015e179479c83970a8a095c021804f1e063f640ee85e3118640dc1a890270db21d6431c87530ebe485481d903f203e18ec373860327861f142d74351889e4eca12bc0af118605ac81b8f9120460e2429f83910a6e0e5c2a287590ea61d7c81d84df261240fc80f831709821e441778dfa82d700ac0578f3907360e24029804700a20a047ec8f0304ae05ac24f902709963fe4461898f0eb218dc3af903b10d2407c18f8350931f40dc7c88fd9071214fc1c883970eb240ec18d875305e24c2481f86bb0f223812461c013002a17941cb85450f8f1b4c32092150c71132e306844326d1127e1c485370db211ec3ac87890d0905ae7c88f03031617e430986111ff240fc02e87291f6a0c14271849f02d64ec418f914f103221d421a449fa07e3fe47c88fd907120e441cb901f062609141a182eb065232a2182c18d07220e5c0c5814f02ae05ac1a14257808e3c0c015902b04ae184c3088ff9207e139c3e04257808e3c0c02885370a8a095c36c847b115e1a14173c70f09b5095e815902708b202143e8884d204e40ac00980150712062429f83910a6e164c2d08bdb1676350c0e880ad1c76127c3d386ad0d761eb474a90371d2650cc34e812d0f3102be18280af20663ce4173902304ae014c023802b099640bc7ec81f1101a4ef4781805f08920202265c0531e7201441c4839b050e3f6481982711f220e2429b83970eb21e3481d831b05e21dec68f4257808e3c0c8158447008e3c0c0298fd904ae07c2173c0af1e7240cc18285db08de0b9c1388fd9008a3c0c015843d083221ac3eb850a88bf021478142e78a6e1524206848d015e3ce4819846f060a0e241cd828705ce0114781843d1a750b9e29b8549081a) (ReplayFast.packedGroup 6 0x16444a8819277a335404042e78db2179429b854508f642ec2118685093e0b9a275c0871e3e3bb402d839b072213ac77f82b30c0e52b4778809900c632e2275c05b010e02bc2f286d91dda13ac34085bb1e3e18e411c8eed00b608d477e826b191d13ae7858f1f0bca0e6c1c885370a8a13ac3eb8eff05660a5468c823f291a067c7918ef509be130464e4d198db21f5c77f8cdf852a201e78383890722101435e83fd1b211f5e1c483970c2608d4403946710d21c440278361062d13ae78f86d919be1b6477e87d704d613ac647cf0707120e4420286bd191d13ae29f8545047244a4a3a875f1e4e3be427c8f1309d6322266fcefd04d63c7c1cd83911dfe0acc14a86bd1a211f5e77e85f90c263bfc14a806b0d12217c10843058eb61e22043c0af0c821b5418287d7010d3356223843d20c926161c48537131d24f6018802d1e61244e96786a08faf1794340860f071214fc1c885370d421e243a68798810f02bc182830902f2016c7a38f1720d200b40438fe90d12178c40693bd087a1f9c99c805d1eee261480640879e2e1b5432085f10fae021c2fc861700be403404087cd275a244a043ccd5010e01644c28f76810f17c404384670c821b5418490690a7e0e4404087cf25de10642ef90ab19be3e8c89190930d4224f43cc4cdf809e51e266ad00d00ba02043e680ed0c1a244e35488951eed117ea308788860b02bc0bc805b07360e24140891308be3d1c13086410daa17c43eb83052126063c0c6830d20d200b40f2839b0722335430a805f138a337c04087cf01da4bbc15893dd21561ba42e6896d04620ff48264cd5a12642bc394c05f26ce3f92182c02d00be33542fc86030c2a185c02790af201a3e8c39480811f8a1f34182935909c6076a66accd519bf017c0168081138a1f44146936f058533560c4818b07f20ff4826859f02fa07624e2c6d5286524f61c485370e9e42ac3c485df0cfe119c68c445f88be1d4c49e445f815e14fc30786d50c820e4422f493d8c1e016c0bc80af0c821b541c4839b050217c43eb818f031a0c340f285370a8a1d3426b878919aa00a449e92dd0c7124f60c681890256286451189c51f5624f266ac60f03ca0054a26491380b605e405786410daa0e241cd82810be21f5c78b860f03ca0e6c0c68391031e18e444f81f71dfe03b40148ef105620a4c4d647d7831e063418681e507120e441cb854512263c2c78b84390c1e18e444f8f13047e1d4c90a8eff1e0e0d0c20287d71e4d244e21e81e507120e441cb854520d2111c3078639113e419411f8753242a40048218343080a41e43ebc32907fa276a0bcc0af073606341c4818f02f2244c66a87d7061a0a041844cd582f233542208f0e99ab11240bc44ad895a3f02489c1790892244a60bc2f118f9244e489805b1dda3c7c77e86b90bf6175ca4b945a922705e40c6818f061a1f5e224833988763c2a0bcc33900b605e43eb802d00be51aa3ebc18f031a0c3479f803312d50c262f7830882f3016c3668913067205e405787d7005a17fc02f845101023f9c9de88b10c464c5c2e785d31fc23fc423d8b33899a108a489c05b06722ccc7a186cf12252cce5998338973b11447f04b33805a25ae2ff9368922706340c787d70bfe017c1868f3f00664f0498b47d79e62114602f944e8673016c2288f1f06723bb42658ef101da3c2c77685490a6e3c3c243846b1cf11c8e0768f0e8a1701ac43944cb81324562228c0af0c823bb419c8f0b007217540bc8f1300b60e2429b86cd08a23c3c36a85ff262e22ac45492ef26261aa420c945b08ce3bf42f8867f0f121d3c2ff853f07221e6435086a70c2e0a3477f806b0421117e3cc86a088a31b3419ec5d509e64bbc4558d6e86733bb402d818d031e0cf20bcc05b031a063c0bc83391dda3c2c19ec30d1dfa516c98988ab031e06341868efd0bae4e7a19cd45900b50c2623d808682f305e402d41db80be10ca0bcc5d5031a06242ff86250e4622ac45892ef26264ef40428eed1dea00e4344841b27ba3bf425c8f23009e0c44095416b8c824dea02dc0af1e7205ac817850b00b6407c0bc8f03005a117404287cf277a4bbc98988b103b6101c81185ff269d076e0ed90230baa4f74101934f19aa40ec7fc85f90bf640fc2f686e903ce506481b41db831a063c1868b9d1fb200a42eb81e70c4a18047fc417982d640bc285805b015e05e40ed81e503ce091c4b541db82d640bc285805b203e02bc0bc81db031a063c0148407204605ac817850b015e05e479c85490a6e03d4813822d890e132a0edc047008a010c8118fd924363e420bcc45119be352202dc33d02d640bc18480af0a1608b46a481631f6a06340c7817902de3c0c7c8805b01f6076c01484e91435076e79c8f03005a0e6c1c4818903ca076c0f382811ff2092424789350672256a19ecf3902d640bc18480af0a1608b46a481631f6a14041cd818d0712062429f818f290a00a40f281db03ce0a047ec8ff9006e019c0bc816f1e0609247c88085126a256c07d83398f9e029c3dc422d8612142c0b5902f08be3fe4116903f088a342c19e8cd4845b00ac1168f0308ba305c8118b3302c63ed2184c50b031a062c184814f029a0ce42a285010a7e13d2184c50b0fae244c280818d0a6e15140c7902306123e4426c84bd123e24740144309831a062429b8545024a)) (q (ReplayFast.packedGroup 6 0x38497788bd051a0a2c20c4a1187120e6c0f68281014e3bb402d826b00aa0c1477a818d031e351c4ca8997285e4d5a182c389073607b41408eed00b609ac01b817900aa01fc1c8818f0316042c1828f1f0d7e3214649825784ae03da182c389073607b4140805b015e05e402a807f0bca1904369860f27aa1a049ab8a11071214dc31c83050489105e2f28416814f110c05344178c821b4c4c28680814f016c02a817900fe029c02f818d031e105c798830d021a3cfc466c0810f9e4bbc0ff441780be02bc2f2805b07360e240f68031050202043e787cd0fa24bbc9ac884d27ae3cfc24d8f4f0c821b4c3408a11119a3cd2053c05b02f2015403f80af0a920e6c1c48537005a029c0f6863b0502105c24393d517374ecc8384417882e029c1c4839b03da0a046408d3b080e0e241cd81ed050206340c78b9b131600a25cdc389073607b4140805b00aa06240288421173634fc07b802d031e062c02f93b30fce02042d187cf262607bc07093ad02263e347d482172369029e02d805502f201fc057839b0712029c14087db80be00b42f293b301023fbc3e686410da64f549ac8bd6816341c40588f6c814f017c2a480550a6e063c0c6830d090e105c016805b02f201fc057808127661f3c3ed865d014e08d40f2818d031e33449ea81f7142600a2053c54900aa14dc05340b181624002668c549073614fc1c885370a8a063c0c582b32819126e35f849a882f02143e693590f9e016c135826100aa02bc0bc807f0bca4ecc20b8fef0c821b4c9ea8bd78d024d5c50888cd1fa9284620383890a6e201c9bd4417a7664bbc130802d0a92063429b818f061a121c9ea907103ff327420c40a7890e334203fc549031a062429b818f1e8e3c5c840802d0886017c66f807f04d63fa40f2830d090e41a45eb8a111426029c014804f1f4607fc3e7808083ff4bbc3dc810f082d01fe7a38f172102337c02f8443005a15240c681890a6e063c6848fe903ca0c34243906917ae34ec5098029009e07fc7d18ddf022601fc9b984169a13337c02f8443005a063c0c593b301021f9c85387cf0b461f6c32e8f77275a0384156900c99bf017c221802d031a063c2359069061a3fa43f38c9d8b464da231dc44f0c761a2264cc7030de12e3e0f38b8e99273bd411c8f0723ea20249b783fd05952e3e2f283970a8a19042e6875b0eaa1bc2599c08126ee4f7a4ddc0511f3924e602e942927bd201e38187888c774bb48ae408784d634ea02ac08707360e44a4d817900aa3c5c04390a71e8e016c31d81e7100e41a421e84cb01da3dda403c05b1e8e02bc0c6818f0316101c2f7830d08f600a402888071666424c22384cb01c23dda403cfa31fd2017c01682a7215518ee043817900aa429c3028f1700be016c7a3802d073606341c4818f201a0a541088819277a020421e9069061a0a047f4824904d624e202ac08700b602bc1cd83890722179436c8055050218ec78f88070c7208d411f8eff0566337a403cf1f031e0634186839b0722184c30886031dfe0acc027829513761d7c40349bb9dea3c9c785853f0a6e151478984f509b212f42738db08c770e241cd8055050202bc36c808700b60e4407682b713762e3c31d889f295e32625c7c05b01da0e6c0438391056e2e3c30994af1a12326a5c7c9bb00b603b41cd808707220adc0c7818d07120154140830d021a07940c485370a8a342411594af1a8a00a40ff804f09b235bc02e8b8f1926020464e87cd02261aa47d493e71eb135be79a901509963d826a2d4af12c1342604380ed1376016c1cd8391056e063c0c6838900aa0a040f281f7046a00a4a5789ac9377063c0c6838907360154140830d19aa021c02d80ed07120e6c02a8281015e1b6444f94af07220adc0c7818d061a17941cb875f0c7618e43088603068607fc20289a7192e324c1a78c94934f10f4821463b815e1b641c4839b00aa0a043af808700b603b444f94af07220adc0f2818d031e07dc0148985137610142cf89ab0f5e26da275c2b32959127e2f283890a6e18e42dd863a85cf3cfc7a2942127f63d4c3a68f56821b00b40198f3e80ab021c1cd839129360154a56808700b60b9ca57810c85cf0e241c88d6e821b02bc17384eb03a2043466a8ae6821b0e241c8875f0809015624f94ad010e02bc17384eb0db2124402d818d0312063c0c584a303b235146848cd50a0205940b88d9b1a0e26ac6c789a7183e2e944d480290aaa15f42ca83b10056015444d8c97113e07e43f887e31ae6066c0cc807d014e04349a24d9b9b360b046d64d9b9a221ec46874d45831a063ca5781e7113e37ec15d82bf133e366c6a24dfba95e079c6fd82bd1a5937ee0c6818f140e38f46cdc02919aa05c402a4d6f8c2608ac11c8404893f02bc36c83890a6e1a1424f87889a1334246cd82c11b09352686191571f0134663e8936f1a323d3c35e941a9a331f449b787cf262609ac34482c70d7a41c2647cf3d20863f7402f87d78bc61f9a305cf5720f21a247fa449f815e1b64342818f031a179434185c50b8e00a401585bb05ce021c1cd818907220e5c3ac874d0e221c3c3ad849f0fae015409380ed056e4c040ac8344893f02bc17384eb0db2021c02d839b07220acc07694af191e431480a8f7d0c16127a647cc8f0c0e127c02e8f690d7a4c0a647d0092002114c35e8d9a893f) (q (ReplayFast.packedGroup 6 0x341128309067b09ac9ae8efc86130c2478584391df213a4280853f0a8a13dc6a04225873603341c882b70daa190402a8225043201dc77c84e91dda015c00d800d003a0e2429b8261050217c4104833d08be19fa19ec46708f63c2c01c84390cba1f643ee935910ce4cb421943058a0214fc2a2805500ee13dc77c84e91b510b2602a8f030c1a3bb404c805719710a2e39b84f4845b50cc44b8f1a82f313a43e0416f831a0624017893d1e5a05bca1c40b18d722882053c3fd13ed021e2f7804713b9015602d80f500a9016e02a80af010e13ac30b80b100b6420411d87b510d1016e02a808703ce029c0589061031a063c116805b008a00a421d896c80b702c47a1805b010e13ac116861704560a3402a81e7014e418405786410a9214dc243839b0712151414083050012516c1458c831012010c9b78c8102f2103c3418c870bda137a116c055010e079c05380b120c217547a180af09d619042a48537090e016c1cd818d0712063c119828100121d9c98988ab012200a42db8683087617fc35693168163015404381e7014e016c25e80b1047608cc11690691fd211ac01c826b0bc64d5421b92ed083108b63678441067a3f842ff945b0bae187a058c7d708821f5c04384eb0c2e08ac14684bd0d1601540f380a7041a08b405885ff00ca0264a2f422d831e063404381e7059200a425e85490a6e0154053822c8593016c3eb86cf010e01540f380a7097a0e6c1c4804505020cf402282c919011f5e05780870a9214dc02a81e7014e121c275861710d21ed425e906908d6029c83487c3886e39e23dac6170c8214fc1c887c2897b021c2758617015e190429f83910f6a21a425e8f470f871b4c48944bd80b6021c3da805503ce029c79f818d031e113425e80450bfb285c01444bd83ce029c79f844d0d9e06340c784bd12e200a225ec1e7014e3cfc0218f2d0f8644a47ab85fd22a2130425e8f530eba3d123e1c0431e5a3cc41c483971e7a0c4c1758cac8f6b015404381e7014e3cfc02d823b046e08cc7a38f3d1e62024401f85d5089a06340c485ff244622ac9779313083607cc9a884b905c204ac79644eb8a920154043853703ce029c24387b509d60e241cd8233050202bc04887d689d70154043839b07221f0c022860309d51f0e02d8055010e1ed43e1839b07120a0464247d7831a063c01485b70b8a1b8434147c384c21f5c3e183048faf0114a3347c383ce029c1648cd3089a3d1c1358fe88f6b0154043839b072208ec30984eb8f6a08aa182cf4304d60022164c2c91e7d0ab67bb82932019095e3209410814f06340c78407008e00a2043c05500b60e6c0c68391031e0ab412b82b1010e3cd47958293193626c40488028810f0e441cd8257056215241568389060a0a04053805500b602bc29b84eb0fae121c3e1846b010e3f544188f5f0c1a0264149945e8faf0e441cd82b109d606340c78047142a00a2275c18d031e10dc3e180470c0600a42e384eb285a52bc4d847c39fc23db4800826b05263432275c389072e110421f92171fd2424c26684cf04d642ac7d1831b05e2261a24dc39b072213aa156c25705590b261358fe0855b17141c4839b060a0a0405785b70a9214dc20384870d061ab4053805b07220ac415689b3295e4f541644305814e015402d80af073606341c8818f03ca0c3402286030052095c15882ad136652bca1986ad0da60b26164900d1ec2400422080650f850b2630682931eda10dc07c8f76855b3cd479582931365095e0748054814f401402a80a71e86095c02d428b831a063c4ad895d0051095e306806b031e062c07091e31ee105e635682c70592098413583fd0012411c022823d28cd029e1cd839100ff03a4158405587360e440c7818b00aa0ab412b8055014e3c3c02f828b00b63d0c0bc807f073606341c4818f03ce0c14140800904d61f6c11c904710fe126c014840720c210f43eb449b80be126c028843d20c121fe8238f9d28e247d23edc00904d6079c0c6853f0a8a063c4ae80290fb621b489484ff1f82423c2768c888fb70024135805f07120e5c823849b1a9e1d64845831505da31f224dc26b01021f9c3e785e3262641848fa89ba860b016c02a817900fe029c787828b0c260ab4843860500be06340c7830d046a4184434843d01021f349ac81db09c60c1424d888f1f8246bc3a9907c893706341c883970316423c1a28729029e059483e430590da44a47e093c5211d0ab618280af0c82016c0bc805500fe1b4c30786a5014e3c3c02f828b07360e4415682b1116a4012156c0af0c82016c0bc805500fe1b4c30786a5055a03da182c055014e3c3c02d817900fe02bc1cd818d0712063c6a7843d082e4184186828083ef18349b440a783ee029c145c18d031e24f4186810c814f07dc053844300aa4da43028f4f278e03da053c05b02f2015403f80a708d60a2c18281f7088602bc74086d317350c16368805a851707dc02d805502f201fc057839b031a0e240c7830d0502063c0c6830d088634f413587da83ef029c02d839b031a0e240c78eed08d63c2c203830d05023bf41358995005201441828ef4814f02bc02d817900aa01fc2a4818d0a6e063c0538eed14223bf418684871e160a2c9ea86d303ca06340c786d1146200a40fb8ce2851710dc01c818f03163c7c35f86050996126c778887f10fa) (ReplayFast.packedGroup 6 0xe47a58189031e06dc78d844f00b2020409a87cf04c24bbc06580491f4e0abc9a382fd20a2425c3ae90b6836f0e6c1c48189031e010414180ca826b178c01f937526a902be09a80af202202a47bd903307360e4406682930562365a09ac13508863c6a09ac0391e96012c2208437214641b41209227018a13f2057c18d031e02bc09a8f1b00e20c3421b906c826b110c057c0af00ae01c478d8cd3046a428c2ff9388815f00e47a5804b03ca06340c785fc815300e40728f4a807302942d48f7b09d6177c0db846d1e3616a47bd8491014a083c85180af005a017404087cd26b21aa43e7820d03be152429b80a5091606240c580731f9200e4306914f086608fc09b813518162de405487b8841f11b478d802d00ba02043e792ef036e12442a48537014a122c279884120d906de2368f1b005a16a477581831fd6083c851845b0bae187c808805d288e020415181b68c3f16a47bd80a500ea02ba2efd01100ea0152107cfeb0bbe083c83644eb88da3c6c05284ea841f17a424885490a6e0294245820e8bbf11b478d802d0c7640ca236c5a91ef6029423645a98b52404406684910a9214dc052848b07360e240c48391050e40cc1588293174e367c0568d0c88d711ac3e145a98b523c6c0528071015d16a60668491014a01ec07b44eb8922152429b848b08b6113c851906d0bd2083e213800d015d04c614e860723e1034e0ef87df0d52083c06981310f6512f606e805488df160c0d7446d80da02ba22fd1df1fd50cf62e88622861301d40704305a04e421c9ef900485933f2c80a8179213508b629f83912611089609b87251fa1078e224902e83c321641ff408980aa06240c580f7011207620cac75d0f1102ce01693be807340447e49051210a18342219414800b00e40ca8637000a3bc478180b307120e6c14380ed1dda3c6c13785490a6e3c3c24586c908da35320cac055001a3c0c0028ef100ea00e41c4839b01660a1c78d8eed04de3bfc0398ef90a7e15140c58c07244e3bf40f888050d521edc8a78f07026e3224555817d09ed02ce781819501661af478f40b38072015400280b31de1065601c8055000a3bc403a8eff0c1a01cc77c8eed1e06015c006853f07220e5c2a281e304d6078477e823f1e0e0d0419382250da6065478984f709d238a2112ceff1e063c7c10ac2952605078e01c8055000a3bc403a8eff1e06015c0c98f1f0167183c0594195807205dc02a4193852a4e949ef41778bca006c00e83970a8a183c3e340b38da6190406e86a4807301540028ef100ea3bfc30680731df23bb4781801b1e2e00e414a8f1f01663c3c367844110f603e47938f0b0c2a05dc32088811e46174c9118abd115105de78b80b31e1e3c0c3678eed0a920e6c1c48537050e3c6c245826f08da3e82059c005295500e677880751dfe3c0c78b860d00e6015c00d800d0422204c40a86a925de4dbc45480391e36037405981770e461834911813909e6174c78f8f0b1e46190430a888082ef110419c8a271e1d02ce77c8eff0a7e0e441cb85451e4e0d2c27f84ed065a35f201cc26f0d860b1a002c0cd01ee00e410a8f03000a0a5c78f8617051a08947898eed01320154006839b07120e5c0bb8231046a3c5c05985f7144e518c9fb8287099e0c5c10540b39e1602cc19c822c82ef015403b8ef91dda3c0c02b800d0a920e6c1c48537072e0a0477e826b006e064c77a81771e0e093c98f8f0b0eb2105c79183151e361234176846f1a2d05de0c6818902ee08e40928f170972133c19c91ff1e15064e01b826b03ba03ec3d9880528b647d478b82391e0d00e67818eed07360e2401c82811dfa09ac6424039819a03dc10a8f03000a0a5c78f828d237a00e478b831f0c2e015403b8ef9044a3c4c776801d03c63c2c19c80b3112e3c6c32085f10d464dec3c786e50e861cb4793403980aa01dc006801d07360e249138305050d00160ca819300aa085410c82251e263bb40f18f0b007200120f1ceed1e060154006839b071206241cb8a2727ea4fdc1438f1b1dea3c8c13791df1dfa0c6c60b40059e063bb41128f1303260e6c0668391056e065400280b30353167c25440b39e161b5436b8f1b1e2e0ce444b40059e1601547818eed044a3c4c10a80771df2064c10c8221073603341c882b7032a015c0028099001a152429b8467094a123405981e10cba1f643d985a903ba10640d48efc83c3098419e40b390c6219c3d987dd03ba02cc77e826126b900162cf809900ae00340c4800501f63bd45ec93f502e2134425c8f0b1e46177c16488630fbe034c0988ab08353227c19c8f16832b033407b4193819a03dc2488055042a01dc77c82251e263bb404c8ee900ae167c57581711dea03ec01a87bb030606240c581e103c624dc4da8951032606542be85950352212444c42c99e16106c20e833908ce3c5c36b84a8842b08947898eed01320334781805500ae062c77f807902ca0a4c306821501ae0c7c3f0815110e24db2112c0cd01ee01541648eff00ee3be427485010a7e151427b8eed1e060e6c1c48225051a0a5c78f8309050e3c6c1378d528613185c4e243058c82185c1c883970bca2e3c9bd87330689089602a82c91dfe01dc77c85010a7e151427b8305043208942748eed1e060e6c1c482871e3609bc6444225873603341c882b700aa086403b8eed1e06)))) (q (q (ReplayFast.packedGroup 6 0x34c02c835320d200cc01b8189031e017c09a8fe904fe012c0658467119904d602f835320d204d40248fa30bc6017c0198081055e1f3c82692ef05fa4f4c855875d212504d61a990690bc600cc0c4818f010204d43e7826125de50f406540d78d9e4872069c059006e035c32080d312d600040158033006200bc2ff840d0d9e11ac2408b9d1f3209fca3c907527ca1762235c189031e032c13f86c11fc1103603d80370312063c23580cb04fe13845138fe086a71b0401b40d3806e06240c7805f0bfe078c04087cf277a4bbc98988b106a610340658d0b0c461ab4069440d88ce11fc240902726a6408a1a9c03704c209fc43c8fd883c706240c7840c81af016406b81e306a625aa235c47f090241821a9c1e7006e06340c4818f000200ac0018033006200bc23586b922b210bc03a8029080e2e747cc827f28f2032c83a847f0ba60d4c830446b8312063c838846b1fdd10be0c4818f1eda11ac7af41e380b200dc0c4818f03c61036015846c81af016401b8189031e035c02e8601081a40dc4678f65085e4da4236c0330062408c7ec846b8902114613f80ca885f0174006802b2759103606b8059081a152429f85370a8a4474072931a881b180402e82950d724f7c43988150b4a22fc34840d780b201ec01b8189031e3fe480a805f0d7211447ea85f1026609fc025824d0416032c183847f203240142e9835280b300dc02a80d700ea0164217840d1e6a4ecc80a440d80aa035c03a8059006e10bc206807300ae1804235802d1e723cbc2368f4f0a1650542e98f3d0ea23d4a235c60126d1103602a8057205e3d1c80690a7005a2cca02cc0d701da01620b7c28d042101660b780370c82015406b807300ea11ac25e840d201a3f1443d8059215d103606b816f08d612f401b864100b2015406b807300ea015c006846d081a00b404087cd26b2132c36790051f8221ec84744cb9f6a4f1481f446b88861124840440d806e11b4016846b081a40347e2887b215d11b67a38f2f1e6a3d5c224887a82df015406b807300ea015c006846d005a3d1c7978f35089217fca0a816f1e7911b602a80d700ea00dc006846d081a07dc806446d8d5a015402b846b8892515a22fc3890a6e1166096853f07221e6206bc05500ae035c2ff844927110a8e2ea841881af015402b800d006e40bc7a38f77005a103404087cd0d52035c7e28077201a183444a40d7806e40bc7bb8f4700aa003420684cb214e01ec09780790c2e035c14682a32865035e01b800d081a015c01680810f9a1f7c04c80d6885f01540068449081b10342219080881b112421e8a2720d10c367af91571fdd078e0f1902f206e17ec9b442a788f62102151c6d501ed0a2680282931ee1083e6b78ff88267012c09941b7a9623bf2099c5f104fe081a08ac0e300a9036614e93411845034e1c485370d0a1a0c2f68788815f06340c785c50b8e00a202dc0f501de016a054c53f025e151427f839107360ac47b28ff9206e40fc14e84ed1b51016630a86a48073152429b8487204e3ce42359022806f00e48428059001a02bc83680a9006e3dec03680731e363f2422484472146425ca0485e9263e4fdc7a594631f4e42dc069802d097203ec7f585e105e2045201bc0d9202202a4057906d00b2003401c908507360e241c88397019a00dc7e4806f1e36112422390a3212e502498f93f71f4e42dc0698feb05120c6c178903305620a4ca488d0481a74c7ca04839b0712034c14391de81a70e6c1c48397047e0a1c18b88f0806f02bc8368059001a00e484280d3006e3c6c018802d1fd63d2c2fb881a806f034c057906d00b2003401c908507360e2404580f11e960a1c01b845e81a704cc06c9011015e41b402c8057001a00e4842808b1e3606dc7a5809920660a4c069940e836f502440d85f7049104ce06680d9202202bc8368059001a00e4842839b07120e4481982b1052603cc14391df292231ea06cc0a9015e41b402c8057001a00e484280711e36112422390a3212e50242f48613263e4fdc7a584271f4e42dc01680d9094a18e206cc235054e3faa054c0af20da01640068039210a0e6c1c4818b01523c6c06c807500ee3dec7e480f320660a1c7a5802d267202643e787cd26b206dc10c81331842305415d8c4503a22a620dbcc8123be5242099c05702661ee42d59368826704cc21740d9807242144c8901101523c6c3068039210a03cc8198f4b225a2252057c05901b201c478d8033206601d47bd80af00ae003401c908507360e240c4818f01021f3c3e692ef26264d648ab90b3036e168c2ff84192146119c36b889f1fd60a0c9aa80cb292106de02c80d900ea3dec05780711e3600cc02b80810f9a4d648ab90b3277a22c403b8fc9081a00e484285490a6e46bc84b859f036e12a4079848c836f00e484286ad0dae4c5c85140d9a06602bc02c8057202202a478d80330c1a036401c9085025e03b403c40d99f9201cc7bd93ab112902be054843d1e3502a601c872680b300e484280f300a900e602c803901de3d2a02ccf1b041e02a47bd8059015e3fac01880391e9606dc026845b08b2428c84b85e901b2518c7d384cd054e42da107c0af1fd600c481980a91ef6016404087d1109a063c01c8f4b036e01340c4839b07120a0c0658467230d06de0578feb20da178c01f84910a6e152424280a91ef6) (ReplayFast.packedGroup 6 0x15413f875f00f703bc1224059807200dc2f28003073614fc1c883970a8a0acc046807b001a015c02c806d00de52bc04585af0c221d7c3ce834309fe02f202cc003006e06240c780051e3e3bfc36093df1e160164409847f2626032c130827f1dfa02a601f85e326a901ee00180370bca00e404680550d8201ec02082af00b101ee01b80550d8200e42f28003015e261433f847f00f502361cd839105660e5c2a28f03206e3fe40468055093601047b280af0c060a7431c89b113664852046d03700da3d9414e8089993602345754039800600dc1cd853f07220e5c2a286d3261200e430986110c5a0acc0448055000a01b403784ff069602f4a5780a91f6902f60c58c09194e327c1128c94811300e430980370da61b6400186c1011100e601b86d30db2000c01c80550d8202f403dc49b00f6409c81b8ff920463d940358437119d01ee03d8054819306340c7895f12c200a205ec0c9017a3c0a064c05507360e44071823b056e08aa05ec38907223c3c785843719a608e4783840507fa38d201cc0370da61b64001839b072200e4360808900e201d47818f0f1e3e3c2c77882b7086e0a5c6cb408980f603bc781407b81de01667878f1f1e163bfc21b8138807300dc36983910a7e4c2436c8003000a01b40388059007252bc1c88071073601b4158806f0116329c3a9875f03160e441cd82b118120e241cb8341080a022464a8519044a327a02cc01b001a00741cb854527a24864a4387530de1000e01b818d031e01ec02c80bd000603240f3810d0db204d420386c1005201d407b410d806e02f4001805903fe0324309820f021a05dc2f2807b113e18e44c28759047207dc02b8075035224f407b8a27036e269c03e87cf1a324c4c14b93c31f0106a6360813508fe06a20fbc055015e07da107c5e50c821b4c0f1898500aa07de33f86c108fe04d2064c03700b202f400181ff0bca01ec0fb86d30c1e078c20b8639019201520fbc037017a000c0ff820f02ee043414a81f6841f10f42219001144e40120ffccd5144e353a0fbc0370006016403d81f7026a1b0498f805500ae03dc039820f10324ef40ff802d005e3cb2107c443060907fe22184ac83ef000c01b8059017a05dc08686d907360e4415986bd1b59043621e844320e2289c843400382ee02f402c818d031207dc016802f000624f4796819f1e7a02143e988c9021a04ac1709406821b016400181f7005a00bc796810d263e3d1404287d3261600dc05e81ff1e8612e42884003806e016405e81f7006200cc00181770bca083c7f0840709020394217911d22b23f547f781e70c26190436986a1059219fa107c03700b202f40fb803302ee06240c7827f058e032c2409001223a03947b641ff806200cc0c4818f144e04347f0847f08a107de0ff81f700be02f402c8037041e0b1c07280810f9a4d64186805f01021f3c97780370312063c9b484590c0a0984065846709024f5c83842c7846a04ca107c20f26d107fe0fb803700b2179432086d303fe19fc062868083ff016430780370da619040fb805f02ee02f42f2839b03120e440c782e701021f3c97786a5051a0394158937b058e032c233847f03fe101c02f80810fa221348c39060858f017c01b81f701021f449b7817704c209fc16380f302ee01ec1a886d109c10d4602f80810f9e4c4c64e935485cf183c36986410b92172c20642c98c82117a107c6050c1a40520fbc05f01021f3402a805900f600dc0f181f701ee01d4039937926b21aa402f818b202a0b247e5860d229e4d6c2199055026e05f454c41f7806e016402a81e300be02043e686a902ee02f42f286d9144e03b40fb861300be02043e69359113e0c343e7931325de18e411c8c8f278635243ac874d05ce182c344872920c907de10794af2179078e00d801d0bca1904369860f0b9a1a8429f83910a4905de05e8059006e07dc22781e308da40dc1a8805502ee11aa1a8c03700b211b481b860f0da6190405e81f70a7e0e44360902306a240ac35087530f3111b601b81e3017a07dc9bc41778c22006c00e90270bca0e2429f83910a6e190436981770b9a40ac09685a10eaa1cbc2c984051dc1078e01681e31e7111ae81f860926d1113e01b8059017a289c811803303ee017c227847f00aa02041a887cd20564d640bb903722ae03b47b2444f806e02f40fb8059144e408c0d4902b06a300cc02f835083531b640d441f7887a110c68f40c98ebe09fc12240bd801a0154025804d0056016401b839b072207dc30980c9017a113c15b822b0472017c236849f097a020c23587cd26b20c3225ed071097e3db224fc00d00aa01240158fa9097e3d62236d055097e3da2235d37501a511663e787cd26264d6421885a30c0a4d547f7444f801a0d4e0728054817b003402a804d19aa04d436c847f130a02f434240c980b207dc309800d00aa00dc2f286410da603220fbc1f7001a015401b80590bca113c0068055009a400421e802b26f240520fbc00d00aa01341a98cd503ed0d4e106803700b20d4c0fb444f8c821b4c30780c9819219040098015081b0e2429b84590d4107de01581f6855f003402a804b055d0d4e00680550096013403d8135055f1b6423f849f0ebe091209ac43d08864182064c67f01921a02069c5e327190166069844901a6016401b86c120d2113c079908081a7)) (q (ReplayFast.packedGroup 6 0x11aa2d3c7010b4e1bf260bc3a504e913be34e84ee982b0e9413c42778c9609da605c317009e0c52604c5290f0d301e2c183e103591c761e1871d0ada1e32237c3e108dd2f66023848897af3c943bd8f1c973b17ac2f3831891af18ac46b4b9b94021e8c52f4b8f94061e8c5304b7983d2079c1594b65a48e47b41389130957b17c43404a9984360ad2515c7250f25088e16987150e0e088a50ac777284928462dd868093bb0f0c940479da5c615d40c492b90f3a190442249c58ae21e2c332879c84530fb411449bb945628b401449b587de4b3a4d8c3130bea0c5a4d3c3ed0685265640183808a530c542f8861e88e3130c29484709323091c12780712601261e0218124930b19f413c496b84a609ca4afc515259925762c681b892a31ce41a2493d8c6e1b8a49bc67d04e521fe3fc887e92270fa42024905830a1432478c6970f2d0c8e191884889b314bc26c48e98fea208413b48d78c321d8a467c4ab05cf1604173479d8ee2041c422858f0c2a1e72466c673219e101217cc771077e0be41418537060e1e3245fc42b27fa013414048b58b7e17143504897802a009c092486990d21d8a38dc3bf0e3619e43c348958ce61b72449c3b525a5188e25a87310e0e188a447c51b09f521fe472877e90f343ac3bd90e890ef0e54143487390761fba438c2d30e720d0a434c7210f25219e127824700e24e3a431c0712365175e1f985d6909b1ce408342298e7e05241a242278452089c03b84fa906304bc0d6481b87861d0a3f0c3a7074a2e823efc673053d1f6e38b811f06311f6630a874a8faf07d414245d78d3e1a742eb47d38e7205543c447c78e2210ba3e1c319062e17c41c688770d051f0638a81fb06311ed633a8284836f211434981b68f6719cc95c479da5b604b23a3c5a50c320aca3a1c6710f151cb631b86dc8e5307ac2fe472784aa0fcc34d81e30b4a186497347238a5e48a2376c16d06311b960b883188403080438a83188d2b18dc0fa82468d13063416a92d48d0b501433ec8210fe9048603b822a8233046409080288c772d9409b8aa28c470b5c378461f862a0c5c02782068c17295c52c85cc8c070b5c38393428bfb0b5401445fb8f5a33e22efc7150ec5175e1df92d525c60b5c2e645af8d361b82275c74709d5169615985a5056d16ae9719153073d168e1e885a28b5301d489445a580ea21a22d1c3cf1afd152609b81aa8a8b0e7c97182590b990be61df82f88a7f08041424525a5960ffa288c04d085513ce37685cc85f30a0c17c839e89df1a7c2e644eb8e861732272c259274d138634d86dc899704dc2c081ac897f047c26e44bd891e1b72111c5cd095a088c1a144ad8e661cf42e6449f83ea093a24dc2550505123e34a86990b9909f62b9827c8263018c098433d8c020cf2226c4470e5103e622680f8818f17cc06342c98af20b2202cc5e100b111fe22e848e88db018c9dd446b87620dc2157c51f055d0a7e1e1829e844b0ed4112445f80d642f217ec03d05f911661d992bc88a301a49e241778be205da04fc5f3013d113e02991de885f15d4a24441784821392206c05311e10e5e1f9869f04364b9a1b8c55f29150d462af945529150ce610b93968643161c1f78798861b159425085a0818f108c2b980c6860b1a6c42242e789de06b2164c50325b10b1e1f58892855f14bc29c82ad8e2e480a14fc7110f0d0a261df9149062908962b0819a841f19d414341ff8e6e1d920fbc67d0f15078e1f9869b0f2d077e39a944a836f0fd42c788450f321a5ca2541a987ea4c320d1c3cf0576094c1ff838106420a7a0bbc04b04fe082a0adc231225104d62f6816a822b00cc2ea88d6809301240d19437284502be02e88e8813f01448a5408980de03fc0ad815280b30bc40f9403988f619fa002c07301c1000e08a8089000602bc78780591de200e47898f03000a00dc21f911d1dfe0b1c77e809f0d823c2a04fcf131e1e10fc29f85450bc600fc66982391e0e486c77a809f1df213dc73e41158112000c0578f0f00b23bc401c8f131e06001401b8f170d9e115c03285ff0d8210c44828f0a815f022405740598006022402c410d86e20912044c08900da0452044c391073600e402d80710562022c044902b1eea4024046c29319350226044805b00e2022c03780f50a7e151401c84f707220e6c158843f011a3f042748c9e8113022402d40398006043400280f3021a000c01c8037000a1b0419c8f0b0baa17fc7818f0f244622ac4549359026a4c4c97785d5031200ac024804b08363bd477e935103e63c1c089817d14f904d609a805708610436086805a826b06340c78a150bf9043601c80f5021a0e44038839b00da0ac429f854900de006c00e80370a6e0e5c2a285ff026a3dc47b08f5b08821b3c09c887b26363e0c32086150d5603bc79580f91eda17bc9e893430b9904d601c80f5021a01c40378057011200dc21d844120c240147e085ef26be1b040ef931d099e3d0c40992111f39043681384410113022c66940398072000c78b902f07360e4402d807100da0ac41568088817b01ac46740af800603cc002408d8512409a02cc0e5000900e601b85e500060e2429f8391072e00e402c8613113e18e44c28759047608e43a983151e063c8c77e8f070f32101417683fd1bb237743cf8dda80b300e401b85e500b2183c0f184170c72) (q (ReplayFast.packedGroup 6 0x499a191c3e906450b263a9874d0eaa17ac31885e50bd218d47e884110b9e33e420e8ced0ea61d342f285e91fa218c431a87550bd6104466c8fc51fc6104c23387210f4234041f487390e6e32f467982c90dee32cc191c3b708090b2625585790aa61db42f285eb0b9e4adc84f922124fe1df44358809116e0c8c26388830a5a0b2431f82690cb10c8e08582eb173a32ca164c88b05920c94191486b8956034c0f980a9098e0b3c13488831116212419282c8883b336467c8fc51fc6119c25c8fe7256e488401f841d10d61f14054826d24cd3f9e3bd921f24fa00fc9e192ed08393f16284850719da3f14679441183ae3fa466c8cf90822141c67987370f423402208cfe91fce3f8c66c841119f21e8468083e91fd6195464683b908093fae1fc92b7243e49f49e182ed24153fa63d58ce49fcf338c3d58ce09fc74a543bd92909fc3443c3bd91129fa318d43a685e51fa13f6644685949fa33f046734fcb876e3dec2024fc9894615949f885a09f8b15ac88d4fc1877a1e1a7dac5630a264b327d5c893284e06b27d4c6710cf9347e33e81070cca347a7d3c3bd0e853e661f987969e5719949d348b9875a066203ac075117134de2248f9890e30d84438469586da1a52415c3a71a6d15261e38f2a80b30f642a4403b807601621cdc39b0006192c1c48286834720ac0d1421380d6084a429c3db10a51fb603587ec86a30ec41a84093812652227a2c3db1af1353e0c68d4e9e871cfc27a4ed19da2458c8ba829522d13b467a28f43245d378e1d8819a828305046f14d37876234da744ca1b1d1e140c7444a1b8a0e14247684a199f46286c2818a188fb70dbc3ed4fa38a0e14245234d2388d6348a639c57b0afa15e46394fa1a49a10f48714511890214427cec43b21d93e6621e92509f2310f49394f839ed23e0687b843b22193df6873843b21c13dee1c683830629040e08181249eef15d43c64d37876a34da16ac4b305a93dd625981569ee30b5c9614be1852a2f827b6c3a703353da6224843d251d3d96224843b21ed3d8646f84889ebf192c0014f5b84da09ac8a248b39082108c45985f306313d662f385eb06292f86303813a8e5315542a8854f17c110ae2b88484878319ac338842a82330f043948317062a079408c4f578ae612127a7c1e51e9d236e05f802885ab0b5446d43578be20d5a5f2c5530aaa15445f24f53871a234a2a2c3bf0a893d3e0f382449e974a8422491029e8f17bc21145118bde144249cc03312712e8e1d383a507522e8a3fdc7fb035936366c684cb1af139362a985511c9917f697185fd073d3d1614b829324793d0e14e92649e7f44dc13891f29e7b0aec5564f39990a3cd6a1384ca83570f740c381aa98471c1461149c587ea271233ec56d0cf923a6056865311d211aa1b8c0ad0ca60dc21c0c18502260e046424ef18806470a63ec42f24da4ae2475c5ed0d0511d62b684750f110a660898c7d190906ae964883b109206ac14c832e904f1a342c18187059e0f6c3b782bd1cfa094c47587fd104e1e4c77882a09e630b3c73e4f2f8bca17b43b1463b8c762c623fbc367042e1fdc16343558be2082a16cc01f05b20d52796ccbb19620d3c66447c186da1f023cec3f503121dcc1e4879c86770fd442682b902a50b7e19d82de90b70f3c42d44f3a5b613cc2a54f2b8cf23c9e38687869e470bb4175919a938b062c3b992e313890b7e08286ef05bd3c7e167833387b20cca78dc185030e2e22171c56d09ad09ce0c282e304e6067278bc1a528da0a02787c68b14570f6c5154f078e7e053a781c3bd1a830f8c6a04eff859e311277ec3bd11853be61d182f485d30ba41a34ef5869e3872778c32d03593bb6872844521cd3bae398873b247d3ba6147832e9d0f103c9374e7d84a60eac3de4e79875e1dfa71ec5b10be226422dec5bd27d50ba60b2876884eb207c3de82e904e938a639f85150ec938162658cf0900f0f1c4034525869e14922fdc5fb199137ee1b3834286630cc4424485b869e216a6efc3770c6e0932622c3ad188a32126edc0a108c934fe39b8d3e9b630d3c1ff4d9f859e14326cdc3e91a2d321e1d68c8525d6321a6bec67318421e1a6b7c2db06852de61f885c10b8e1a845bc4d4f8eea0b741cf4a2b8afe28aa6a6c7f1190907de1e381f69a934b7c6424d4783ca079c1234b9b9736296a6a2cb8f14b935061b18404918715b44614c458226311269fc51527b134f633887849a770f3c1ea8e2e9a3f077c685c5711a150dfe123837f0499320e3878c829a330f9468bc373080934361de87889a1719dc684c70d0f0934162b8878b0f12199433b918899bf0e141a24cb98e1e32e233ec70f0f0909ce17582e522be09ca171c3ab05c50dc695f867d06e1334e28f84d686730b1c1ca833899a351043b54cb98a3e1daa1c0c7ef0fe6212441b934a85c71fbc3fa884910420b8a1bfc04528810b8e1bf82e304e5098e1318380995b0b641cf4c9f850632760258c9b8bd60822649c2db191f1c144694c898e7e0504447485b90b62152643c11327351c4e389870509dd216e42d83fe990b0eb42ad81130331132e1ec84ca9907147c3b24c8180a6479a63ec7f3106e0bca199c1370b020ccc8fe81ac98f720dc3ff4c45a5d60bd2611c7130b9921fe2b083b510fe0892610c2870506012c98347018816101c26b46fda84e) (ReplayFast.packedGroup 6 0x32348358437135502f6818900f073a0e4c07482b11ef20a4c6bd407f848240c411e904f07fa0904119900f047a413c7e3832707260e741cc834101d20ac48188f7905260e2c2028d78807b00f412082030d5208cc807903126b21dcc035860d08be453c14493df08da0a3418f807f09c64fb4854403d84064d64354823d04660e4c1cc80bd007a0d0437f885f1f7a32bc2ec8fd2995f1dcc035845f05124f7c14684e327da3f3242fc6010eee1dcc033935b279a08449ef905720be0a3465546ff846600f410193591f6610c62ff8069086100f62ff8233047a080c05e86a9195e00f498e807f26b21aa49ef9435063e4c742a387750a7a14d43b985430dfe1d2c30a80e926351bfe271843280ff08f403f80e91ed501fe10186a9270a03a47c2403d995e08cc11e8203017a4d641c983990866138c37f807f068600f203fc777073a0e4c3b9861500fe1aaa37fc85f196500f611980891f1e08f47ff8203017a4b5c455938b25de4d6480e93fb201605a40a881690dfe400c2ea803d083612e40e185228dff237c9e884b92036174c37382ef0dfd32ce0748f62995f08cc074806b00ca3d8a46ac06b1ffd20b60359006817b1aa47fd9021017a41042ecc329229d02f635493590ee6117c8a78289051a0c7c27193ed207202f40748f66840708f4119824103ca22a441690311ff6408430085d9207a235482082030e9e40b2101c6010bb240f43bb8203204a18a49f78881206a185404390390d6e40a246ac6010bb240f431285d5204a4f4446a902c905b22a411e823304824b5c827900f105a0ca497d49ab81ea420a416c241046608f445492d703ca42c46578cb30c2a20b44d54cb3a01e04e485449ab8eee1dd42e6904f073a0e2c1c9840507fa01fc4d5482d848208f445492d7195e413c41685f1283a4292657c241216208cc80787770ee60a3414a90a9195718543554c8d8eee1dd40f284070bee173263fc4770bb242e25cbc6290d5a1a9a463d053010e412245bd099010e41fa285c85f1ec6142c7bf485fa6b21aa498e9157202d210e8358815887a3c623eec5d50ba641da37dc60d08da217c05446ed84da4d5232ec26d2255196e2f98fb48c6b0dac97e45d78baa10ec9cf45cf8c1e185c12445ad8c02189220cc43708d2176c2188001083106ae1e983a3059e0ffc0d588568b4f1dcc2eb44bb8786159c940441187d21e621adc46d0cba1f7440a432580d60a549ef936b05890b2602e8080851318349c041f1887249ba024c4bb0b9e17ac2f285e90092104414482c910864c4c19286c50d8e10e40f8924c864b10e4929920d087e1d9c94380f122810b2614484bb082217a42f282c9087210fc07a928685930a2425d8411009218d42f485e50bd61d543a687530d8a1b1c6598439249a47bc92b877b05da07c41ad880a83e347bc0f886ec85131d4c3a687550b9e17ac2f285e90c6a0b240248411097632345cb8809116e202c463843705120c942d685a7195d16b63638cb28b4f10dc17686c724b21dec2d386fb081e16b432d827101e244da144d21f24fa4adc951926305da0ff4655828918fe09ac0789146972f1d4c3a687550bd617942f48049191a10445cb921f24fa4adc01f93c2972f2e5c657c6c723e52e5e01f80a904da32cc9e19266897701242f485e50ea612ec5cb8c8da5221b1c9274b978ea6179420884bb172e10f48874b978ea6012425d8b970d8e43925cbc43d082112ee20884390e9a1d542e785eb0bd2012420885e5172e12ec22386c721c10d6e46385a70a0a0d6c64687a70e6e32d414f8d02991b32bc14f8cf48977111c879911921b643ec25d82ed007e169c9bf81f2972f338c5cb843921f52e5e2298c8d241a4a743d68031172e0d6c99281f299c7111c3bd843921fd32f620784c49967490421c9244967b125474346ed81e244ca208c2c90c6a330420880490c6a17943a68cdb0f0a159c3d88cd68823012416486350f5a3302024c6350c62336420887530e9a17ac31885e50bd218d41648049167a1bb47f18ccb19c633cc2828cbd15811bb6659874d0ea618c42f285e90c6a0b240248b3d199633b4376843d1fc11bb631a863115821d343aa85eb0dda1042676c50519e6338e39b8ce2996717ac3188635082232cc65ec7db19d932ce3188635158110463188635196618c431a8cd908223f125cbcb9705da1dec90644118ea61d342f484dd0eaa18c42f286350592012459e8ccb1a0233e465e834f08221dec93a8453158205b48794cf98c6a18c41648ccb0ea61d342f285e9009233e459e4d018c6a18c41648ccb0ea617a43a685e500922cf4680834f19f232f2680c5e90eaa1d346804fc58ea61d343aa86310bca17a431a82c900922cf46658ced0dee33e465e834f1a0349dc3a9874d0eaa179431885e90c6a012459e8439082133e639c8ce38f463402646d277172f1dec93a4411882249f2024d2b9053e19f42a487871a161e142b38cd9172e32cc6768c8d19c633e42848113015a103c8d18049227935266a483fe967b18c431a8cfe911710e48704883887243b2435c43921a91df621e92088cb316148d8463f8ac64cfc26b452d96922b6c0568a8688272d7c5b68509167910463bd927e859318d42f485e50c6217ac3aa874d0ea63f442088fc90c6a3f4420982c8883b031414244138f56074455f43258d8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c78880391e3905e6057803d02f23c342fb8f05013618043bb877104064fbc3148f1d0d5a1b3c33f847b1e21080e057803d02f23c340538f050136180410186210ba2174c78e8f25054e1d7478884571e29080e36786c31e220a9c78e41798bae026a057c09b014e02bc40986a925de22a410182c90eba05e2164c09b04061f7404d80af0d5222a4224939e842309fc55e42038136112405786a9115220649de80a704060844909903c8423029c04d80af10324ef435488a90892080c02e94510592026c053939f0c52174c367848102ba4232101c8d1085105e63ba8771060e17d438f84b9040605e481242038baa11549ed4179a0ce117446840af81361124057415d881a035e029839d0716080a057c09b014e035c19e815d02f202bc4684179806608420aec09b01ae11fc45893bd02f202be02e80a70136035c19e88b1277a22a49ac93df263a1804a1a831f015e0a347b784d1279a3efc039828909c60574040802f1f35134683987770ee632ac83d447f8fba16b219ec60100ba40942ea88c50c4908462ea87750ee20c1c2fa871f0972106c97485ac81af026c053823f01ae084464680af051a484c81e84290ea20cf430d44298bee1dd43b883070e3e13542668f9308fe40b2108c05d11524d6499040d780ba026c9ef82110852035c84444818bee1ddc3b8830703ea42e47aa84810d0d10a604d80af051a021419ec773277a22c45cb421181364c7402e93df042222c49de9451067a02bc14680a7073a0e2c3b986a70daa50ac143836d08190cf67bf80e71ea1084602e93df191a014c04d80a7047e0b241088615144e42d2164c6c30679084664680af051a1dcc5cb861a82f300cc164409b814e08fc807803d1e320e741c5836d01363f1c0bc881520d6014c20684432106080ea158a27050d05e61b6823f007a3c64101906b006621ec0bc90b10eae4252101c05d20623234206826110f6080c858409b814e0d9c1b68377047e00f478c809b1e3241ac019900f2062210c306842904223de4453846c84231834019805d0ee601cc16487cf0f9a4bbc354935904220a2414684e327da05748588fa51fca0bf484a875d215910a6807805d20622ccc854409ba01e01748188c8d081a098404d82038c2a42a409cc6bd0325026e8078c8d00a60174818839d0716186c04d8f49050e289c841844328a244743e68f7926b20a242718846813732342fc8053080e079413f80f300ba40c43b99083088644747bc8073013600a407f8fa5005e02043e686a90dc64ee410840bd8d66064a053c03d049a18bc0f285eb017a04e401e87770eea32342e680a7087a1dc43b986371442288c3cf8a24814f080c83d902507160e4c3a9840500fe029a101c203200502f605e8139007a079478c85eb0c5e32343bb87750b9a10a479484d10ea601fa268cf0507160e4c20280a688533c04101c39307321c8419483430ee627d43b889f10c6e1e7c4f641398272411464680bd0c5e413a09cc03d049a00f4784843d1ffe07942f590210406183c09c9056840740847ff8777073a1dd41c985cd04060acc82b82951359080e31b8773116902f601e861d04990226794843d20f5021e780843d200501fe03f8f15087a419a03fc439088e3c3201ec233047a00f403f8087040602241cc839306821dd429e87730a8617fc27b86ff0e96185405e84450882402c816909d116e134435c85d1279502f6222904a811310a464688df0852133c9e88441017a0e2c1cc83170c2a17fc1c9851f080a022445486a90bb240847ff905711aa4f7a2ecc4d11ff63e3c8ad901a89a301ac3db8fb927be3f32044d2d101121882214c5ff08763efc8019045204a447c35488a90e9e1f749684203810e01fc01e823d046614f42a185ff09fe1cf4101882d0bb210ec7df9003208a447c19384ed02f6167c40b84290a46213c7cd872b09a21b9c83b45d9887641ea101c53d0a8613fc46f93d10972133c101905f203a3f4c7d793a9218d080e1c58399062e17fc1c9834104063ffc7de8f9720b613c607d87ec840717fc1018fb31f1e406c19584ed05de3722101c32904063f3c7c485d305de1b9c465914e8407447c40b884f09da0ca43b884291c56372439586f51f59022635a9038810f01fc01e823d04661764044885f11be13c4267808681130e4c1cc82030686022439e808710bf03d4416c4410876418a043c5ff008a0e741c583990bee237c21393d109720c5c10580c5050e192c0438441212202f4463882d200e3e7c84683290dce50d417788ca8e7b17fc37f84450882402c816904b214222dc03593850ba21b0c9e542038406176237fc43b088a419a2ecc445088203d483f42038bfe1dd43b9843b0882080c646874b204a400c18f874f229e02f497942038e7a18542d88045073a0e2c1cc80890e9e0c5c1058261017a080c8129029010e502c14342038bfe1b3431088ad26de0b2c1fe8fff20ae23540c940bd8ba2174c3ee908d010e42e203fc03d047a08cc120839d07160e4c1cc904f201e40c4035860d00fe02f418f83292162080c2d88615056642a414a93df103221d49b680891f4a17643a78405215a0c5c1fe82ef1ae517661ce838b0a6a150c84a8439087e41ac84188df010e502c26d82870e2e1032101c7750ee632343a5906b09e210e484a40bd87260e6405e83430e7a) (ReplayFast.packedGroup 6 0x282a01ec773087a41cc81290450f220ff466740398c1e03f2015c02f000217ac003803d11be01fc3a9853d0a86015c2cf80630a4613fc1ce83930056013ca0082070072098431c889f0c1e021c159805d1e423c1435e8064805700bc003803d11be01fc02b838b0ebe00042f5875908ce1ddc3ba839903ca0c5c64d8205193a005401582610072173444f85f90c1e03b4043807d00bb0174036407d9dde3c141ad8ef280c700bc003803d11be01fc00085eb0ea61d643af80890eee1dd41c5839903ca05940b883171936081464e801504c200e42e6889f0bf2183c04387e300da3bdc77d84f11e49015e00085470a6a015a01ec0010a8e14d4031803d00af121c0998484807b00f40178001009e17ac10380c5000e018c01e802f0002013c64d811b0bd6081c130839d0a8e079401c8639113e16fc307808701da028c014805700da3c8409c8f0480db10f483981392049018e01e802f0002067ca368c8d263e18443b240398002151c29a8039089e121c36c848c807b00bc00380010a6a150c01e8c8122aa01fa01ec38b0a6a0e642a1871709b61d7c18b4039873a0e2c107402f805e001c4218f19088600e4841402f800e1104224843b007a3c32003c00701ea018c416806f00e201b400e80010eee1dd40f2807d082e17ac13085cd0c5600ba031c0f5000e00042278c8d108209841ce806d00e201bc1c59177005f0e4c1ce82b10ee61a9c01780631f663ee47e18f5d1f9a1afc1498dac80c714f41c9839d05621dcc35381b90732150c03190311ece3fec81c8611069613fc06c40638ee61a9c03190071ec6405c35f82971b59018e3b986a7011a3dcc7bf86bf052a36b2017c44120523dcc803802f2111001e022800100c616dc003820881031b6431c4007812e101c07a838b0732020441680070eb201f683584372105018e0008045012e0e742a3838b073201f4042809b0106018c640409b8002011404b8547073a01f4042817b0101021607880eb014501f600080450732150c0f2802900fa03d4041c001008a025c29a85430102320415688de8103020421c843720fd0206831843f20cd01f61a494310211019614a8ca280c74f44003403d9e2200e600080d7089d00be35c80630325001ea18817f062d00060408001046a08c400385f50ed5001e01e802f010208d4000823100fa07947848f050eee1dd41c58393080a0ff44fb932f0b99000603e8081046a00f40178f190bfe3c140418f0d0baa1fac0f287750eee001c01e8081005e08d478c807d01063c340008f1100723bec03280850b9a009c03b816501da054c779821722ae0c1c79040858c2e3c848ab808480cb17fc271843300ca02160768ef2807301f40408235007a00bc2188f18800f020411a803d005e3c640418f0d0baa01f42ff8f0504623c243ba838b07261dc43b985b10be217d40fe81fb1e3a3c9463f86c311564bbc17e8ef7007210cc27180071df61144794874b080a085c1fe8bd7060e1b747394007a5de0bf477b938b015e057c07f8f2902521b9c25c86f9082a106c3268007114900e62ff8069261e3bec25c815f272100060408235007a00bc78c85d500fa17fc78286cf263203e445588a91dde4bbc9ac8419000217c478e40018bfe1ddc3b893210832000478e82a304fe00e2041c07d010208d401e802f1e3217fc78287770eea101c2fb8c8d04064dec10d821d0c323c84794862911524d648ab84511de63bec323842c80fb020411a803d005e3c64118838b073210ec22084451e1a3c4478a808311bd00be0408231046a00f41c58399005e01f422384431086237c84a908301071334267831702b901f69b2802f010208d403e8c8d0c3242c43bb8775080e17dc9bd90a9043a086c2fc81db22ae11442718f7906063f1a03ec081046a00bc8188231209e017c835803300fa1f343e8935926de020c9e790a881071ddc3b986170d562194350403988ce1a1a017c0810eee1dd42ff8449005e101c2fb937b0c4e1ddc3b893ef0c521ab404180852676422401c90b4810b1ddc3b89035007240a2041c6cf0d6e40e2017c115089217fc9b281db09c6026c83b85f50102409422485ff00be029c7df80af20f63f9483380851e8202cc45893bd010600bc7cd8311036902ce3bb877108ee18a483786ad0421021622487750ee600b404293bf277a41bc458862926761ab483988b502d502be3ba87730c320cfc3a540a789d21144833874f20f5026e2249392810302bc04d803d1e02020408a90028103014c01e80af1e023fec04d805f0102401c36780d4810302bc053809b1ff600f478080b3201611246468081005a00bc79b8f8f08fa027c80d85d3118222a49ac8fe5203a1854076850a810302bc053809b1ff600f478080b32016112402f8c8d089a020480e93bd0c2a22c499d9016816717dc0bc900728160a9c79b80b3202505e63ae901b0ba611243ea9318815f026c053803d015e0db41098f0d02f211040ae8f1082f302bc01e809b02f222a43548f0500d64f7c790845f051a0c1c30a8f29279a3bec98e8ef3229e0c7c9ac86470511084e057803d014e3c1404d817911521aa498e8ef300d64f7c790845f051a0c1c30a8f29279a3bec039837726b222ac97785d508764fec1098f1501fe1d7477b82c91e490c1e3bb87730d550b2621d82fc84071ddc3b886ad0d9e)) (q (ReplayFast.packedGroup 6 0x16dc20380a7014600bc06980d701aa18e401c80810d5a04ec03f815d006225dc21e92912526177413686050c7a018c9aa8805101222f49b7868f0f520b1203fc0a3080e00bc06985b70b7e035409d80810072035c66a80a700fe007400a8209040e143c14f83bf087a101c91a9293052a25f44bb89610f5e18d44b440d5880e00bc069863701a9057606b802f080e1df209dc0d7005e101c075c43d249d035609d80d501d604ce0e889330f4a24aa07cc9d9129a044c45c40eb8b7e028c2e2819301f203541f48407005e026c04480eb0276335405180a700fe1714013801d002a008c4f681c10f56055c4f880f1077a3464486825f039206041cf80fd060204aa07cc08901aa009c00e831f0382055c0bc815d026e074447c40d5880e03ac09d802f19aa028c053807f02fe1ec43d5813301aa282c044819f02e606842c780f925b50686013801d02ae254c09b8178833f17142df85b7002a1ce4999815509521a944ee81f7042e082c122417f827616fc06b80a30922171450387a90f5e29a4532808901e2294c52585790a9e165444c92c902fe27b40c9c73926661a9407687f682ff132c49581bf12b103ae09d837301d604cc50387a914d104ce3d8813282e7276c3d889ec81d7101c01780d306ee0dcc3ad87550276041c0b9842f01d505e606b802f080e10f48e84173814e076209dc5b7080e00bc06985bf014e17142e4860b027605cc3ad837306ce0db450189e9139a1e9c3d68a6114ba0224078842f14a229240bc8755020d05e64a38f3912ad05ce06b802f080e10f4938413b805e10f4053840701ae493c1fe8a0301b3074449340d7888e00ba069c4471ed102ce14a806b027500be06b8779005e1ab405185b7002a101c05990f701a61b6436b8637053e443c87291110412176c31e90d9007e09b432b88bb0f8a1bb2059c0d701e2101c01780a3014e16dc00a840b01b205cc36c863701660a7c104875b0e9a21ac44184f50a5e4bc49c383c7087243ec870826d159d05ce203811b8872111487c40b3814e035c07880d9005e028c203840b0db218dc14f87851f8214bc27a80b30eaa220c796850912e503c6387813881af029c51e80d701e2046c0a0c7a11301046e08d83e901120504283815d83a2248a0a0c02f0146034c36c86d71fc21d343cb411b8f5e27ea078c97d01af101c01785bf0b6e007400a80d70a0e142431b80eb0ed6220c3b480f1149a29544978717028227544f8834f1416377c127930104160ee497e40f18c6e1ebc3d080f103a2093c08a893281af00bc31b80d28147028c06b41158b6e005404d8d9b076e082a078ca0f0e6e27fa075c37706e624bc3d7891081a7101c7c0402f814e00bc08a8a3c810f021c3d287a114c9021e53487ab14d900be07580d7014e101c01785b70b7e3d948868639010e1d6c877870f0e22046c25485b7004e00540fb820b21b2034c09490cd05d627443d287b113b203c44e140d38b6e00540fb820b21b2057486682eb01a6274440587b126e1057601380151121046e04385b701d6101c7b2910d0e221c3c3ad90ef005e029c0138015149227342078a2d03ee082c86c82eb219a04ac0e38128810f00bc21c811b02ba021c51b415d81ae029c2544139880e102c17141338f4a283a08dc0a7147a444c01784c1219a12e406b80a701fa045651f87ab148503f60138015085e04ac4ee80f98ae212a2078c3bd1b3503ae21c802f880e00bc87040d99f4629442828a48805f036420390f7088a43e405380eb0e9a4404273802f14a23e8c5298efd0f562952017c407220217142df840b09ea162c35090fd0d7a00ba075c40721ee029c0758509147903ae06c80eb03a2247a075c0d90b6e16fc20390f7088a43e431c80a30b8a009c00a840b1dfa021c26e84d70cfe068487d81d101e6048c86487d704de240206cc40721c216dc2df90f70146029c2e285c901b2182c50187ad058229744cd81f70951036620390e10b6e16fc87b844521f218e428380d50f620ff449583771105035650389ff0f4a283c044c58b0111029e203807f01aa028c21c84471e16029a06ac40700fe035406b80a78812102c05340d7880e035c87b84372205035e2218407087a4a0a06ac40719aa3c4a059c40b1e8502be2b29476814f16742cc854a8147111c2038439087e43d204dc3b91b3502361db86348113102c14540878ad61c02042c8870989020e2cd807d8ee6161c96d40758b0e0c32038d143001209ac92c406d8c82190c15b40658b6216ec3414063851a0a5c14a916d00ea48d202ec07102e5015e25784d92361001e69b8f7c8003001c00087710ee6336c66e87a10f460bfa01ed3a3199e33243d08ccc805f1e44534402b9d0a1a3474040078002001c01785eb0056210403f87530112017401c8057007a3c840328f1d00c61d6479240658eee1dc436c867e80c71e44031403d800e00ac420802f00fe017402b80010bd600e43a980890eee1dc421e90730f2200f483b80650cfe41bc031c6b100c5019635686d900c641ba01ec00700562104017807f00ba00042f580390ea602241c583930eba101401e40638ee21dcc3bd862b1dcd017602e8443087a418a02ecf11086e3c3202bc0070056210403f802f000217ac3af875903ca1dd43bb85cd0ea602241c583930ee200e40408405007a3c147848bd707fa) (q (ReplayFast.packedGroup 6 0x146c04442a390a2227210ac1150f5e24ba0b0c3f304290456151816112220454151816101ea0a9c47e41618a3e00bc0b042a3854607444fd42a3822a1644151802f03e2148a171c3f505710a8e4fb80f5054e25b208ac9fb03a227ec0e08027003a0fa415c814f054623f42df8637022a0dcc370869b13210b262c88522858b154c2a88a0b01b227e2161c57d12a90a9e1b98637022a093a151c3ef06c61ce466f8d408513074448a4243876e0fa41214241848228a213fc3b7048509861ae832284870dac20242418926285a101c5550aa224fa0b7cfb7132905b638b851f097d055e33892b88273218409184de82570f1c3398786823f0f1c8d540398072249a07ec8c30251036625280d58ae2035201cc15701fa009c00e80150046047c4e687c707861f7c43089470e86266c52480d90ab626ec501846b111200e208fc16f038e055c09c870f1492146c52884ab0a021bcc170816d128e047c095815d990a2224263413982ae0574524851f027105760ab842f128e0eb40b682e1023e04ac0cc87f3110e0364501803982ae03f40b68409080e287c01c85010a36294425584c5081e28b433884a50855055e4bb80fd02ae273406c8a0314ba05b4203863702ba287c493851b253e025452881f5000e266c15d89b706ca27a40e3894711261fbc5c792c9060a132c4ab41f185720fd40f8417982f23e44878415d8072287a0abc0fd02ae18dc49380d914062974203815d02f6001c50f41f1804e007420587490b161cdc0a684fe82af297406c8a0307521db407e816d080e18dc0f88157128e061444987ef171e0ff410181d9012a0ddc0ae8171143e05e48ce420390760c144268107136e27a439082cf066107c61e883d507a626dc530830512ad055e0e3892681fb03f44a381f10792072c50187c71186055a0f8c0fd128e296452e87ad03e1055e0e383c90aea29640b685c50b6e009c00e8015004604a40fe81a5137603044cd86830582194c8cb412b880e102c2af855b145a292428f92f681fb080c52c80d914061e9c53087ad14ba06440ab811f0e220f0c07e87d313d1047e0138015080e102c09581230e1e15b466940fd81b2280c52c87ad14ba055c07e8027003a0054203802310c227745248571137612a459e8a1e81fb2964013801d002a101c01183fd069e25dc49389cd012a1c4408f89dd0ae2287c07e89bb092a3e820abca5901b2280c3d38a610f5a29740ab824113d225dc1a789cd0e220f0c14f89dd063214bc2b881f50f85090606c8a0314b21eb452e87a714c2055c1fd89270b8a16fc4268739266605544da8957190627742bb86a51492273464287ef12ee4b2441893f282af03644938a0302da06fc4ab83d302ae27a439c874902aa26d48cf8c8314a227742bb8a4909da2734118c1ad284e32120abc95702da009c00e831f046245f40ab8165011108c6097813714a21cdc44742038b9216dc2df85c50c1603640c8897706ee05bc3ab823104062982118c0d90f4e280a10ec673270d085634d82b6842719cc24d421183260e34202420f87d20ae2102c1d1012d05b60b689268407041c0ec41fd8ae6030c0d241f18396280a0edc57501e607261e481a4836b0d748c241a18ae227720b6c1d102de042c203816502f605f40e381bf128e255c28d851f14a2287c5248113139a05b40d089e9026e472c21e90d083430b4c0cf8d4503271c441e1831682db280c2e285bf0b6e17240b68a5d0f5a0ff4305819312ed067e16983ef12a1064e203817f8c6e001a0b6c71107860c6418b82d313d225dc26581f50ffa266c3f8846b02da27720bcc4491f3905be0178a1e82db15c4516416183a227da0aec0a3005e1ebc50f413b87de21c206bc02f13ed035620484072805034e1208208815300bc51040a7831215a403e40a3805e074c48a40818ace481203fc07f146219544cf407f8c9e19444c940578b0a13da018c7a1141500be0518031005e10e4040402f806210e4018802f080e10fc02b823b246618340188407087e00bc02b924d047648cc120807f080e00e401780e901de45ac89d829308da09ac9b582c280af005400e802f012e00e4018840703a607440b0816d1406141c28489ff00ae27f201cc0a3006210e42038031005e029c01c8015003a11e401740a78102101c121803980720ff421f924c8103101c222843f250900e6203843f03e100c620380a3007225c431b8407005e25c40518039047600c491a806b2506090c069824100fe020405386d1140e02a43a69465252d02a620392951f960bb44e840a7880e00bc4b880a30072090c06983fd010100c620380a312e200bc01c824301a6090403f8081086e029c951803107fa08ec91b803f0152035415e845f1026205c98988c927864a9c3a692a906520d6206ac6fb01a902a6306806b0b8a16fc50380d701520c944cf8805254a026c354816f0d45035e2e285b704c209ac34186812286120c1de8f030f1227b43a68329255100c621b80a3014e4a8c0178971080e00e411d92370c1a01ac12180d301021ab436982150061029e051802f12e2101c01c823b086e48dc120807f0102029c06ac0e922e1034e938843724f1029e13686fa814703d40174081a4b210dc927407f880e462c004406384d6451a01cc039250610ec9504039888210dc9474031a54a10dc949402f8b7e) (ReplayFast.packedGroup 6 0xfc03f806b005e17142db8409080e121434083bd131d01ae035811480ff008c01f80ef0812101c24381f1091101ae0eb8039093228fa01fc02303ae00e40188fa7004e1b8431b80a6806715ec522402383ae00e412080310b7e16dc04180af00461b7c31c402386e6101c03f80af250e00cc004803f0bc6020c035823b220e497421e805f0fce008c8a2406b80fe02bc2039287006600242f18031256648e403580b124ba0a549ef881326261d9c8a280e3056a26ca058c245006700c403f80af256618142039287010608d420b925d2472441c14a843d00662362057c0830b8a16dc341863703ae00e404185c50b6e1a0c34381cb015e00bc2808203002a0ef410387591dfa1d7c7e5840507ce0b0c0e882c8815f18dc4b640838b8a16dc05780830d0502be03f8031080e4acc94392ab0876020c058925c80ff050406a864b006201fc36186ae80ff05cc0a080310c9601fc36d8117022a03540eb803907f216dc00a8407146203e40578009041608cc38e85ff1496103c94480b3246505ce0a080310c961b6c06a85b7002a081c00480af0d5e25e203fc141010601fa0a0c64b00621b7c32581d7007201fc7e08759060600bc0b940d58c9600c436d8031255a101c94280d524b5045e4c68a130ca6288206ac07f0c9616dc00a86b3146228844cf840f04da292c004871d041502be13686c3133d01f6138826b24b9008e0728015004601f407b408380621b8203ec1cb019500de0628486806300c401c81cd006200e40e98117006e020c0188039094202bc06a85650c96000c03e892f12661e8c48840838106045e0188330810727ec0418117028224cc3d1892e828300c401c80a30b2e166c01b801d002a008c3b891db25b6032c02a41178062074c01c4083806e00c401c8587094e028c041839100061e6432587530dc500c601b82a7004e045c01b8031028215ec14482a70f52244416283bd03963bf444b832505920dac10843258a0200bc48a42c98b2a226c3f8891f11ea321448442c58406072c16242a7828207443d489fa851305043d4803113f6074448b81410f5227ec2498288842b0dac3888fca836b15d4387817b825206920add27b087649ba0a0c037004e291207cc4070926496c21d924c81b30edc0da40a98f522912053c9810f4225f2018c037094a00c401b80d512fa00dc0138141006302a401b802701aa00c405385c50b7e1024203863706e6036401781150a0205ec07781c1090e15342b586ab05864bf42ca83b7113624bc3f887a101f2293a06cca230f422892054c037004e035401880a70b8a16fc204840701b215cc24380a90d55045e49787a1126502a61dd8d1901de04544b64031806229b43d78a0e80631ea401840a7806e009c05387a11489029e24880d5148500de45a80a9006e124445a80a70aca02bc7af807c814f00dc0538a17092a28a2053c1d3125500de164815b116a0a9c00a8409080e008c10a80a7064a00dc06584a3022d0c962b3832507124bc2164c2a7116a056c2e285b70d0207c404482c90b0e00e20f8c5c50b6e07c434140378ee6161c2cd85c50b6e1a04204840725b6123401b807f80fe29944d1865314690cc60eb803882b722d4054815b116a0a9c2cf859b00fa409c3638002864b159c03e415b916a02a445a82a70b8a16fc352859f04aa0fcc19280e50562161c00e80830712000c813864b03ae0a0c3cc8a0702b60ff482343258b0e1dcc00e80550b364b6a18fc3b106e10c1e1de84048607028c01c802f05fb022451242a78146085601c8089116907c62b8868082e71e9451040a98072022604480a9004e24ac3d8891081af1f1c0ec40a987d202a420283bd004e022449787ab125502a6044837311f9022601380d7011202a206bc1d101ad04e67ec8c8481af02243d880d68113071c09c81bf0a3e140404481d102fa059418181730f6227fa0b9c02703a20bf40df81f10a0215e409c82030112147c01381bf042a07440be8165060612642ca8899259205ec2e285bf099605cc4a189e307de1ce43cb82a70d4905ce28082030932165444d87f1004e16440b983ef0e72067c1a28385060e1f4c3ac84a902290c1e4a58c8513a90c0e101802714a6292c5108959129228c42bc84930b2a226444d92c90fe2132c64289ed033e2742180c3d905ff04dc46742fd94421ec44fb42c98ee64b6c1c883890f321d3c3c44215804e07443d587af140d04e60e381bf0272085424c8a16842b009c51f41398a3e04e428080890586165444d87f1042a291c4a28c85139207444ff87af0342295210ac5010a3e04e4161859511324b2401385c50b7e07c426582150d4a4e844f042158a02147c09c82c30b2a2264964889b0fe207c4265821512820a9e1b487390a02165444d87f111324b2428f82a712e605949f942a7990a271c1b4819f03a204bc96289fa842b147c49d89e3190a26fc0e889db0f5e06844f841f1804e25640e887b112a504e62aa854f1285045620380f1a8ba10ec22490f481b3102420386d70da63d5a013c027005e285a013c02701b207c41644027854e036410a8027002a101c205856d0e1e04e206cc11501b2147c07840d9854e25040448a19054e045406c8203142e28a451c8a370926103c2bc84ab0b2a226c3f8888508d6130c4cb86f30255045652187af02290a9e0e3891a8113)))) (q (q (ReplayFast.packedGroup 6 0x16e0c780c903d2006c0f5840300b5063e064818f040a26744d082ef0f562662102c41b0c6e081220dc1e703ca106a136c26d14c6194c519426d8caa194451742058026006c102405b80b60e7a0c7c47f08fa351c31b81d10899060e0c1827104de47ea0c1d12f04da44e2064c47b002607a400d81eb073e101402a818f014a060c0c4818b0026006c1b9836306d6253c49a897b12b603244b2896307621db4112825307ba367a23fc00325c611ec23e840308fe0254496447f812a351c31b82ef124a1eac494447b83ce079423d847d83a223ea23dc403048904360f381e5021911e60f3801b004a07ac0a789a702a506ae4e081ab13ad11de5048a050f3e28321bac37706ea259a23ac377012a3d3a22fc72506650e461678c8686831e8c3d68a668657129c2d042f18ac614742d042ef83a62462147c6371a8d08be2b3830d094219c491441e1869a26f400083bd064d0716387895e83571e9c4e74001862a000448340a38f7a0782000c2f10146243c00092e30ee61dc449887a312590006051890f079e23cc1d68185059e00040128013062a048c0f3801b038a24c41fa83f3029a23dc481822f123a230c496876d05de248409b84cb03561ff43de828f23810bbe2c58d3e845f079c0898f39231e45f4490832d0e6e467a0e2c0a3121e23cc1678001038a240c1f887a3125a230c48e8c450de6481c0ec41c58f1e028c14683f70146243c3d481c31249028e4798001004a004c18a812303ce10141f283e9120624c4051892d1dfa2474089918f11f63d3c8ca80e905264532051c7a103ae2492000c02500260c5409182f1003608bc0a6832707ce4b8c19581c500020bbc47d832908ea028a0e2c7710ee60714193432b8ee21dcc19380250026048c19581c593ae274c0e287a113950cae0f38f8f06523ebc000847511f50c9e483834f121d08be18a822f120e0094009812303ce079447d832722f645e419482ed230211d48bf432791f6079c0f283270656460c8c982ed08ea4642177c1e703d207ac0f2834f05d6243c7eb83e7073d08be18a81e703ca08bc193832b120e0bbc17588fb23d211d48f5422f862a079c0f2822f235a0bac483422f83ca0d0417782eb11f646ec23a822e86830c5448342f1802600940c48315024623ec1c88907004a006c0c58341029a079c0f2845f1ffa3f747dd8f95065a0bc482e905908eb1d346a3445f83ce079422f82eb1f620c9c7ea445f9f1a0c9c7c3439192160d061c8818b03ce006c01281eb06810c56009802503d6079418a83130e2e049222ec1eb03ca4cc44de445783121dc41e492e288ab161c9f444518f521e8c52d434186823c1c1a1444d9252194449644338e6a1cbc069867c88630d3c78f442d8cbe10b4984852f0a764bc41c38648885b0e0c1c792f10a661922215c16b26650d4e1a78efe82b30564772418f831a063c014835328f910a65aa849716850ade15b81350561106e123895a883305b442087da882f09747954415838e2c6a205c7350d3e3e62173c72105cd10263a28741016100be12a92f905624b840178280880f15d495c842f069223aa03fc5670b0a168433e870f1f6a01fc0288a2687f7161c2b38799067a4c220aec55b022605721ddcb61164e1e8c5b1439d8b0e1a9a1ccc32b064e48c21c9d1c9065246fa1b8c7890a5e14dc3cc92e302810d761ae837119961eac66643718f621ebc67f435d8bf633ea1adc3c306b31c446044349878e201c2a492f10cce02c219ec61525e2190405943218e720c82198c8c30cfa0e141c193430f2e1a5c06943258e724cd2181c6370dc10bf62c28810827b04f409f8038859315f43fd8594802b005486042c5802a347a08cc01502310b0e00a8544854f00542fe4289802a11d2120c015184508ee00a8eea844700546824211802a088a101c01509dd07c600a871283bf00542d341b7802a16aa0b9c015036d05ae00a84ea828300540ef4135802a05aa099c015026904b600a923e822f00542474115802a12f207cc0150959038e00a947a81ab0054a4040d3802a51ca05ec015290d02ee00a9460816f005405b40b9802a46da05ac01526f502ce00a812c816300542e64029802a00a2057c58b0e6e1e52054c04501a5029e02384248147028c82f40018002029c7ef8ff305de3e2a053d36305da0bc47cb40878002021c7ed8f3b04e240d2051c0011fee0bac7d740899cfa2162043c0010112021c7f6408984da09ac7a6408784de3cca041c26d017900ae0158d9680ff12bc28984d68073005405c88da8063005405d80b4805f00542f8816a804f00449d740238dd235ba00ac02300720224011803901520052011c91b0a42028a00ac01513f500762c38794802b01fc00e802303ae00e401385b7002a00bc10487df014d00be01183b9005e075c01c8027119a029a017c96d0062008c0eb8039004e00bc3af8895014d00ce0608280803b00742df802307723504019930100620dcc31b86e101ea0932019c0230772350401885bf07ca095468c85a48047020c0eb8039004601fc013803307f2129416281d1092202bc2ca889b0fe2021c48040af83a20c92043c46b122d020e0e581d111e901fe0eb80390112075c099803880d70ef468b403f87d21e5a011c03f004628840eb80390f4a0bf2011c023007e075c01c808900d615c4043406b8046) (ReplayFast.packedGroup 6 0x39412486370036016a019c96f000207a40f28032800725bc0f381e500060dcc03d400383d207943f48002804b0dbc1ad401b8036009404381d883930e8c0e4405b8b8e17042dc85cb00b6280452f87a70c150cee056868508d5021e19d81a880432e6c010808714190fb61de822287cf1b8432086e28657161419543998c6e01161268045048d018603080990f750e4e39982db06890e2e2ad8113098d0e062b6870f0cfa19ac32f87890ec20e1431588d301610df61e48f7686eb179c2f2878486bf00440068152868301141af4331831a02dc1cd432d8f521e845974221990212220cec10b033900be1f58255056208843b883c7005e02dc0c68cac805f0f1c3b883eb04aa0e6c995802e864f0dbc0c943198a3e4e841b487390d261a5c120876485fb10cc387833080fb01f489a421186c2084208dc447023504662b18118838b15b40e242378a260bf20cfc361033d017611b805c862b10545df40a98bd602a2187c66909c90b661d8838084eb0eac13a4273876209ca0d1c85d03450ab60c682d8853b0f1478b421187d60842147c57f10a509f61d1885a84db179471e42138a3e0ab2102c58b08121e620f5c2db0de1078606287b480670f1401941d583aa078450487ab05de28020f0c7ad0f620bbc52d41d58b8e17042dc85cb14c628143d782ef0c15073e28188ce83930f4c29284ca836b1c8421841ab8de60d4a0c1c34f059e3be20bac3c70425032e1a7835080b7016c50687a5140903261be8350813f0e9c2af8198802f12ac0ae400183ce0794000809f002e07340e3836d0eb6092407780cb124a0324001890e81970f24065414d85760ffa00bc003013e1bcc000836d06ee0d9c00b870f121e241c48588f306a6247200bc001000605341b6837705de0f2c0ec8925002e00820a6c375121d005e0c58016826315c469e412585760d4208cc5850a261682086c29d052e48b204fc00100060ddc487800300020bbc1bb809f03b210bc49280c98f5e24b204fc00106ee0bbc04f89250f5224c204fc37703ce006c01281e50676041c0d4875501d20922043c7a11411016e3d887a914cd00863d787a914d5005e3b983f525c5004e2ba81c88003351c31b8f4f0006079c0f4847501d2000400980c905620fc41f982ef03b210bc23b8451068229aa009cd471e9e18dc23a800101de03a407a85c70b72079c0f48013245644c49219165013204c492480170d021a0c2b8878907060ac412b401783ca491c5b286c51339004e6a38f4f0c6e11d400080e901ea000c2e385b903ce004c01281eb03ca005c3408683085e15c43c489dd070606d40918dfb0e721cfc0058f230355005e6a38f4f0c6e11d400080f501de000c0f38013003600940f2802100b61d4c47f8087036a046418c829f024a4c7c28a848908f209b408691c7002e13b44f240879a8e1d4c23a863703ce004c01281eb03ca37ec1a3838307da3dec1f784790f0e0bbc71481d9025207f40d5826d1e4647da02dcd471e9e18dc23a800101d203d4077800311fe351c7a785b90026016c27e94630ad6122c29d85a1010e497493185931475021e33e8d470c6e113202dcd470c6e3d3c0f581e50912016c0c1826d053e0bbc21781b503b22134114800b05da06aa02dd26b23ee494c92e9263089605d2000c0e901ea03bc00185c70b72079c00981e903ca1d643a6809f00020c543888717061e0e0c340946305621224064805b11fe09b48cb91f724a64974931844b2435016e0f2924516ca4904921844b1315000600d80550006171c2e081e703d6079417781d9020e2de406486a300b61dc400083830f060d0c04381b516ca053456f41b5864e242a0a6c7912495021e012801302460794924820503c100062e385c116f21a8c0128013024607a40f581e5073e0fb400089bd134a27ac4f9868d0409016e2e38b79000603242dc86810796016c00d805503d207ac0f28b65010e0c9c1cf83ed1215027e07480f501de000c0f381e9003600940f581cd0376027c1c182b1068603240a6810d1215027e0e780cb013e016a065c013004a06d204fc0030b8e16e42e5871f0d0215bc13e81a5013e09b449681d5019624a20eac1d51401073e00185c70b7207ac0f283130e22504c340827d00b6073c5008a0903ab1eac50241cf84da032c53187af14ad032e160925324ba498c3d887ad08963a4a064c0c9130626a416089b8819303244c482bf1339032615d82bd1409000e0e880c906d6032c001838307c60e2a086c10d039e0e4c8e141cf865a0e64915410da4960e648e440cb800603241f183e913e60b841c1836b08ba27bc3d089e703aa073c18a40c9821a000c1f4897f05de043406580c8821b032400183e905de04341478a5f0f56299a147c2ef0b8e17042dc85cb0f421e7c305410d86e60a3a064c00307ce03244a7810d11ed032600183e901921004086897e8803000c1f483e313e60e0c200838b83960002064c003019207441f28902821b025408640c980060f8c4ef8003079a0744483892d11fe3bf448e81cb019108168fc919905d649220c7c2cf04a62412064c2cf030e0eac3b7825310921fbc64281d111e5000e00180c906e60bbc3b8877312f625fc065c7a112e90326001838b0809016e4d089990f562672001c01303d2006c0f5802100b60ef422b839f00060154325878b0195)) (q (ReplayFast.packedGroup 6 0xa7c3ef827f06d60e34294461d968214245b144138b22104a30dcb41081e2d8a27bc4f709e916b660e846b17150a4e92f923b052645ca19ac3c70b59089e19a82268b4f1b242d3403f8b7600fa306c56f1dc10ebe1d183ae89d70f1c27543498fbe0d22228c73308a1068e1d281a280ff147403f421181720842305c3d107aa0f4c617460187a20f4c61545d79686175c2498b348bfb390c2498e348bf711ac69645f9878602c43c445db9cae125c72145d78bae2c942ed85eb8f5e2d5a2f3c04f06da1d8a2edc7b10bb617522f1c33b1809176e2ed82b90706230c2be8b550812106405c87290bc616545a785091669178e44d87f1169e2c046428a808bb716442ed8aa48bbb396c3d08e588bb7102405c81d88bb3348c5dc45d7964a0b8c2eac7a916b11746586857f16811736563846b14e9172e71f87a11c8117266ca87a51b21171e72587a51c9d013e31187150065012e956843b251100ae353925f249a496c21d802a8087082c027804b002501060208042866f20ac0cd42db85b600ca19ac337066a13ea2e2c63300651706320860f0da61a8a0bdc4fb09ea4ec4257817a8b7f14bc9f845b98616093227bd0d709ed16362c68ac08b5b1cc42d645b7993e0a1a229d259249a114c87145ad8e761d442d645938ed2164c3b545ad89a21e1a2d5c6af0b4e4aac35c92b28b4f1acc36192ac831b0634407459d8dc20f9c355459b963a1e8458f459995ee1e8457a459796821e8459f45938bea10ca2c7c7a5154916363d28ac4875f0ebc1d68bd28aff155428481388ae710241e280328adf15bc3d887a90f5e3b9a2b7c56f0f421e94739456f9cea1eac73b45538e22154c0c945698c5600ca2adc6e10dbe18ac071455398163b922a3c7150c621daa2a2c2590065150e268829e809301243b5453da2064a9494192371272496229acc4b186232145c145158aa615545e9428b8a2a12bc2c5828a8a4b15542a78bca8a2738dc5e28c851b991446023921886fb0f1c386837c87230d3c1c8450f9bce2f740898e8a82c7058c3b4414b8c8a376a0a2c14b028a00a2285c67b0cd200ca279c31b0ea20c4a278c3d507be3d1225bcb1f069e2c320bdc531096e05ea021c043002513be25a86f08253003c094801289d719cc97044e595521e8455344e1a5ea1e843d28b72822b04540f144df80320034094403f81f21a5c01f44dd8c1e0ad226cc67d1906199405e42b1878e230a03bc07705610d261e38673025615243818348885b1a6c21693e90a5e078c39a872f09ae02dc68444738a9203e2151c5510a12103c2ca82a308e5135e07c8f9889ab1524111880702821cd47cc40fd87921f1c07e44d18cf2199c01944cf899e1ec43d48edc899f399c3d28e6a872f0e5c34d83f30c6e13843cb872f01c5123e31b8377231a1dac2478768899b18643a544c58afa3182260c6370ec512fe3ba932a897b0f4c1e88c2689730ee46a044ad8ab21bdc73c433986ce0ce2254c7af1651126e3d08b6a891f0dfc30c82170e9512363d087af1cd5121673487a91dbd120e16782008903192c19d43998e6a0072100c7fd0ffe1ef441f8ee882a718dc25d821706ce091c1bf8399224219ac105410586de080203bc10500ee054a23fc61528660a7a23ec1f5253d11ee04a80f688f3162c257856d0ee21e14978871907060e24102947f2611060604a818088ef0f1c0fb84231e8e17cc3c3447582660d1a22ec5010ed107ae3b1863103d600ca22bc1e50ec618c4649803282ab1ce44da853908a205549d086970d2602dc684803288a30b6c64c444f8a36188c14f871106de02dc226c73b0ec910663b889dd053e0f0c38885310a5e19ac32f837101f20e3437887950d2e02da187c51f06de05b43ed87170bee1d943b580f9083218dc349830f089d112e33e8515063219ac32f84338e761cc401940cb8576032a215c0652865106e1e780ca878b1a4c216437d8cf21e320d2c3c50182069205dc58d017606e2063c3c9015e05cc05c8641042101461e48051018e106c009405180a2504c90b837c883714441be44098d2e02ba203c047242d100e25185a08803118401943fb8dbe1c0c06a43ed809a228a1c0c5630b4214e4387867d0c7e42ec26d43338e420cca101c3f304050d6e1e187110fa5028e1ea876f04a60e94051432b8a320caa1a4c25501aa1cb461043418cca00ca19ecd130f52341a03ecf5b00f90cc633986de846708cc1a0400180020fb218cc00107010bf600082fc805f000401742ef80020cc2102c00104090b16000831885130004215413d800204f2120c001081108ee000833c844700041a442118002101a101c00107f500c600080308073000401c4015800200520f8c001058907a600084f283cf000414441e5800209020eac001047505ce000822282d7000410841418002080a096c00103e1045e0008172822b00040b540f980020502071c00102590356000811681a7000408a40bd800203e205dc00101c502e600080d4816f000406940b3800202f2058c0010175021e00080b680f7000405c40678002220202dc001016500ce00080b080530004014402180ce4fe200dc4ab26c1000e5878acb05762b8a000c96f08ea25bc0f4800100b600cc00181e505020f1c17781e700f60924074801b004101ee4b7863703a9016e001803305de25bc0f381e501de) (q (ReplayFast.packedGroup 6 0x6f495c8203154a01940638af316ce043615d81c880ff00bc56d8b2d16922dd43b783d509762c240e68a870d0a14b42af87ef0fe2216403f8af304a60aec139814c80ff4b2425d8b0907aa1dbc0e18aa5180e11bc09780cd021a2b0403f8339163501fe25d8b0909960d3c1678b6705b201fc5af410d8abe0d44139834f04a22c6c1638ac0805f00bc0868acd16462b9418f81cd14f50436017810d15a22ba425d8aff0f4e2d341908b13069e053442b885925921fc40ad8a7f190a2d14461867d08561e6a0adc321162606f495c8a9b00ca031c2658b46821b2b4c01781cd15d60c7c54040c995da2b845718f3915dd02a653b8a7914de0724541402f964a00bc25d8aff03862a6c3d38b4d0642507c1f9829b162606d45a3402f839a12ec0e187a7005e0b045478ac915be0c84a0f83f315962b5c0da829a805f1e9c0e184bb005e2a3c5648adf0642507c043cacb03922b5a017c1c30976194c1d28087005e29bc190827b27320322043c3a50f4e12ec2b383d3010e0ffc1a680a906424f84a0f83f30d3a0a6c07c870d06ea1dac28e8127021a1ff43f8846b14ee0d3c53c410d874a0f4c1ff86c90da23c8c47440a98f4e2d62043c85710b24b243f8846b15160c84364402b810e00ac56040878db60f1c2b3802b165a12ec1be920f0e1e2c2497882230de62d7c333862f0dae32141a987f31636221c05e83670ed2140428c838b09562d9a015c02b168501ee12a82190556353c043402b839a00aa017ca970f4e2aa2015c6db00f6159c1e388c325e21e242f68423005e159c11180a90ace088c1e392f10f121bfc24a845301d200ac2e08613021a1bea015c567078e088c37f88c3097600ac2d08195024e14f40ad86cd07fa46a4025ca7b164e044c57d402b873a00ac35e804a8153167c07a80ed0d4e1bfc08d862f0c261bb437d868d1da210e492a402f8386159c11183c7118612ec97887890bda095445f84dd0dfe125422980e901de00bc1409349046602a415a823b0ed2056c28c81510a7a1b341fe92b123ae13b4594453d8d7610ec92d445388a61d64078445388a61af408d86130c1e14f421c92888dff2c843d38b4089bb0f1c2b387890de6167c07a80ed005e1bfc08d861309b9046e08d8f828dff2c445908b3714fa0d4c57e46fb95ca1e9c57b468d8d1a2d62376c6ed15591be600680e08d77493435d86cb24aa183c928407b8db607341e385670f121bcc03d84bb11862c0437acb2515022c541a98b4e8ddb0afc55946db96a6075c36d8b568dcf141446746db964a1eb45aa46d7839a2a1a368caf909962c12364ca790996507c54146c78e6e00722fcc1c3154d045642b814c813b4ae433587b30aea0f141e481890ee60fbc2fc811501391b0e318803288af2f1c3d88be286c7391c3d88eaa83f718c41b681fb10cd0bbe39c836327420fa434b869b0d26350422b838505dd17e61e285f9051316c434b82888d5f1f7c26046299b020cec69445fb878a047c095854908e614bc3574529835203b4371414d874a0f440a644bf97a21eac5e943b9a60a313a0cfd3a1027618a40cf425f9a5611ac5e241e78bf62f22094c3b9122502761448697055a079c05b84bf013a04a412f437185a60fbc39c93a106c2078c349869706e10dfe31b83670dc21b8c1f3866b017a1d8c381813306fd13061e18711053e0d84169866b0cbe14a405e84c08c4b3bf4388836b0c4a1ae631b85230ed51ade2468e688d6b200c4778a2a8d6330ac1608c0e822b0f1408a866b25e101de1fa807703511abe38187950d131a5c01943978d360e5c9d0872686e3115c177c52302410a9e1df87730e220a7c2a4866706e1036e3b983f30d1209541df81612372036c177808719520a9a355c66b0cbe02f2090c769068a0d0c31b862b02411a963f8889b0bfa1652351c7a91d9911e623c87b10f4a2cc223ccb750f522cb2232c2e30c190be62b6948308f1052e0a582f908c91a3e2bd8e5a842b0854a0f868f16b117462e88b628d1f1ea459282150c9a0f940358ab88d0b2b6c2358a868d0712d464c467f8cfe34e43d88d708cff1ea43d28d348cf31a6454c45d7856a03b437042f984ba0aca06ec0db01ba00a2149c2930f521ec463c4293989e1e946294175877a4bf41f28255025605d4275867305f2308411f829285f319cc17c4599892e319210ac5d7041e085457482150b322bdc3d28af28b33085457b857b0bae166419a8efd042a072c5738a7515c2193c5764599842a166232bc46b09263f6231fc76d1e610f7e24b8bec84f711ac0568984843b0ecc32a876d08d602b43f787f510fe2124410827a842b175c10a820f16b1085632b87a51692195c1ef876f0bae08540e08efd1e060cd410e8ad115362d145898aff04a6061c1d582cf10921fbc642863e842b1e8432b8b4a83eb07d410a46578f4a2d542eb81cb0bae1934781821d066a2a040c283df0ede2b4c129846b07621fbc4248b01059e2c5219ac7110c460a7c1b58625016e18dc39d8762843b0ef409586730fbe08741c78c21050e03cc49e421d825608742978531077a101419a875d09e919462498e828c9f124c2bf464d8f422d5a323c3df0ede3cc2322cbe51dfa1ca231fc1cb14fd18ce2bd8c688a7f19bc29f429381e61b8a086c293021a459c14a91608c53185c090462781da3b42312c3bd0e22) (ReplayFast.packedGroup 6 0xda428f812d0ec9027e04f8ec50f5a3b1a04fce5500060b1c7648ec505a20e9c00181bf013e0ac463582f9186e32143f8885905d20be461b8c2904460f4415f8db1187d0be61e3829f054e1c441b78667071a0c5c23981710ec9027e1688003013e0ba61f984d50a5e4ed43cc869d08e5027e15883d304460ba415c87370a360e341d38dab1c3a3ad415f809f0fe221641ff834d069e1d943888df2813f027c642810b064e37ca174c2b11d7a387475a84cb1e721ff46f987f1054e0dbc04f838d0216064a111c549078e26d439c93a106d214bc425822325e204d430782e885a30b4476242ed8a2e12bc17c42d1800606fc63182d1283e0b4415582ec860705049da42ed9aaa3af40d58e1c85a3355418f8daa858f071c5f542ab936a1ce49d083690a7214bc34f869d08a200cc3868f2f0f0909ee28d86230e220dbc226854284e74f543b042518a62199c268878108e61bc210ec3a703920d3c6a48c6a843331d47178d6d03573cd423540cf9a6602b45e740bd94de04dc53c40ab8c56038c2db40a98d36078c39a85a480f70f14239810680572c743928b688007000c0eb8b528037094c10e400396a600ac00180a900362acc25381ab039a29ec0e18a9708aa2cc48ed8b2f0c6e0c0c1f380d500f62bec0558b0f017a0d348c6851d0a32094459340bd859e077c6438b2902322c9a055c3eb042e0d9c05e8d6e803711548ed801b019e2d2a00dc0ab0f46006a0f2d3111561006e055845500362b120eac56309b5006e0e184551552073454583a9094e06ac8ed863700360c0c1f38b1f0d32035403d8b0d096e0b3c64383bb0a3a079408c876106662daa055d1db01562b0a0a9c6b5099502ae8ed81cd1512070c553845516ee129c0d5863706060f9c05580d5163a01ec585834f02a501ee12a83bf25ba01ec34a415383be2da428c843302a502a60548b42835718c433786e2815302a459240c98dee057200dc637127a0f9c325866f003502a65a9802b00062ae40e684a7015203243d191db0bf103263d1893d0cc619bc181863723b62a240558b1d01922c2c1a781df16d214640ea815382321d840d58b60815718dc8ed8367017a1da43b185010a3214743798b6916c212ac0ae8b0b0d2a1c1c05a40a9894e24f4331866f0c960c0c31b81cd01520ea400d80ab019318dc1b6869510c6127a055cb590cc619bc3b98587015603e49db80e3071a323c5808b4f0dee1bd200dc55d06420d9c05e87630ed21bcc28085190a3a1dfc5b58b630c36006a054d1db16ad000e5a9802b000611540548b23169a032405481c31536129c2b381cd14fe0cac5a3815304062d120a9c4bb15fe3ce45898153156d02a659280a915a503467a388af0dc502a606880a903e71e8c5ab40a9839a03440e184a70ace0cac0548a6f154211ac3f78a8d11ce054c1818f0f152902a61ea80a908d61fbc96488e703e62ae2101c51d070107ce23780cd0b0612ec25381530c6e0c0c49e86790da21a2c05b87930e061c843b0851d169e2d4479c8b14815312ec0e1820307fa07cc0544203950612ec53b81df14f207ce0a98a7083bf0b3c22f40d188aa2d62064c7a3169502ae34b839880072d4c01580030156032459180cf8f462d32064c02b16a6000c0e180ab019e02ac06483b30caa094c0688a971662061c1ee8583039a29ec23580ad04f608743f7887f15f64b2447386f3156611bc31b836d052e21a2068c65506761e8c0e68a8a819f2b943d18af681932b343d18ade8157070c5a181cd064202ac56385cd152229d457186550fde02b4964887f09961bcc57786c70a320ae439b84090d260e343b084ef0d8502ae5928321039a161c0558a8f14e62b2c0648ad70a321cdc195853109e903260c383a907a21de43b684a70b02132c09b8fab021603245558637127a0f9c34387c107fa120c56440c9894e07245648aab0c6e24f43e083e70d0d02ae32a833b1501021e3b681870112195415d825307520f443fe8803103e23743de81a3182a305c22c82d101a2033c05585e10f7e20340f9400396a6070c5a9802b00062cbc56e8af51696129c0e68a890676192c49e8ac28007021c0e68b430976000c54b8a8f155229bc5488a930c16094c15d82028007159c19584bb094e000c2e68aef0fde4b242658ae306fe2ab2001c4bb16022c942b3832b0976129c064863706fe1b8c32581df0576000c56f8ad70e4a10c20efc0a90676077c0e48aca8193032415d8aaa81932aac1ee8253150206d43b78ac4810f12ec2b384a70642073404082fd065614040438b2315a22ba454d8aff162604345a34087810e2a5c5478a6f15222a5454983cf05760862043c087019229d2043cb01010e29ec5938b0f04a33ce45944087810e0aec0018a7315aa3ce456b408787ba02a404382198abe0e8c12981b508d60d440de852b0fe60d3c17682eb110e131c58b42038ede06d20efcb2915ae0cec577415b877a056a0dec0ad126e11aa044c3d1069e0b3c044814c836b157c056827306a1062e0d58b5c81470aec1a782cf0145056e68c8abe818f2114083818b0e36077c23f402b80562d4a03fc7a716e100ae0eb802a805f3ce4552402b8db600ac0178b49165a2b6c03f84bb06422c2458d83cf069e031c543868506a21fbc15d92c915e6070ca0f8aa509962d9a063c321163612ec5848adb0792))))) (q (q (q (ReplayFast.packedGroup 6 0x6d615d8ca082b701fc1bf84a5000501fe0ad807f1cda07440ad8b6c834f0f8409b872511da28aa067cd33179e033c0c2881c82b7056c0df815b038206d20adc15b03a207120adc15b15b106761b583e305a607e20adcaa3034e06d40ad819c83e30f94183419d83e206745838b19104e2bc20fcc3bd00d60d620cec19d1d9107c678181b4838b01fc72a41b580fe2caa0d3c1a10005067603f8e5507d201ac672407f9d8a01fc6aa419781f21d8a0c8c2570ec501fe0cb81a7032206fc03f419787f2027c11183f9013e15c44ee81a7033a06d40f881bf171207e42d18185034e0b040ce87e1186e30fc167834f07fe21643f88197190a042c0e28c6a83f31d240da41f185c62a8a0dac3f9013e15c44ee81a707f2027c160819d036a07c40fc85a3043206fc6378c37043a30fa10ccd0b1186147c387867d070a0e0c9a1866501f200cc3cb860f0ec107e60f8819d034e06d41fc809f0ae20b041f781bf185231bc61b83d104a61ce49d0836903f21a2c6358c8509561fbc41282a1041a0d0c1c287d325e21bcc12b845d02b907c60ce87e1034e06d41fc809f05822bc45838aa307a2213458c834f07fe21643f88c8503e22d720dac3991509069e0da81a683f30da468584d8836b07e41e983f9013e15c4160819d0fc206d45f589dd1be60ae410c838307fe230c42c8d4d1d69065e41a87f10332065c17982f50a4e09c4133827483f30fe404f8571033a1f840da89dd04320b041e983ff03f2215a0dac35b07a60fe404f819d04820d340da812f0e7226d45a98df3190615dc75a81ad0ffa1fc46428bea836b0d341f785710e7206d2120c3ef07a60fe404f8571058206743f083ff10ae4b2439c89b516a615dc1b481ad025e06d666f81b484470fcc685822302e60e141208141082e00ca120c7032685088e2dd869f09ad086677a8df283f34b2475e84cb1c3906d61f787390fa60e4c9d0847525e1069e3d38ec8833b071c5a941938a5e06e20c8c7a718e9010e1e485752582010a0b2c025013e000c158811f0256153437982c702ca322475a83531c39059675a8c850fe6221c73f8ebd081e12ac28284c2812738bc1a98ed4804b027c0018165032206746aa8093004a025431b83771bbe086c1d98711053e1dac3b180b70dde05c40c9402587660dbc388829f004a19ac1c6839505ae02dc06a88d70565024e163842d034e11ac3f792c9036a11bc06681f901263cb414f80250cd60e34102c39505ae0ada049c1f9069a0b1c23587ef259210b40d381b5180e04bc94f863703da08142278092840b11ac3fa88210fde4b240568e1d099637f41fe8277053d07e6163846b0fde4b2421681a7036a301c0fc8cb11976113c70241f9812a4a7c31b837704f207e465c829f089e0f0412041b59c0208642278ed8833b06440b2809f000608140ce82ed1a4e0d3c2168d6d05c2077c6b1844b1aba32143f792c9180e09e4645419d813e0644001819d036a0d3c1dd41b5836a06fc60641b5812a0b8494f840d06ee18dc0bc81bf18ad0676001809f02ca06440da876f05c210b4102855f015a378c3f787f32592221c603812f04460d341a782d11e5a18dc65c8e230226024c2478e270a0212ac65e819c8447157c0568de30fde4b242168d3b030e0e8c170835104f232ec167822309960b640858cf1038a33aa13cc12f012a4a7c31b8377081a09e4049c51b0b26024c2d9820a84f30ddc120c63702f20672102c191013e000c102834f0739081600182e1038e2e5404a929f0c6e0ddc2068240836b069c1d1842d1ada38bc167834f038e300410c8cfd08d63b6494f87f3089607b441b8ed502260bca0cece11026e3a3202dc3c503c64fa4297805a8323027c0b2800319ca05fe04a863706c905966d58003013e06d4148817f1a360f0c1b7844f1186358c6ae8d431166141420781651916025431b83fd000d05966939271037e059460d8137239505fe001809f036a0a440bf83a70abe061410283330ede0f4415d8253015a06441b7829f0c9609e440e8823059a1f240ce8192832305fc12982bb03220f441ba417f87020aec0e38bb507860dbc4618bdb11662e5404a817e866735b470081c718020c9e240829e852306d4001809f040a0c9c6b68d27038e2e840c2834f059e1dbc1d183d1037e306c0ef8d630896357464287ef0fe24b24424885908de0a441ff432785c206d41e88003013e081415d825306660e2c3b781bf038e3c6c19340a3830e028c5de4327838e0c9a1ddc1bf187d0e760e38bbc8717071c60041b58006027c102838b036a0e721d9c1bf186d0e762608df2836b35541e882bb04a60e9c0de81b503da1dbc94f8cfc873306fc5c4438b858e000a1c0c1c71741098e1b4867d0d56320a120c17917b508160aa82411a1e081420c8d76840b071c5d48d7f04c60d3c16783a508d61fbc3f98ca1259220dc2658dbb040a36cc08982f3067307b494f424184823552176c1bf183508161e28204848305542d181c7067108161768573040a09043848f5286fb02546ef433984a60aec19c841906eb0ccc5da433984a60aec1708beb06670e941a881bd03da0b42195c85510e6155a193c08917790b4694f8f2c84c706fc614409f9d36027c72a42238abe02b46f187f3106e1f241a782cf05e6098c1a8409f813e1e9c762409f813e3952096d3a10e72) (ReplayFast.packedGroup 6 0x2ff40de81ed253e33d2176c3c30e221f7c20c87870c960bb43d48d6885db0cec3d48bfe859b071c15ac2cd15060ad41e187110fbe1e1c2408ad6859b1f1c15ac7af16d109ee0cd827b009e394c15a87af1d590ad620c87a91d5d0a8e1e187110fbe1f1c43087871a622f3472e864b054638e2027c27b0336085428d844f009e0ad415fc7af0f523b3a15ac2150a36013c22785dc84f709ec0d08e530f5e3b0213dc27b03350a4e2dc86e084f709ec3d487af10363b3c3118737081202bc34980330c62179c673427b903617743118409015e02cc34980330c6212943714251871e0e0c8bb404f8c461cdc20480af0d26013c01986310ec1066e0d7807b056a066c2678e670f5e3b6c0d0829f0f8e0d8c3258bfb06763594128836f16cd066e17382ed042a0a4c1ee851b06de188c3b883c30e22277414f827b191207fc217876b0a6e1534325806507ee19fc2f2803304a6190c1cf82cd03361ea42f18eb28337061c7258e7517a202b43b783b10a1a066a149c36f05260afc16042ed83420b9e72b87af1d950b061dc87af18ed0ad63d88e530f561ec415a8e59042a0dbc3d287b10e2209ec0ff842f1a72171c18f8bd4857f1c440ff42b58f561ec40d08e5884f315542a78bf484bf097c719427198ca126462a426784ce0afc15d8c1c84cf313c15e8c12835f35d40d781d104f106be0d787af1b1106be13c8267035e36ba030c55507a615f444c889b25921fc403041af86de1f7c12882710b91018696281af00c24b1a128c71113ba0a9c14f85490a5e0e34333825101f21d8c307879484cf09e416088611b26099c18782b4858309e403d82e705820bb46d7411186de10240ff80af0d26013a087c51b287d01867b68111021e0182176c57d07861c443c4829f0ae2192c1798419067a0bd43d482ed175d0bd66c58ba51b0e0a8c6c242f3853e192c1e187110f1215c41b782f30f6209c46888bab1b460d6c0ff846b0c523cd46de42f387861c443c4857106de341c6c88ba51b0e1e942358d950fde0d6c0ff92c91b190bb66898db91b4a3674151c0ad09260a8a0ffc51b03fd0b9e0e3827884cf099c6c942c1983e30b43d48c2f08321ec4615427995c201ec2c882c1076e0dac548827915e6024c57a87a112262bda13cc7ab0f4a2bd457b89dd1dfa083c1ad852f15da09e45778ae3082212ac1ec813705cd0b061608ae4858f129416342478e920dc2022c247008a0d52172c0f517b10b6659787ab16590b4672b87ab1cb101ee0df807a856f15bc2b882b6851f140c2838e3680f701ec0e08b2483cb1e945af409f8a062d8a03dc1bf00f6027c570407b837e027c168828f0f621ebc5858aff161221340dd8a77074e041c1e8807b15920aec1298351037a045c1a681e503da18c4433428f85a2027c14787b104ea2c22147c2d1013e1ec43d7828f1c050b4604f87a916190b1e06286751ec20782160c7a915ee0b043d88af2858310643d78af484cf1ec413342b793ba15ba15ac7a90f5e371213ccaed0a062bba0fdc3df17bd027e13c81fb013e07ec20c83c30e221e1c42289c5085507ee0df81fb052f1ec43d78b7283f706fc08387af109a045c0fd8ac2851f129408b86310cda1b8a13cc28f04f10a461d282bb12d50a3e0df83f90f52090423c4279837e1ea413bc7af16ed09c63d887a91b85099e3d78dc084cb1ccc64942558f5e380a120c4190f8e1f7c0d0829f15ee2b7c54584811699089625286751279088625280c50cea08840f041a7830e0f643b684cb0ffa1fc43de826504490596426860c82b71224994841f080104761c287e481ff0bec08e83cb073d039e03993230009033e88284451e95031e00786f881634c243cb85390a5e1d4426d40a381fe4df204fc7df018d01fe38d82550ce613ac095811f0e1614cc06a86490dba1b7c058861301ce0ad202cc6150065009601281f70006074401280590fbe39546f981651d35016601281f70006074404f402580fe01641e187430049024e19a8624804b000c0df809300fe0164260800303a2028c1ed844f0786230c0128c5d1d463aa40678e7a804b01fc02c80930982000c0e880a307b6113c1e188c3004a31347328e5f1c76033e09b87250dcd028e70580251c2d024e02c807f08323ac400181d1004a39c202cc07f00b2099c33884a5127a322a02ccdf302b606fc049807f02b6147c18c87210cfa192c7d482fd0482230c1c3838304c6112c0e381d11e36028c6268e491cca382c16780591b1e123c79681a70d161d1a02cc2cf07c21dbc1d582530c8e0a3c06787fd052e0162051c15b03a2009462e8ea90862385a049c15b037e01fc0ad81d10126099c2b881570ce212940e287850de609c449e8cc90ede028c13b8d7f06a636ca13bcf1b011232ea051cb8901462ea2138c26700fe12941bf8ce4812701fc0ad81d104ce15c40ab86710f0a1bcc13882751802024c73842758ae219c43c287030e860e0c68583c501f223c4019427180fe099c252815506fe33f2133c15b03a239540ad81d1004a3a6a120c15b03a239c40128eb083f31ff41728e7c831721640a6415b80fe056c7d3800282b72c1c59581f902b601fc0018a85163215c43388fa903161e1210ec65f0cd602dc219868283f301fc0ab800280b71a6c02d81e30c2218642eb41c58ae219c42528d0b07f61e120adc15b157d)) (q (ReplayFast.packedGroup 6 0x1de0df8c4880b71ebc63340418576106a018cb83188e3144625934d1825004e0e5809d038e11e40c483c9002607f4085805b038e02f404e842f0de6138c59287b1008201dc018841480ef060c58440418f3a2a92018c79d079207f4a2984df272a4ae4332842f0bda03e438181f70aea1dc41f793a1055a095c09a80fd264e0d1c0208367032a01da009c1890f3a016c0e380bd013a4ae421785ed0de60f242ba84e328a61c0c1ce87b116122a940098c7d047604d406081a50216137c0c19395082a0b4c1a3839506ce0a72009c79d154a02f45848601085e1bcc27193a102a210541a782cf026e060c265843102161ffc3908013107e1e5c3ca80e501de0cbc1c68539041a042403c8030813b072c04e81c70baa0e7204ec18900b6071c05e81b7164a2c0404e842f0de62c540c1810b03b602e431586970dc106de0c4879d038e2a720c1c18318f6132a0d4c73511e106260e385eb073d01b6349853903d5016e1d581a90446016c95c842f0bda0f241f9877303121f1c20582e90e0608440db8c7d1f324e8499b801301ca01b202dc3c900b506a60e58297075a0eac0dd81cb038e078c39087af256a2c740d4843100722c2a1d6c1cb075a0a5e0e38296875b071c1d581bb039609ec95a8e4d0bfa06a40a38b0f164204dc28382c887570e7c3d481c716b10e960e38142873f072c1cec1c7164908862528675127a0882102c4cb04090e663d88b5480f702f403d8a92871739842818e6687033a0c24c8eca842719d449e821286eb194474f4331878e1f7c33983310256152449e86e30b7a30843158544842715ac062867504424ca42a08212865b0cb46f44371851e394a1b5c4f11b2a0f5c70743659c6a141c729436398b2124c62a435d837e2e3214cc3ad05310d661f593e2837b0ec40de42039f52080a1a8c29716dd091e1908246851316ec144434b8e621a0a01fc5b1007d02f617080bc80730b8401c404f85c2013a100c3d704010d0e1e38d7c80fb01f4004406380c63cfc137865c80c7487c0319262846315f4118433d970e140c5c2408d811a398a19ac1af190a362a13dc4a50d36078c397827a8667103494f432d8926378218fc69b0a3e4fa429c852f09ae18c4a4186dc863730442358c32860f2e0c6098c4f188e0c7c60f41598d3616bc0ac85e509ad099e13386b0833b06746978c851a290676235819d1c8a044c6e742e588d6306216cc7f108d61ea475342d387de0d2a166cb83190a312a15fc5d91c0d079e0f38e42856f476427492a8854f0f3c621416198da140c638414182824f542f886e50ed5056634d86de81b705840f18395070e09744d880f8811b1eac730407f8afa18ca01cc0bd007202340ac80db00fe050a0acc479052e0fcc153403985c202f40ac8039085a17ac17080bd011a2c9212dc4a916d106a655387af152d00e60ac81a9042a00e417080bd011a050c3e384c104b609dc16c87a9169a2b7c58f81ab151509de5b587a91651096e55487a9152d08165898a7908d62b2a0d4c15903420b8405e808d02860fcc34d8603094a09ea0acc159052e064e0e582e1017a00e4046912482b30b8405e815916aa05963d88b2482b30f0c31a414787a60f6458740df953629bc2358a8e817f15e4262407782362ad201cc2e1017a00e40468077060a0d240a1407785c202f401c808d07e211e4153829680730b8405e803910c2070403b8305028502ee2e587af0f523a5a03bc1c10072218414b403985c202f41f880df038200e410a8077060a050c1e187c70e2213043c4829f0a5e19ac0dc820502b20db405d40778382037c0dd821507e20a5c23c83c3053e21340d48845020e180c0a080770be20d7c77284f280730b8405e8591028e129401c80bf02ca0db435c416585c202f40a381a103820c1406ac591007902fe38a870701aa09ea01cc4a501be188c01c827b017e1a6407b80b305c9051e0dd81a10382037c1f8859102ca0adc23281a9108a180c0a0835f1dca1f041ae4143865a09dc59840d7857e177205dc7c70aa6064c4ee403981be0fc44ae8147028602ec01c80d6840f3d6430f40d981ea03bc06c922482b30d7c0ac82070635036605f80f501b1090e2818507166d090627691d483cb29c455b846b155506761d88555033101de1ca82d300ed0366023848681af096c8ee40bd809e06bc03d80d7048203642c880bd0126090c1ee836b076e072c13f838d033a141c2cb419d8b3604dc2bc819d0e2e0c5c0858b570f423eac545419d8b3604dc0ce87a116b106762718b7716c200ac46740bd89c206742708efd017a140c0f2809e817b138412182cd017a16320facb1b0f4a2c7a05ec7c70c8a0f740fa80bd08520b22121c59109ca2aa4049858e8483090c06b419d8972067206bc0d7164a1ebc3d4824116ad0b6640d87df0f8e13045918acd14f61bf416c42fb8c6e0db449e86610cda065a16cca9709962c3a06bc0d7052f0a5c16c4087810e132a160c2c10f620ee206bc07b0b22035a05ec137017a2c4c565831f16350bb624d8b68809f013c17681d116a10bb617681d1009d0bb602782ed05eb083c10a8fa705e719345ac42ed842a083c166c1a109c10ad631b876a84f71b7c370819b8c5602ca027c1af0336013c729827b056a0b3417682f308fa1ebc67a42f385da2e8c17987af1acd0bce12987af0576) (q (ReplayFast.packedGroup 6 0x37c2ca41078026001c0e8803f03823c0c04f8efd00f229c408381af00f62be45868b0307ae04dc39281ce820f2a3455880c99e722aea04fcfa7077a366c5468107021900fe003803f03a20bca047c3dd0eda06140d681f91f5501e61b98637127a1b84022861700f100fe01f80070136074455c403f819215542c884e3000e027c1f481d1002615e401f81c104f6023c24880df0b2a141c59a403f819215542c884e3000e027c01f81d1002615e409283730c6e26440e08079127a124425280f5049a037c9808595001a14046684125819216442718007013e07440e08185151a04343fe8b1507b22ab45558ac30c7e2aba03bc0b300ed04362658b14820f1ff43f881e481bf226444d92c90fe2081406f40c9800e07440098a80813f0744177408fa56a16bc0ac825d0c6e02a203cc991008a09b4105800d260101de36f86e300471a4c36140078026008c03b8007011e027c3d487df10c2206c147872900f1027e3ef881b1d0a141c74285791d4203fc6ad408f8026023c3d48bc8811f01dc00386af10c2004c40d8729004615e45fc8a8b17ce2f0c2818bdd0926165444c92c909960d72003c0c90f52008c5ac8077000e230c1c383830cfa1c3c7d4856d01921ea401184e30a3e098c18c808f0daa1b6485f8cb909620ddc26682b3013e141c66e409f8c4e329a047c023000e01dc2b68fa90cfa1c3c33588c304c6147c18c83890cbe1dc427190bf0a72150425881e90fb218ac370400781921ea403b8023002615e40038a8b011e12442e8408f813e2a2c08685710ce21e143798b63002e37e2003c0c90f52008c0928133094a1244009802300ee03243d48bf10aaa15e408385950a920f1c095867308ee226c37987030fe204f47b680a5050a0a1c12c80330c561b7405a837d0412023c08d800702fa0ff40bc41338026008c03b80c90f522fc409985710ce21e1409286f31bf2005c75d413d9d16005c6f34133804601dc00980c90f522fc4086c10d024b141c2818e8a821b02142bc81071d0a124c75041078aaa165444d87f1258e143c0838ded01fe3482083c57f05b23582064c0c9164903fe2aa86568193032403b851f0632230c1c48387070619f432f866b04c61c3c7d4856d0ee2008c27190bf0a72150425881e9099a1f64315837d06ca1b841598627192d032603b80c90ae219c43c284a5002624f45c986f3051e3314255815d1ba10326009852500ee15e414780c1019204ac37985fd0b2a226c3f888850a2639442558c850986103c6e740c9851e15e4352819c8183004c5e4408586920cc203bc02301ad01b62658137030e0e8c0e4834f059e0802011c02300da004c893406d8046004c036808500ed02763f8818a810b106421685fb04ea055403d8a81010a2a549cc8a8f15362a441e78124810b0bf40aa82750bf610b408381170e4219ac3188529025e2c540428ae915da0cac563408584fa215415d883d1a9a2b5203bc06d004617aa036c0231649010625580c88047008c0098419085a17ec13a82fd02aa010403680770a06369c70c8def021a354203bc3d30e5201dc04e832d017238546928d7b1c32155c19d84ab02261fcc23480848173132c1a78f392592369c08a8d50813b2e7c5d38bbb021a2eca03bc5790b2a0b2444d81370fe2371c5dd8c851c3101b639484e306e217f40c14041804609d400982fd0e5205542fd842d083215e403681bf00ee01041b185948083138c281833d18b630f460c8c350082309203bc89b11421fc43e58077258e0c6c08982e518b501de5bd8b7d17022dfc1a7814c80db008c17e82750832004c39485790bfa0a3c2ca889b0fe206fc29a405b81661c8a011c05b094a004c13d806100ee1ebc036836907de0b149d089b50e720a2434985390a5e14ec0f5809d027e04f4243848b0166180c0118333045502769ce83930e3e02cc2f985be80db0274030827b094a01b42aa8bee80db04cc96488570ffa1fc45f78d591b5e0cdc0a680a519ce0d34036409d837e319a03bc05b002601dc13d84a5013a0da41f782c5274226d439c8289051e1a4c29c81eb0de62f2472884ab02ba37440cf8603016624f204ec1870a2a018413d84a509c62f246c48e591a5a0d9471a8e0910560f74129876d026e132c16487fd110a1ef41678dd1061e3944255843709861bcc17d8cc280db025431b829308f501862528213058d016e0098be50af2138c02d806d051a078c95a8721016202743d783d31d120dd406085951482018475c40b18d3608b40f1872f256a0e5c1f987730a3e0c3c18f83cb04ba285407f80a905be02c40c0409d80da0e5c04e406d80b6004c5f2806d058a0c3c0c487af07a602e42838e131bca139c218418997ca138c2fe8365030715e42ca8899026b4b242658e088267132c71040fd9132226c96487f109960afa036c05b00262f9427180fd026a1ebc1e983751d120b2405c812f06d20fbc9d089b50e720a24099806c826b03f402d801317ca15e414785fd0b2a226444d92c90fe2132c704836907de4e844da873905121a4c29c81eb026604bc0d683dd066a2e92099c34707260d140998385072a1bac14140fd802602743d78be50af2138c74483750b2a226c3f88bef1d3e11ac6ac40c197ee0bfc5e040b986ea0b2409b8e20813b004c1478be500f315e42fe8595111a079a02dc1bf00b6) (ReplayFast.packedGroup 6 0x1cdc3a482b9071a0e0c1c783cd0516006c03080311b062eb46db82cf069e0a640f6929f194900c65f78d591c423ae4017c34f013a321200dc7af000e013c00d851b17de388475c82cf069e0d4c14c86f303da1d84277929f0155006e3d78daf17de3a7c6ac80cb1c41005e00987af000e3b02009c1c7075e06fc0038e530e920ae41e6828b0026018400b8e59030e1db400d8ba51af2362c19a8d07059e044c37b87ef0fe61fe4424883711ca0bdc13484ac8037061c5e48e091a5a394416782530a1a321200bc3af183e31446098c3b17060b343b6818e8027001c0df81c71ca60a2c15c83cd009e004c6248e5905160ae41e6838f07061d2439b858b0a362f247048e51046220e4097834d09f207fc3b484b50c621c7a009c0311c86004c5d28d8b1b264d346834013830e2f2472c801b1a59001e00b802f007e0f940e8827f00f61e94586807b005e00fc0e081d107ca005c0038013011a1e9454584e1077a3c0c202834d03ea0494554407b805e00fc1f2827f03a2001c5848013000e00fc0e081d1002e01ec046cefd09c101ee543807b1e06138203dcb5f154a3ce40fa403f802e00fc3d880658f4a396a01fc007002e1a8c0994017807e00bc1f9827f03a2005c580403f807e0594032803f0f62005c017808f1ba1019601f8165002600fc3d88525005e001c2bc84e3037e019411182e90556176c62480fd06e21652032c7b105a100fe017801707e6001c01f81d104fe2c2201fc017005e001c01f808d037e0194096808f00f630e411182e9013d023e1f9816d0fb6180c15785f70605023601c8b0880cb00fc00b802f07e6001c009857909c606fc032822305d20aac09e809f13ba0a7c388860306de14bc0a093b480cb005c01783f3000e0234281806501364e8439c83690d3a01ec09d91e10c0605ac05a87630eca057c5ce407b84aa3762032c1bf000e0b0401f855507b204dc164807b070100fe00b802f07e6001c0098bb7007e2f444ee886106b614bc5fa83150f322a1c28183cf0e4206fc17f8b8a802f001c032808f0172070405e8efd1e062a7400b8f39169d02f6003808f01922d5205cc08f02ca023c0038b54813738343d78e30811f074401781bf00ca155400380130af2023c3d8809b04460aac17485db189203f42ca85071c12132c3fe87f104bd026e04787b101bd023e01781bf00ca155417080070af2138c047822305560ba405c8139029a026a05cc2ab0e1e19f428f8c6501721c8470f857909c6132c218812a81730ba411182731f31026e2aa857909c6389409c8d5f03563a92046c08d0f5e3b5a047c00705cd01960098a8103a201943d880c080cb0b840038013150e00bc0038013037e07445c5803f17a2088c155813f07a6115c0fd83150aa204dc27382c8805f023c05c80bd000e00bc58487a5161900be032809b1e06004c03280b9011e026c01787a515163bf400381f516c6070479c8aa8805f019404d8f0300ca026c77e8013000e02e40478a8700ca07d45af81c1005d023e04780651e06026e05c809b01931eac5ab409b800e02e45aa408f811e02e405e8b00811f01941f480b9000e004c083808f013636043d58d8300d6325204dc09b1dfa29d45488f3915d9026e57987ab15e9023e083806507d202e40038013011e3bf4035809b1722005e2aa857916362c5c2818c85002e1fc4379889b1a1a16542b884971625026e53880c91519023e27180b9020e054403280070026056404d8d9b02160e841eb82cf011e1eac5448185154e2b7409b84cb057a094c0b7408f859e0e842bc8a8715b62dcc55281a7026e023c778415995821eac561410b96361eac58e41078382019205cc1d100cb01940b28065000e0e64032800716590196032800702161ea43d88ecc813f37ac6e581ab1a39019608587b1013e001c009806527420da44da873906b614bc64181070de604d475b8df50a06005a032c09f000e02e42b6821905621c3c33e88c30a3e01941c19433261214e485f413f862a2e2c2188bb68173042c3d8809f000e004c2bc84e304f206fc09a813f01720be40fb81391bea3adc0a6cf391c3d04e6636816118be30e42cc8138827f30ac6c081af1e7236d205cc13f0342053470f80b91be905361d38601188231b41338c39069e352209fc57909c604f409f8df51aae0c9c74e413f8172387a09ec27902c2317c2cc8fd90b5904d63d88bec821704cc3d28e5b013e004c08593a106d226d439c835b0a5e320c08386f317920a3c6e880171ca1042e04f8007002603042aa81bf027a15b410c82b10e1e19f4461851f060e01941c183a128664c2429c84db0216066409a87ee827b138c62483710aaa04f40d08e091ca23ce46e8413d8bb6060a099c0071cad04ae96488990ffa1fc42aa812b0bb6392c2ca846b07160ac469a412b843206847308c851bb1041e0c8878481bf001c168409f800e02160428e590f623b2a042c7ab0f5e395a03dc0070f5e0b4201fc4bf0f621ebc6014007800e07440c9800703a2004c2bc803f1f4e070477e8f030c8a027c0ba85fb02560214379849104862a042ca88992592043403d8017153d027e0098007007e3c0c77e81c103a2027c06f81f1069a041c54e8b01162a049679c81df16c5041e5458a6f14f2077c53b40df8026001c0e8803f03823c0c7d386451dfa041c24882430af2)))) (q (q (ReplayFast.packedGroup 6 0x6fc0e9804b00a20b1428f876d00ca00fc01c839700d601b46d5403980020ea43b68039059e01b40e48431034e1c840f18d0e807300046938655015a21fc01c8cba807f000423382c5187e0d3c62b803f181900e6379803880cb00041628f1b07521db4032807b1c2e0b3c03681c9034e36841cb8d4a80f700041d4876d04f6088403582cf00da07240d38d0e80d7000470e40658002317461f827b044230a40448c1a80c3000475a40518002074c75e80011d6a12ac37b805100020e4470e4051801614040ae404b83a6012c027c001004a3b1a025c1d300021e8c76440378aca00da022c671026216fc1f6872280870004664403986ee0ad2018c0011d91005e39c8016805f0f4c153401b8e0e15a200bc3ef2742067c09d86030d2618dc2ef80b480271da43b585f501f1003e39b84d280174e84349828906d21ce41f792b5064a048431882da800f03a400540018026074401880390036013c009801703a200e40e581c1000e08541b98031003600bc1de8efd000207dc68c878b009618bc022821f0086093c1aa8177001e01fc0708a8101ee1554248859511361fc46428b4e8087001c009801703a20854017800103ee0ef43c5806b079a1cec00d80311dfa012c68c8f030ae2072c0e080d90a8214ec03f84ff025e2a042aa805104e206b43fe87f1008622e2028c555030a1654164889b03ea2a445478647155100be00981d1005d013e6fc87a51be9005e018801b002e1632025c4130f4a1872021c113169d00c6009800703a20bd2017c01b05e5001e00d8007005e005c5b587a516cd00be00d8013000e16440e8802f1f4e070477e8c7301262d6c5a38b0503962a0c3278b38805f004c0e8801b000e0bb200dc0170026083c0038b50802f0744009c0310f621ea40098ecd00621ec400b8013000e507c0278df50036005c15c838311861d2401887b1002600bc2b887890de6010c75b83531c3d010e0258013003600c43d8801705c600bc05782b9070605cc30786170f1615c40fb88c3000e507c02787370b161d2409a83150186010c0fe834f02f6137c97f819509fe01442a080d9049605e466c404b8036005c01780af05720e0c0b9860f0e6e146c0b1888e805f006c00b82b90706230c01887b10026507c1718601042a071c28d802f025e04d463282311d6d00c6009804b0062005c003941f009e3742018c0130062012e0328e5680632c9400b801b038e2f2428d802f025e0ae41c188c3079a0b8c62482311ca100be39b84fa802f001c00980170f623afa00dc0850027004c00d802f0f5200c40e2804b00c208542278df880c3004c01787a9000e3b0a025c01b0062071401787a90026012c10a851b011a33a2025c2e10026006c0188349005e1ea4003827719ee0ddc94f863702fe02542068e2d069e05e4748403f86ee4a7c31b8095108205e2017c01b0026001c01f807b009607140178349038a023c225844f1ba637745d88dcf1a2a15ec0308dcc811f0dec6ea82a31c8d01ee00d800700960714017801b0096071401f8013002e112c28d807b011b0df41bb929f0c6e086c8c68593016e16cc069407b97261a3c2fe8cc50afe3302025c0130286004c00386b70a36012c252808d06ee4a7c31b83e70b25012e00980070d6e146c046929f0c6e025405d8841023500fe00d8013000e0e940e281c7005f0854594401b807e1ea400d802f042a129400981430ce224f4562403f803600fc003804f005e085411084a50b22012c03d874302620dfc0ec83850e7e0524114811d0eba089a03dc01b007e001c027802f042a0884252801300f6023600980d4809700fc003804f003600bc10a8221094a004c025807b8c6e0d9c49e86e1008a185c2ce404b8b22004c00d802f042a055c01e403f805e2b94003804f005e2bec017803f00260dac003804f0036085411084a50286112c3a18671074224f4598876f196e14941678a7b030a012c45c87ef1092094c566403f8026006c017821502ae050a017c01300f61ea4003804f003600bc110851b007e4a7c31b80951082046c742403f800e013c00d802f0026035428d811f0a920d0c298852f011900be03d87a90026006c644851b000e013c01f8cb5002601ec3d4801b1912001c027851b007e329c009801b0a36322403d8007009e00fc3d48c91002601ec3d4801b1912001c027851b007e071c06a844b197e2e640178cee80f7006c28d8007009e00c403d811f0a9214c429784f706fa0d0c046c259086613d203dc007009e006c644851b007e330a030c50901fd00fe1be8377253e18dc3b4876b271e0034a2040318026035a00dc00700621294009801b0ce224f401f87a919ed00fe0038cc68063001c009801b009e09dc00b87a91b7e37fc757803118e6071c5ff80611ad20ac4198803f1da5018615d8253037a0ce467b403f892215fc7484031800e004c0df8276803712342424013800e004ca0f842d04b6004c003941f085a09ec18280bf072e005c3d78d671d5a3a3c00d8a1b01fe071c5fe401b885a071c0584017800e394a009c0070026006c00b8b508037004c2f58b248027001c02780130036005c6f8401b800e013c0098dd10f5e37da009c007037e071c00985fb04ea055400b8e53097a2fa46d48e991aa6032c70d401788120ae41c683830696087479385728027071c00987af002e) (q (ReplayFast.packedGroup 6 0x6c0e880d3024e0dcc036401b807e022407e86ad0016076401c801a809303f402481d9009200da036c2ef0262054403c917c80930224356803903a2010a00dc12b01fe04840858f3901a9004e04f81c703a20224035836f009201dc00d80f30026180c0674013877e0e34036810d0626198c36c80128037021c07c805900361d9203bc1c703a202240358049077e05c403b813b010e1a242ad407781e602240e381d100d601dc1b784910a02013c01f83b508fa02dc1df80bb02e204ec067838d00da0c5c32586f30efe2384471888710a202e40468470819f14fc1cd83bf0352033c0718876821b14fc1df838f00da0a0433186d90622065a083c1c7001503f60df802e81bf159418e40c5a1de044493840bd8d6618f414a86070d2101ee03d9283024a43d203dc111020e440a020c3cb0319005e090808d01bd002e01280bd01fa0224085807b007e022c95a800b058a005c28081210082035205ec08900f6022c95a801700a101ee42681d880ef094403b401786c2005a025d27b021e49ba01bc1d7013d00be3c7802996b2012c04f8003094600a403d872100061154111858706421594044920505e2140401b81d7005e2ca45878a9706022c9a017c7ad005d00de58d8aa516ce0c045af402f963a2a9c0178b6905fe2d82014c029153a0c8400181d7028e159425192050a02161c1788089162a00dc5a88ad315d62c945a7810d026e233c9648329022900de0eb8b250642000c0eb81470aca128c90285010b0e0bc40448b5115a62bac5a7810d026e0aec1298801119e20a439082a10d160072014c5870006073425182f101120c840a880c5027a19a433d80f9003a0a6c1c68383071e0a0446f80370a82118c12b809b15724b7405e802880ef04cc0f081a9094a089403b8c8080972d640e1800307ea050c02581170352129409a4161856e139c120415f80da4b9a0aecfb51eea07520aac091049d0536089812521c5052e88a811f255d050688480cd2559041608292e480b31dac3b486e10dd20162096c04702d501f608d810f2515018e03e811300c5003e282800e824b111c007411f8886003a08dc441001d044e21f800e822310f4007410f8876003a083c439001d03c621b800e81d7116c00740e182ce057a003c0f5000d036625d802481530fcc05440d78142052a067c07f0585032e00780eb115e0502044c089019502ee2ac85610175032e04f80af01160ddc087409786da02ba000c001017d024646f809a8117032c02540298122022c014406f80de057200cc0110032025a00fc01f00320382066c449001d032e02787ad00ca074404f40bd824e042205ac0cf001d02960829462813b009401e409b81e2003a049c11b001d023e920808d881e003e007808d01b2074c590408d83ae074406540898a3205b2007c00f03a62cd2043c6630d261b7a007c00f004a058404e400f81960094007836f010e04b404e83f901120a3400b8154811302343d192b50135021e065800f004a02741fc8087023e04440aa408781ae041c0c3800f0196009404e876d01260fe40b287fd10061fc440f80bd011a02d423e929f011207b404381a30522023c06680a5094a11ea05ec025013a055413d8397011e022423581c70179035e0df80ca801f02d4012809d07f2055406583770c6e003c0a640458ef2013c0e98779009e129c02281730dbd0116022802481a7034c06b81130249057e0a8802700de0d9c04b404582ea159c0b782030b4201140af417582ea1b4c3ac912082eb05bc29086e302e719c4001416f894e00920b6c15f0aca128c90240bd817a074c53e412d9622074c096416b884e196c212413f8b5604fc36586c524d10596265810682c7228c2f9806709921184213404986de01220b0c7ad0095057e0e9800282ab055406c40778c0601da0a6c1c700a1033e067844302990576013809682b318b42e241578cee0d020aac7a3013505360a684412219053621f80cf819e111c7a54037894600da0a4cb2f15f61bdc59340f182921104078414981e210dc22190f8828700940df86ad03820d42075c0eb11164392075c44701d50506776844708924982061cadb03a6030a094c5b1142101e61a68913076e075c0948003094a030413d8078820b17a42f786e28093041438a817100921d9209fc5a70b561afc36792ba827b031424488df083904ee16b836f106504e639787070c060b5c3b183830c6e081a09ac5b500ed04ce0628675094a1222000c001036900960008024800700040014131800218ea097c0011d3504b60008e1082570004705412580022d72090c0011cbd047e0008e8c8217000473241078002315a07fc001189903f60008e6e81bf000472440d9800238ea06bc001160d03560008dd681a7000454240cb80022cea064c0011aa9030e0008d6a8183000455f40bf8002322a05ec00117b502ee0008bf28173000467540b78002338205ac00119ad02c6000849c815f000467240ab800236aa04fc00116a502760008e928137000474a409380022872047c0011cf502360008d98811300046a140858aca100a03fc7750eee00ca03dc3f3053501b61c191e480d70144032c0011ca901460e9804f0f5a00e600081d3004a3b1c0e9803900970004762403983a600e40008df2807300040e9803917d500fe0008bea807300040e98ebd0002) (ReplayFast.packedGroup 6 0x9400880a300ad0046257810280170214049400580f6000400280f7009a002ca0b80b48017000400280f700f602743608061011a19f400581f316b1003e0a98b1c80170184017807b0002001407b86c1127a00fc0308ab2800b01ec00080b50bd2002c0728039007e018400280030022518c06380b9010e022c5ac801f001e2d843d18b26803f2ca43d18b6880230184001805300ce00e4020801f00c2009403d800300221084032802d09623dc4091870509b500b6000807b00c200e40028003002200fc07280b5005a00c4029805500be17a4019861300e2091455c407180f617a4019819b0c261a0406c88c30c5e04741bc405f80a6018402f800280ab01ec2108061081a3dc402a805f8cc200ba02ac001016a01849138159005d014e00080610006039403280bc8083018401f8039004a03940058001016a001403d8003005a004401884210bd2037416a80552826040446980410fc6014c041815f0819014e00880610072039400080b5000a01ec001802d0062108406e80550202014ca0988d300e2017c043802e80e3018400180678cea00ba02fc00100c2000c05a819b0251014e00080e5016a01ec0308039000a000c21080dd005a004401880550202504c46980528083184c15282a900fe056c2858157008101562598001016a04241c6839505ba0acc309805382b602cc017403180ca01ec2f4807302a24e540a780e70966136c0298613042e18e4132803080a71d6c1ac401180ca039400080b500f6018401c8005000600b4308801100e605449ca814f01ce0fac19f84b30566136c12e80668023000405a80610072000c072803f0022007c017808701162d6400ec637002b2b0c3d18ab28023018403d800100160014001842101ba02d4072802d029a00fc01786df0cea049408990d309d22ca456b86371e79001603d8001016a17a4072803900c201dc00e806501120244257861100e601fc02a854b0142001400a801108424ec40d9833f01ad005603b8065095e152c0508073028a058c00a808e803b000405a807700f60214457400b80c2000c00080b5003a439488180e5007200fc030807b005a444435f8001016a002c01790e5219601d4043867500be09ac86c80530c6e4d7202fcd2d1ab21e8c6ad400b88ce000400580b0805b000401686d30e4601e2016c60f009e01ec2f480010102023424584610d410076030802f0002047c0728061016a017c00e8637000201ec01680c1108100b6000811f24b2450c951826f050a2aaa00ec6ad0002450c016925900f6025436992a5018a01c44d79237012e08e42d4886d255200740b0879119ed025e000800924b201ec93c83fd059620bc98993ff03de4a9ca098096818b000436992a50d5a496403d884100a619d49138235047e48dc93c83fd17c10206000860f0c824804019805b010202142e140c1809e02f639180508163000488190e5221e444431e8605016221f445e80bd0d22437c1468308810700040a681130012049488490dd0106441a04ec065009e51a203dc09d000203bc03d409d800202740308002803300644c340bf8492093c1b3830a81770d9c1af4001800202e6030802e80fb01f4078811b253102de926811b24a1029e05391a8815f046c8e940ad821e493203ec07d255d02ae958810f251902a60879232814f043c8d0409f915e029c05a409d809e121c29d805080f701ec089807b013a03c487b409d823e01ea04bc009234e0bac93c409580ee010c03c80d08017037c0054085810a002a049c12d0015024632c800a80af015c005408f82ba002a00ec01d00150236902800a81171154005407580ea002a044c2370015021e117800a810302040054079861a002a03bc585001501b628e800a80d7146400540658ac6002a030c1d30015016e2c3800a80b3162400540518b42002a027c56500150126290800a805f2d54017800b03ae2d643d38b2480870464005403f83ae002a01ec11b019a442a01cc1c3001500c6005830d0942016a012c1cd0015008e8e984ed2535006e8e7810f23ad005e2cf800b811600c400d8023002e0004005830f0181008e00b8031004a00f400b803100861e3c0448039038e008a01cc051005100c60e88023802e030200dc09d002f027c00080950c6e4a7c05a851f0121004e1f380588003129c009801b002e12940008002802f00c43d180648003008c00984a7002e0002011c4a5038e000a00dc4a7009d005e187808900d5004e25281d1000500063c780130036002c2528039064622cc00b85010a8e00a40838065007e000431b802280030004054869b04ba135a01fc50100ed005e02780130016129400d803911660c8c00b806d00c2019402481c701e600fc03c83fd21c244cc06692510c6e02fc05680b680f3044408783fd21ce1b643ac887880c3006c01c832300ca01b400b80130016129400d8039116603b40b880db00c20324055812f0576023a036c01b00720c8c00584a51166019403683fd00ef03d4065406d81ea031200bc01b0016129401c88b30646022407e82470a4604c40a891c5239a47441fe8016809303d40054023812a024a005c01b0026002c01c81390dbe1b8c34b80228017006c02482610016071c12340498072006c0098139015e18dc2d786e107ce09b43444039812e006e00d81c7013d006e04480fd0092))) (q (ReplayFast.packedGroup 4 0xa400a836d06ce002c0a4400d80021d7c00b80330dc6005c000875f00da00cc00f804900521d5c0138791028201ac01b88df008a485c006801d002a092405f800f0b9e3b8c02c81b8803f101c371401d802e00043af806b009202ec00f4001802e0004024802f008a18dc561801d00921e8c014401d809200bc0008637007e2aca005c7a300550006024803f164a007400583fd0001006e00d80f1006100760198045003a005c036803f00920294023802d002a00a2019c049005d00760248029007e00bc022801c806302bc00d4027807a4ac408f9116803f01b400f806b00c200e401380a50171007e04d8169007201ac03740118022029a005c01f00950006000800b01e202da00fc0f1003d00b60008154803f046c9394013804a049a008c11b01e24692005c001015a496a002c00100f6001402380110016210404f84270a22019407786e300a2016c082801e801701ec000800501de021439185ef00c20044017801300220004042800500c200bc370868b01de021c02d8b59007e00e4005802d001f0d9c01887a3154e003c5b44031952e2ca40a98b0e805b018400a401f8022000409f828500c6030a008c061005e000403d800509fa013c0468061007e01145ac8b570f462c92005c00500ee01ec005800100860014030807b008e) (q (ReplayFast.packedGroup 3 0xd421a886f0f7207740014007800201ac01c80e0800700cc00080170ebe003404d86e300d60124003823d06ae04cc001400b80021d7c006801700661d7403e80450eae002c055400f80020124036801306da009400c4009802e0004006875f0136046c056810f0bfe1d7403e85d300661ab40248621115622a498986a9001e02a402e823300124682007c0010ebe005c3ab80ab013601ac010846d003645ac0d880e0801300ec004400d801a046c019800d002e0004007875f00da007c3ab8027008a1d7488a800b800201ac024806d0015003e00b80010eae01b43af801f004e01143ae806b009203ac0a5800b806e) (ReplayFast.packedGroup 1 0x1400580f100021d7c00680170136003c0088007003603ec00487572536008c304806901d203bc8b7913f0132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37001 : (runProg 6 (evenMask 217) (s37001,get4 s37001 0) p37001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h35 h39 h64 h72 h80 h88 h100 h103 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s37001 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,Z6410,(R u1 Z3 1)⟩,⟨Z927,Z4534,Z7514,Z927⟩,⟨(R u80 Z1638 80),Z5186,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2579 49),Z5646,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3691,Z6606,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1142 u88 88),(R (R (R Z4913 u12 12) u39 39) u103 103),Z7725,(R Z1142 u88 88)⟩,⟨Z1969,(R (R Z5317 u20 20) u100 100),Z1969,Z1969⟩,⟨Z2782,(R (R (R Z5764 u39 39) u100 100) u103 103),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),(R Z4064 u12 12),Z6846,(R u65 Z440 65)⟩,⟨Z1343,(R (R (R Z4983 u12 12) u39 39) u103 103),Z1343,Z1343⟩,⟨Z2242,(R Z5414 u20 20),Z2242,Z2242⟩,⟨(R Z2972 u60 60),Z5980,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z615,(R Z4312 u20 20),Z7186,Z615⟩,⟨(R u29 Z1483 29),Z5061,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z5528,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3201,Z6158,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R Z6452 u88 88),(R u65 Z29 65)⟩,⟨Z979,(R Z4576 u100 100),Z7549,Z979⟩,⟨Z1756,(R Z5225 u100 100),Z1756,Z1756⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z5685 u39 39) u103 103),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,Z6648,(R u65 Z233 65)⟩,⟨Z1170,(R Z4931 u12 12),Z7797,Z1170⟩,⟨Z2070,(R Z5335 u20 20),Z2070,Z2070⟩,⟨(R Z2834 u103 103),(R (R Z5795 u39 39) u103 103),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z502,(R Z4098 u12 12),Z6946,Z502⟩,⟨Z1362,(R (R Z5002 u12 12) u100 100),Z1362,Z1362⟩,⟨(R u124 Z2287 124),Z5442,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z2999,Z6016,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z710 80),Z4362,Z7249,(R u80 Z710 80)⟩,⟨Z1500,Z5097,Z1500,Z1500⟩,⟨(R Z2482 u128 128),Z5554,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u64 Z3267 64),Z6206,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R Z6488 u88 88),(R u65 Z62 65)⟩,⟨Z1031,(R (R Z4641 u39 39) u103 103),(R Z7633 u88 88),Z1031⟩,⟨(R u35 Z1824 35),Z5254,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2708 113),(R Z5716 u100 100),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3823,Z6684,(R u72 Z287 72)⟩,⟨Z1216,(R (R Z4948 u12 12) u20 20),Z7846,Z1216⟩,⟨Z2156,(R (R Z5363 u20 20) u100 100),Z2156,Z2156⟩,⟨(R u64 Z2851 64),(R (R Z5826 u39 39) u103 103),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z548,(R (R Z4160 u39 39) u103 103),Z6996,Z548⟩,⟨Z1407,(R (R Z5020 u12 12) u100 100),Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R Z5467 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z6064,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4426,Z7321,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1532 93),Z5136,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),Z5582,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3326,Z6262,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,Z6538,(R u1 Z99 1)⟩,⟨Z1095,Z4708,(R Z7667 u88 88),Z1095⟩,⟨(R u109 Z1905 109),(R (R Z5286 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z5734,Z2763,Z2763⟩⟩,⟨⟨(R Z352 u103 103),Z3876,(R Z6819 u88 88),(R Z352 u103 103)⟩,⟨Z1307,(R Z4966 u12 12),Z1307,Z1307⟩,⟨Z2188,(R Z5385 u20 20),Z2188,Z2188⟩,⟨(R (R Z2891 u88 88) u128 128),Z5864,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4260 u20 20),Z7099,(R u80 Z596 80)⟩,⟨(R u124 Z1443 124),(R Z5040 u12 12),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2339 45),Z5493,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6118,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4484 u39 39) u103 103),Z7491,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),Z5158,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z5609 u39 39) u100 100) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3385,Z6362,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,Z6422,(R u1 Z12 1)⟩,⟨Z933,Z4546,Z7524,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5194 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R (R Z5655 u39 39) u103 103),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3715,Z6616,(R u72 Z172 72)⟩,⟨Z1146,(R Z4919 u12 12),Z7744,Z1146⟩,⟨Z1973,(R Z5321 u20 20),Z1973,Z1973⟩,⟨Z2786,(R Z5772 u100 100),Z2786,Z2786⟩⟩,⟨⟨Z455,(R Z4072 u12 12),Z6859,Z455⟩,⟨Z1349,(R Z4987 u12 12),Z1349,Z1349⟩,⟨Z2253,(R Z5421 u100 100),Z2253,Z2253⟩,⟨Z2978,Z5988,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4326,Z7205,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z5068,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),(R (R Z5534 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3207 u128 128),Z6172,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z6464 u88 88),(R u65 Z34 65)⟩,⟨Z984,(R (R Z4592 u39 39) u103 103),Z7559,Z984⟩,⟨(R Z1762 u100 100),Z5230,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2654 u20 20) u60 60),Z5694,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z256,Z3793,Z6660,Z256⟩,⟨Z1191,(R Z4936 u12 12),Z7801,Z1191⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5340 u20 20),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R Z2838 u103 103),Z5802,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z509,(R Z4106 u12 12),Z6951,Z509⟩,⟨Z1369,(R Z5006 u12 12),Z1369,Z1369⟩,⟨(R u45 Z2306 45),Z5450,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3021 u60 60),Z6024,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z741,Z4378,Z7266,Z741⟩,⟨(R u29 Z1504 29),Z5110,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),(R (R Z5560 u39 39) u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3274 64),Z6218,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z6504,(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),Z4656,(R Z7639 u88 88),(R Z1038 u88 88)⟩,⟨(R u35 Z1828 35),(R (R Z5260 u39 39) u103 103),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2731,Z5720,Z2731,Z2731⟩⟩,⟨⟨Z292,Z3848,Z6721,Z292⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4953 u12 12),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2170,(R Z5368 u20 20),Z2170,Z2170⟩,⟨Z2856,(R (R Z5831 u39 39) u103 103),Z2856,Z2856⟩⟩,⟨⟨Z557,Z4176,Z7029,Z557⟩,⟨Z1411,(R Z5025 u12 12),Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z5474,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3044,Z6080,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z815 80),Z4448,(R Z7341 u88 88),(R u80 Z815 80)⟩,⟨(R u93 Z1536 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2518 113),Z5592,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,Z6274,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3639,Z6546,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1102,Z4720,(R Z7673 u88 88),Z1102⟩,⟨Z1936,(R (R Z5291 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2770,Z5741,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3881,(R Z6824 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1316,(R Z4970 u12 12),Z1316,Z1316⟩,⟨(R u35 Z2198 35),(R (R (R Z5396 u20 20) u39 39) u103 103),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u113 Z2921 113),Z5875,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z600,(R Z4272 u20 20),(R Z7111 u88 88),Z600⟩,⟨(R u124 Z1449 124),(R Z5045 u12 12),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2359 109),Z5498,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6126,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4496,Z7498,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2551 113),(R (R Z5617 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3424,Z6378,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z6430,(R u65 Z21 65)⟩,⟨(R Z959 u20 20),(R Z4553 u100 100),Z7539,(R Z959 u20 20)⟩,⟨Z1725,Z5209,Z1725,Z1725⟩,⟨(R u113 Z2603 113),(R Z5667 u100 100),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3729,Z6624,(R u72 Z179 72)⟩,⟨Z1151,(R Z4923 u12 12),Z7749,Z1151⟩,⟨Z2030,(R Z5326 u20 20),Z2030,Z2030⟩,⟨(R Z2810 u39 39),(R Z5778 u100 100),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z477,(R Z4080 u12 12),Z6865,Z477⟩,⟨Z1353,(R (R Z4992 u12 12) u100 100),Z1353,Z1353⟩,⟨(R (R Z2268 u12 12) u60 60),Z5427,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z2985 124),Z6000,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z671,Z4334,Z7224,Z671⟩,⟨(R u93 Z1491 93),(R Z5076 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z5538,Z2435,Z2435⟩,⟨(R u64 Z3216 64),(R Z6186 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R Z6472 u88 88),(R u1 Z38 1)⟩,⟨Z1017,Z4608,(R Z7576 u88 88),Z1017⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z5236,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R u124 Z2665 124),Z5703,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z269 u8 8),Z3799,Z6668,(R Z269 u8 8)⟩,⟨(R Z1195 u88 88),(R (R Z4940 u12 12) u20 20),Z7806,(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5347 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2842 64),Z5810,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z524,(R Z4118 u12 12),(R Z6971 u88 88),Z524⟩,⟨Z1382,(R Z5011 u12 12),Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z5458,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3028 124),Z6046,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4390 u39 39) u103 103),Z7309,(R u80 Z755 80)⟩,⟨(R u29 Z1508 29),Z5116,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),Z5566,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3284 64),Z6238,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z6514,(R u65 Z70 65)⟩,⟨Z1042,Z4676,(R Z7646 u88 88),Z1042⟩,⟨Z1832,Z5266,Z1832,Z1832⟩,⟨Z2749,(R (R Z5725 u39 39) u103 103),Z2749,Z2749⟩⟩,⟨⟨Z317,Z3855,Z6768,Z317⟩,⟨(R u29 Z1266 29),(R Z4957 u12 12),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2178,(R (R Z5373 u20 20) u100 100),Z2178,Z2178⟩,⟨(R u64 Z2860 64),Z5841,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z561,Z4197,(R Z7083 u88 88),Z561⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R (R Z5030 u12 12) u39 39) u103 103),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2331 45),(R (R Z5481 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3082 124),Z6088,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4456,Z7355,(R u80 (R u72 Z820 72) 80)⟩,⟨(R u29 Z1555 29),Z5144,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),(R (R Z5600 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3353,Z6286,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z6554,(R u65 Z117 65)⟩,⟨Z1114,(R (R Z4905 u12 12) u20 20),Z7690,Z1114⟩,⟨Z1945,Z5299,Z1945,Z1945⟩,⟨Z2774,Z5746,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z392 72),Z3886,Z6833,(R u72 Z392 72)⟩,⟨Z1327,(R Z4974 u12 12),Z1327,Z1327⟩,⟨Z2225,(R Z5403 u20 20),Z2225,Z2225⟩,⟨Z2942,Z5958,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z604 80),(R (R (R Z4284 u20 20) u39 39) u103 103),Z7145,(R u80 Z604 80)⟩,⟨Z1456,(R Z5050 u12 12),Z1456,Z1456⟩,⟨(R u109 Z2363 109),Z5505,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6138,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z906 u20 20),Z4508,(R Z7504 u88 88),(R Z906 u20 20)⟩,⟨(R u93 Z1593 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),(R (R Z5626 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,Z6390,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,Z6438,(R u65 Z25 65)⟩,⟨Z968,(R Z4564 u100 100),Z7543,Z968⟩,⟨(R Z1735 u33 33),Z5215,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2616 113),(R (R Z5680 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,Z6636,(R u1 Z195 1)⟩,⟨Z1160,(R (R Z4927 u12 12) u100 100),Z7756,Z1160⟩,⟨Z2047,(R (R Z5330 u20 20) u100 100),Z2047,Z2047⟩,⟨Z2820,(R (R Z5790 u39 39) u103 103),Z2820,Z2820⟩⟩,⟨⟨Z491,(R (R (R Z4090 u12 12) u39 39) u103 103),Z6875,Z491⟩,⟨Z1357,(R Z4997 u12 12),Z1357,Z1357⟩,⟨(R u124 Z2274 124),Z5436,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2989,Z6008,Z2989,Z2989⟩⟩,⟨⟨(R Z694 u16 16),Z4350,(R Z7234 u88 88),(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5087 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2470 80),(R Z5546 u100 100),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3260 u128 128),Z6194,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R Z6480 u88 88),(R u1 Z42 1)⟩,⟨Z1024,(R (R Z4628 u39 39) u103 103),Z7607,Z1024⟩,⟨(R u35 Z1820 35),Z5243,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R Z2677 u100 100),(R Z5711 u100 100),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R u72 Z277 72),Z3816,Z6680,(R u72 Z277 72)⟩,⟨(R Z1199 u88 88),(R (R (R (R Z4944 u12 12) u20 20) u39 39) u103 103),Z7825,(R Z1199 u88 88)⟩,⟨Z2136,(R (R (R Z5355 u20 20) u39 39) u103 103),Z2136,Z2136⟩,⟨Z2847,(R (R Z5821 u39 39) u103 103),Z2847,Z2847⟩⟩,⟨⟨(R Z536 u12 12),Z4136,(R Z6979 u88 88),(R Z536 u12 12)⟩,⟨Z1396,(R (R Z5015 u12 12) u100 100),Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z5463,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3032 124),(R Z6054 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z776,Z4406,Z7314,Z776⟩,⟨(R u93 Z1528 93),Z5127,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2510 113),Z5571,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,(R Z6248 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,Z6522,(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z4696,(R Z7660 u88 88),(R u93 Z1077 93)⟩,⟨Z1836,(R (R Z5277 u39 39) u103 103),Z1836,Z1836⟩,⟨Z2757,(R (R Z5730 u39 39) u103 103),Z2757,Z2757⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3866,Z6799,(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),(R Z4961 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2184,(R (R Z5378 u20 20) u100 100),Z2184,Z2184⟩,⟨Z2878,Z5856,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z592 80),Z4240,Z7088,(R u80 Z592 80)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z5035 u12 12) u39 39) u103 103),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2335 45),(R (R Z5486 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3092 124),Z6102,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u80 Z826 80),Z4468,Z7375,(R u80 Z826 80)⟩,⟨(R u29 Z1565 29),(R Z5150 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),Z5604,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3372,(R Z6354 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3661,Z6562,(R Z139 u99 99)⟩,⟨Z1119,(R Z4909 u12 12),Z7705,Z1119⟩,⟨Z1957,Z5309,Z1957,Z1957⟩,⟨Z2778,(R (R (R Z5753 u39 39) u100 100) u103 103),Z2778,Z2778⟩⟩,⟨⟨Z406,(R Z4056 u12 12),Z6842,Z406⟩,⟨Z1335,(R Z4979 u12 12),Z1335,Z1335⟩,⟨Z2238,(R Z5408 u20 20),Z2238,Z2238⟩,⟨(R Z2967 u60 60),Z5966,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4300 u20 20),Z7174,(R u80 Z608 80)⟩,⟨Z1460,(R Z5057 u20 20),Z1460,Z1460⟩,⟨(R u45 Z2383 45),Z5521,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,Z6148,Z3158,Z3158⟩⟩,⟨⟨Z923,Z4520,(R Z7508 u88 88),Z923⟩,⟨Z1606,Z5177,Z1606,Z1606⟩,⟨Z2575,(R (R Z5631 u39 39) u103 103),Z2575,Z2575⟩,⟨Z3458,(R Z6402 u88 88),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z6412,(R u1 Z4 1)⟩,⟨Z930,Z4536,Z7515,Z930⟩,⟨(R u80 Z1644 80),Z5188,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2586 49),Z5648,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3707,Z6608,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1143 u88 88),(R Z4915 u12 12),Z7741,(R Z1143 u88 88)⟩,⟨Z1970,(R Z5318 u20 20),Z1970,Z1970⟩,⟨Z2783,(R (R (R Z5766 u39 39) u100 100) u103 103),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),(R Z4066 u12 12),Z6856,(R u65 Z441 65)⟩,⟨Z1344,(R Z4984 u12 12),Z1344,Z1344⟩,⟨Z2243,(R Z5417 u20 20),Z2243,Z2243⟩,⟨(R u124 Z2973 124),(R Z5982 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z618,Z4314,Z7202,Z618⟩,⟨(R u93 Z1484 93),Z5062,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),Z5530,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3202,Z6162,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3533,(R Z6454 u88 88),(R u65 Z30 65)⟩,⟨Z980,(R Z4584 u100 100),Z7550,Z980⟩,⟨(R Z1759 u100 100),(R (R Z5227 u39 39) u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2651 u20 20),Z5688,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z244,Z3765,Z6654,Z244⟩,⟨Z1172,(R Z4932 u12 12),Z7798,Z1172⟩,⟨(R u72 Z2071 72),(R Z5336 u20 20),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2835,Z5797,Z2835,Z2835⟩⟩,⟨⟨Z506,(R Z4100 u12 12),(R Z6947 u88 88),Z506⟩,⟨Z1363,(R Z5003 u12 12),Z1363,Z1363⟩,⟨(R Z2290 u100 100),Z5443,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3015,Z6018,Z3015,Z3015⟩⟩,⟨⟨Z714,Z4364,Z7250,Z714⟩,⟨(R u29 Z1501 29),Z5100,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z5555,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3268 64),Z6210,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,Z6494,(R u65 Z63 65)⟩,⟨Z1035,(R (R Z4644 u39 39) u103 103),(R Z7635 u88 88),Z1035⟩,⟨(R u35 Z1825 35),Z5256,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2714 113),(R (R Z5717 u39 39) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3830,Z6690,(R u72 Z288 72)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4950 u12 12) u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2157,(R (R (R Z5365 u20 20) u39 39) u103 103),Z2157,Z2157⟩,⟨Z2853,(R (R Z5827 u39 39) u103 103),Z2853,Z2853⟩⟩,⟨⟨Z551,Z4164,Z7009,Z551⟩,⟨Z1408,(R (R (R Z5021 u12 12) u39 39) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R Z5468 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z6070,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4428,(R Z7332 u88 88),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1533 93),Z5137,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z5583,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,Z6264,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z6540,(R u1 Z100 1)⟩,⟨Z1096,Z4714,(R Z7668 u88 88),Z1096⟩,⟨(R u109 Z1906 109),(R (R Z5287 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,Z5736,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z380 72),Z3877,(R Z6821 u88 88),(R u72 Z380 72)⟩,⟨Z1309,(R Z4967 u12 12),Z1309,Z1309⟩,⟨Z2189,(R Z5386 u20 20),Z2189,Z2189⟩,⟨(R (R Z2892 u88 88) u128 128),Z5865,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4262 u20 20),Z7100,(R u80 Z597 80)⟩,⟨(R u124 Z1446 124),(R Z5041 u12 12),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2356 109),Z5494,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6120,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4488,Z7493,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5161,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z5611 u100 100),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3405,Z6370,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3493,Z6424,(R (R u1 Z18 1) u33 33)⟩,⟨Z934,Z4548,Z7525,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5199 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),Z5658,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3716,Z6618,(R u72 Z173 72)⟩,⟨(R Z1147 u88 88),(R Z4920 u12 12),Z7745,(R Z1147 u88 88)⟩,⟨Z1974,(R Z5322 u20 20),Z1974,Z1974⟩,⟨Z2787,(R Z5773 u100 100),Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z4074 u12 12),Z6861,Z459⟩,⟨Z1350,(R Z4989 u12 12),Z1350,Z1350⟩,⟨(R (R Z2265 u12 12) u60 60),Z5422,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z2979,Z5990,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4330 u100 100),Z7207,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z5069,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),Z5535,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3208 u128 128),Z6180,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3542,(R Z6466 u88 88),Z35⟩,⟨Z985,Z4602,(R Z7567 u88 88),Z985⟩,⟨Z1763,Z5231,Z1763,Z1763⟩,⟨(R u124 Z2659 124),Z5696,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z266,Z3794,Z6662,Z266⟩,⟨Z1192,(R (R Z4937 u12 12) u20 20),Z7803,Z1192⟩,⟨(R u45 Z2084 45),(R Z5341 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2839 u103 103),Z5803,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z510,(R Z4108 u12 12),Z6952,Z510⟩,⟨Z1370,(R Z5007 u12 12),Z1370,Z1370⟩,⟨(R u45 Z2307 45),(R Z5454 u100 100),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3023 u60 60),Z6030,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4380,Z7285,(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),Z5111,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2498 49),(R (R Z5561 u39 39) u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3278 64),Z6222,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z6508,(R u65 Z67 65)⟩,⟨Z1039,Z4660,(R Z7641 u88 88),Z1039⟩,⟨Z1829,Z5261,Z1829,Z1829⟩,⟨Z2734,Z5721,Z2734,Z2734⟩⟩,⟨⟨Z298,Z3849,Z6724,Z298⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4954 u12 12),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2171,(R Z5369 u20 20),Z2171,Z2171⟩,⟨(R u64 Z2857 64),(R (R Z5833 u39 39) u103 103),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z558,Z4184,Z7039,Z558⟩,⟨Z1412,(R Z5027 u12 12),Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z5476,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3051,Z6082,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4450,Z7343,(R u80 (R u72 Z817 72) 80)⟩,⟨Z1552,Z5141,Z1552,Z1552⟩,⟨(R u113 Z2519 113),Z5594,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,Z6278,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3641,Z6548,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1107,Z4730,(R Z7679 u88 88),Z1107⟩,⟨Z1937,Z5293,Z1937,Z1937⟩,⟨Z2771,Z5742,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z386 72),Z3882,(R Z6826 u88 88),(R u72 Z386 72)⟩,⟨Z1321,(R (R (R Z4971 u12 12) u39 39) u103 103),Z1321,Z1321⟩,⟨Z2199,(R Z5398 u20 20),Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z5935,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z601,(R (R Z4274 u20 20) u100 100),Z7129,Z601⟩,⟨(R u124 Z1452 124),(R Z5046 u12 12),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2360 109),Z5499,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6128,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4498,Z7499,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z5621,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3427,Z6382,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z6432,(R u65 Z22 65)⟩,⟨(R Z960 u20 20),(R Z4556 u100 100),Z7540,(R Z960 u20 20)⟩,⟨Z1727,Z5211,Z1727,Z1727⟩,⟨(R u113 Z2605 113),(R Z5670 u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z181,Z3732,Z6630,Z181⟩,⟨Z1154,(R Z4924 u12 12),Z7750,Z1154⟩,⟨Z2041,(R Z5327 u20 20),Z2041,Z2041⟩,⟨Z2815,(R Z5781 u100 100),Z2815,Z2815⟩⟩,⟨⟨Z478,(R (R Z4082 u12 12) u100 100),Z6866,Z478⟩,⟨Z1354,(R Z4993 u12 12),Z1354,Z1354⟩,⟨Z2269,Z5430,Z2269,Z2269⟩,⟨(R u124 Z2986 124),Z6002,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z688,Z4336,Z7225,Z688⟩,⟨(R u93 Z1492 93),(R Z5077 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u64 Z2452 64),Z5540,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3237,(R Z6188 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R Z6474 u88 88),(R u1 Z39 1)⟩,⟨Z1018,Z4614,Z7589,Z1018⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5238,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨Z2667,(R Z5708 u100 100),Z2667,Z2667⟩⟩,⟨⟨(R Z270 u8 8),Z3800,Z6674,(R Z270 u8 8)⟩,⟨(R Z1196 u88 88),(R (R Z4941 u12 12) u20 20),Z7808,(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5348 u20 20),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,Z5813,Z2844,Z2844⟩⟩,⟨⟨Z525,(R Z4120 u12 12),(R Z6972 u88 88),Z525⟩,⟨Z1383,(R (R Z5012 u12 12) u100 100),Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z5459,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3029 124),Z6048,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4392 u39 39) u103 103),Z7310,(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),(R (R Z5119 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),Z5567,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,Z6244,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z6516,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4680,(R Z7647 u88 88),(R u29 Z1044 29)⟩,⟨Z1833,Z5267,Z1833,Z1833⟩,⟨Z2750,(R (R Z5726 u39 39) u103 103),Z2750,Z2750⟩⟩,⟨⟨(R Z321 u8 8),Z3856,Z6771,(R Z321 u8 8)⟩,⟨(R u93 Z1281 93),(R (R (R Z4958 u12 12) u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,(R (R (R (R Z5374 u20 20) u39 39) u100 100) u103 103),Z2179,Z2179⟩,⟨Z2867,Z5842,Z2867,Z2867⟩⟩,⟨⟨Z562,Z4212,Z7084,Z562⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R (R Z5031 u12 12) u39 39) u103 103),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2332 45),(R (R Z5482 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3086 124),Z6090,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4462,Z7356,(R u80 (R u72 Z821 72) 80)⟩,⟨(R u29 Z1556 29),Z5146,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),Z5601,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3355,Z6288,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,Z6556,(R u65 Z125 65)⟩,⟨Z1116,(R Z4906 u12 12),Z7691,Z1116⟩,⟨Z1947,Z5302,Z1947,Z1947⟩,⟨Z2775,Z5748,Z2775,Z2775⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4050 u12 12),Z6834,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1328,(R Z4975 u12 12),Z1328,Z1328⟩,⟨Z2234,(R Z5404 u20 20),Z2234,Z2234⟩,⟨Z2946,Z5960,Z2946,Z2946⟩⟩,⟨⟨Z605,(R Z4288 u20 20),Z7148,Z605⟩,⟨(R u124 Z1457 124),(R Z5052 u12 12),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2364 109),Z5510,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6140,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z907 u20 20),Z4510,(R Z7505 u88 88),(R Z907 u20 20)⟩,⟨(R u93 Z1594 93),Z5173,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2556 113),(R (R Z5627 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3454,Z6392,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,Z6440,(R u65 Z26 65)⟩,⟨Z969,(R Z4568 u100 100),Z7544,Z969⟩,⟨(R Z1736 u33 33),Z5217,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2626 u99 99),(R (R Z5681 u39 39) u103 103),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,Z6638,(R u65 Z221 65)⟩,⟨Z1165,(R Z4928 u12 12),Z7757,Z1165⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R (R Z5332 u20 20) u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2822,(R (R Z5791 u39 39) u103 103),Z2822,Z2822⟩⟩,⟨⟨Z495,(R (R (R Z4092 u12 12) u39 39) u103 103),Z6876,Z495⟩,⟨Z1358,(R Z4998 u12 12),Z1358,Z1358⟩,⟨(R u124 Z2278 124),Z5438,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z2990,Z6010,Z2990,Z2990⟩⟩,⟨⟨(R Z695 u16 16),Z4352,(R Z7235 u88 88),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5092 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2474 80),(R Z5547 u100 100),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3261 u128 128),Z6196,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R Z6482 u88 88),(R u1 Z43 1)⟩,⟨Z1025,(R (R Z4630 u39 39) u103 103),Z7608,Z1025⟩,⟨(R u35 Z1821 35),Z5247,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2681,(R Z5712 u100 100),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z284 72),Z3817,Z6681,(R u72 Z284 72)⟩,⟨Z1203,(R (R Z4945 u12 12) u20 20),Z7833,Z1203⟩,⟨Z2150,(R Z5358 u20 20),Z2150,Z2150⟩,⟨(R u64 Z2848 64),(R (R Z5822 u39 39) u103 103),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4144,Z6993,(R Z537 u12 12)⟩,⟨Z1402,(R (R Z5016 u12 12) u100 100),Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R Z5464 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3033 124),(R Z6056 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4416,Z7317,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1529 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2511 113),Z5572,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,Z6250,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,Z6524,(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z4702,(R Z7661 u88 88),(R u93 Z1082 93)⟩,⟨Z1837,Z5278,Z1837,Z1837⟩,⟨Z2759,(R (R Z5731 u39 39) u103 103),Z2759,Z2759⟩⟩,⟨⟨(R u72 Z329 72),Z3868,Z6801,(R u72 Z329 72)⟩,⟨(R u93 Z1293 93),(R Z4962 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2185,(R (R Z5380 u20 20) u100 100),Z2185,Z2185⟩,⟨(R Z2887 u128 128),Z5858,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z593,(R Z4254 u20 20),Z7089,Z593⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z5036 u12 12),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2336 45),(R (R Z5487 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3093 124),Z6106,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z830,Z4472,Z7390,Z830⟩,⟨(R u29 Z1566 29),(R Z5152 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),Z5606,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3373,(R Z6356 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z6564,Z141⟩,⟨Z1120,(R Z4910 u12 12),Z7706,Z1120⟩,⟨Z1962,(R Z5313 u20 20),Z1962,Z1962⟩,⟨Z2779,(R Z5756 u100 100),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4058 u12 12) u20 20),Z6843,(R u1 Z408 1)⟩,⟨Z1336,(R Z4980 u12 12),Z1336,Z1336⟩,⟨(R Z2239 u99 99),(R Z5410 u20 20),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2968 u60 60),Z5968,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4306 u20 20),Z7175,(R u80 Z609 80)⟩,⟨(R u29 Z1470 29),Z5058,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),(R (R Z5524 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3169 64),Z6150,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z924,(R (R Z4524 u39 39) u103 103),(R Z7509 u88 88),Z924⟩,⟨(R u64 Z1613 64),Z5179,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2576 49),Z5637,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,(R Z6404 u88 88),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,Z6418,(R u1 Z5 1)⟩,⟨Z931,Z4538,Z7516,Z931⟩,⟨(R (R Z1654 u88 88) u128 128),Z5189,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z5649,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3708,Z6610,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1144 u88 88),(R Z4916 u12 12),Z7742,(R Z1144 u88 88)⟩,⟨Z1971,(R (R (R Z5319 u20 20) u39 39) u103 103),Z1971,Z1971⟩,⟨Z2784,(R (R (R Z5767 u39 39) u100 100) u103 103),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z446 65),(R Z4069 u12 12),Z6857,(R u65 Z446 65)⟩,⟨Z1347,(R Z4985 u12 12),Z1347,Z1347⟩,⟨Z2244,Z5418,Z2244,Z2244⟩,⟨(R u124 Z2975 124),(R Z5984 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4316,(R Z7203 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z5066,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),(R Z5532 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3205 u128 128),Z6164,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R Z6456 u88 88),(R u65 Z31 65)⟩,⟨Z981,(R Z4588 u100 100),Z7552,Z981⟩,⟨(R Z1760 u100 100),Z5228,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2652 u20 20) u60 60),Z5689,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z247,Z3767,Z6656,Z247⟩,⟨Z1186,(R Z4933 u12 12),Z7799,Z1186⟩,⟨(R u72 Z2072 72),(R Z5338 u20 20),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2836 u103 103),Z5798,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z507,(R Z4102 u12 12),Z6948,Z507⟩,⟨Z1366,(R (R (R Z5004 u12 12) u39 39) u103 103),Z1366,Z1366⟩,⟨(R u45 Z2299 45),(R (R Z5446 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,Z6020,Z3018,Z3018⟩⟩,⟨⟨Z722,Z4374,Z7251,Z722⟩,⟨(R u29 Z1502 29),Z5104,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),Z5558,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3272 64),Z6212,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,Z6496,(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),(R (R Z4648 u39 39) u103 103),(R Z7636 u88 88),(R Z1036 u88 88)⟩,⟨(R u35 Z1826 35),(R Z5258 u100 100),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u113 Z2719 113),Z5718,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3843,Z6694,(R u72 Z289 72)⟩,⟨(R Z1223 u20 20),(R (R Z4951 u12 12) u20 20),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2158,(R Z5366 u20 20),Z2158,Z2158⟩,⟨(R u64 Z2854 64),(R (R Z5828 u39 39) u103 103),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z554,Z4168,Z7011,Z554⟩,⟨Z1409,(R Z5022 u12 12),Z1409,Z1409⟩,⟨(R u109 Z2324 109),(R Z5469 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,Z6074,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z813 80),(R Z4432 u100 100),(R Z7336 u88 88),(R u80 Z813 80)⟩,⟨(R u93 Z1534 93),(R Z5138 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2516 113),Z5586,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,Z6270,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3633,Z6542,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1098,Z4716,(R Z7669 u88 88),Z1098⟩,⟨(R Z1920 u103 103),(R (R Z5288 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,Z5738,Z2768,Z2768⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3879,(R Z6822 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1310,(R Z4968 u12 12),Z1310,Z1310⟩,⟨(R u35 Z2191 35),(R (R (R Z5392 u20 20) u39 39) u103 103),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z2893,Z5868,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z598 80),(R Z4266 u20 20),(R Z7107 u88 88),(R u80 Z598 80)⟩,⟨Z1447,(R Z5042 u12 12),Z1447,Z1447⟩,⟨(R u109 Z2357 109),Z5495,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6122 u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4490,Z7494,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5163,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R Z5615 u100 100),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3413,Z6372,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z6426,(R u65 Z19 65)⟩,⟨Z936,Z4550,Z7526,Z936⟩,⟨Z1712,(R Z5203 u20 20),Z1712,Z1712⟩,⟨(R u49 (R u35 Z2591 35) 49),Z5659,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z175,Z3719,Z6620,Z175⟩,⟨Z1148,(R (R Z4921 u12 12) u20 20),Z7746,Z1148⟩,⟨Z1975,(R Z5323 u20 20),Z1975,Z1975⟩,⟨Z2796,(R Z5774 u100 100),Z2796,Z2796⟩⟩,⟨⟨Z465,(R Z4076 u12 12),Z6863,Z465⟩,⟨Z1351,(R Z4990 u12 12),Z1351,Z1351⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5423 u39 39) u103 103),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z2983 124),Z5992,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4332 u100 100),Z7209,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z5072,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),Z5536,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3209,Z6182,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R Z6468 u88 88),(R u1 Z36 1)⟩,⟨Z986,Z4604,(R Z7570 u88 88),Z986⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z5233,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨Z2661,Z5697,Z2661,Z2661⟩⟩,⟨⟨Z267,Z3795,Z6664,Z267⟩,⟨Z1193,(R (R Z4938 u12 12) u20 20),Z7804,Z1193⟩,⟨(R u45 Z2090 45),(R (R Z5342 u20 20) u100 100),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2840,Z5805,Z2840,Z2840⟩⟩,⟨⟨Z511,(R Z4114 u12 12),Z6953,Z511⟩,⟨Z1380,(R Z5008 u12 12),Z1380,Z1380⟩,⟨(R u45 Z2312 45),(R (R Z5456 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3025,Z6034,Z3025,Z3025⟩⟩,⟨⟨(R Z747 u16 16),(R Z4384 u100 100),Z7307,(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),Z5113,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2499 49),(R (R Z5562 u39 39) u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3279 64),Z6224,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,Z6510,(R u65 Z68 65)⟩,⟨(R Z1040 u88 88),Z4668,(R Z7644 u88 88),(R Z1040 u88 88)⟩,⟨Z1830,Z5263,Z1830,Z1830⟩,⟨Z2742,Z5723,Z2742,Z2742⟩⟩,⟨⟨Z300,Z3852,Z6757,Z300⟩,⟨Z1254,(R Z4955 u12 12),Z1254,Z1254⟩,⟨Z2176,(R Z5371 u20 20),Z2176,Z2176⟩,⟨(R u64 Z2858 64),(R (R Z5834 u39 39) u103 103),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z559,Z4188,Z7042,Z559⟩,⟨Z1413,(R Z5028 u12 12),Z1413,Z1413⟩,⟨Z2329,Z5477,Z2329,Z2329⟩,⟨(R u124 Z3080 124),Z6084,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4452,Z7346,(R u80 (R u72 Z818 72) 80)⟩,⟨Z1553,Z5142,Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R Z5598 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,Z6280,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z6550,(R u65 Z115 65)⟩,⟨Z1108,Z4732,(R Z7680 u88 88),Z1108⟩,⟨Z1940,Z5294,Z1940,Z1940⟩,⟨Z2772,Z5743,Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3883,Z6829,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1322,(R Z4972 u12 12),Z1322,Z1322⟩,⟨(R u35 Z2209 35),(R Z5399 u20 20),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u113 Z2933 113),Z5954,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4276 u20 20) u100 100),Z7130,(R u80 Z602 80)⟩,⟨(R u124 Z1454 124),(R Z5047 u12 12),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2361 109),Z5502,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6130,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z883,Z4500,(R Z7501 u88 88),Z883⟩,⟨(R u93 Z1591 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),Z5624,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3430,Z6384,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,Z6434,(R u65 Z23 65)⟩,⟨Z962,(R (R (R Z4558 u39 39) u100 100) u103 103),Z7541,Z962⟩,⟨(R Z1733 u33 33),(R Z5212 u100 100),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2612 113),(R (R Z5672 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3733,Z6632,(R u72 Z184 72)⟩,⟨Z1155,(R Z4925 u12 12),Z7751,Z1155⟩,⟨Z2042,(R Z5328 u20 20),Z2042,Z2042⟩,⟨Z2817,(R Z5782 u100 100),Z2817,Z2817⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4084 u12 12) u100 100),Z6871,(R Z483 u12 12)⟩,⟨Z1355,(R (R (R Z4994 u12 12) u39 39) u103 103),Z1355,Z1355⟩,⟨(R u124 Z2271 124),Z5432,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z2987 124),Z6004,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z689,(R (R Z4338 u39 39) u103 103),(R Z7227 u88 88),Z689⟩,⟨(R u93 Z1493 93),(R Z5083 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),Z5541,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3258 u128 128),Z6190,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R Z6476 u88 88),(R u1 Z40 1)⟩,⟨Z1019,Z4616,Z7590,Z1019⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z5240,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R u124 Z2669 124),(R (R (R Z5709 u39 39) u100 100) u103 103),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 Z275 72),Z3811,Z6676,(R u72 Z275 72)⟩,⟨(R Z1197 u88 88),(R (R (R Z4942 u12 12) u20 20) u100 100),Z7810,(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5351 u20 20),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2845 64),(R (R Z5818 u39 39) u103 103),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z528,(R Z4126 u20 20),(R Z6974 u88 88),Z528⟩,⟨Z1394,(R (R (R (R Z5013 u12 12) u39 39) u100 100) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2316 109),Z5460,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3030 124),Z6050,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z767,Z4401,Z7312,Z767⟩,⟨(R u29 Z1510 29),Z5122,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2508 113),Z5568,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,(R Z6246 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3613,Z6518,Z87⟩,⟨(R u93 Z1070 93),Z4688,(R Z7648 u88 88),(R u93 Z1070 93)⟩,⟨Z1834,(R (R (R Z5269 u39 39) u100 100) u103 103),Z1834,Z1834⟩,⟨Z2754,(R (R Z5727 u39 39) u103 103),Z2754,Z2754⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3857,Z6796,(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),(R Z4959 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,(R (R Z5375 u20 20) u100 100),Z2182,Z2182⟩,⟨Z2869,Z5846,Z2869,Z2869⟩⟩,⟨⟨Z563,(R (R Z4224 u39 39) u103 103),Z7085,Z563⟩,⟨(R (R Z1436 u12 12) u60 60),(R (R (R Z5032 u12 12) u39 39) u103 103),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u45 Z2333 45),(R (R Z5483 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3087 124),Z6092,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 Z822 80),Z4464,Z7370,(R u80 Z822 80)⟩,⟨(R u29 Z1557 29),Z5147,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),Z5602,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,Z6350,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z6558,(R u65 Z126 65)⟩,⟨Z1117,(R Z4907 u12 12),Z7692,Z1117⟩,⟨Z1950,Z5306,Z1950,Z1950⟩,⟨Z2776,Z5749,Z2776,Z2776⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4052 u12 12),Z6840,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1330,(R Z4977 u12 12),Z1330,Z1330⟩,⟨(R Z2236 u99 99),(R Z5406 u20 20),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2953,Z5962,Z2953,Z2953⟩⟩,⟨⟨Z606,(R Z4294 u20 20),Z7154,Z606⟩,⟨(R u124 Z1458 124),(R Z5053 u12 12),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2365 109),(R (R Z5513 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6142,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z920,Z4512,(R Z7506 u88 88),Z920⟩,⟨(R u93 Z1595 93),Z5174,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2557 113),(R (R Z5628 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3455,Z6394,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,Z6444,(R u65 Z27 65)⟩,⟨Z971,(R Z4569 u100 100),Z7546,Z971⟩,⟨(R Z1737 u33 33),Z5218,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2628,(R (R Z5682 u39 39) u103 103),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z6640,(R u65 Z226 65)⟩,⟨Z1167,(R (R (R Z4929 u12 12) u39 39) u103 103),Z7760,Z1167⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5333 u20 20),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2828,(R (R Z5792 u39 39) u103 103),Z2828,Z2828⟩⟩,⟨⟨Z498,(R Z4094 u12 12),Z6887,Z498⟩,⟨Z1359,(R Z5000 u12 12),Z1359,Z1359⟩,⟨(R u124 Z2280 124),Z5439,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z2991,Z6012,Z2991,Z2991⟩⟩,⟨⟨Z696,Z4354,Z7242,Z696⟩,⟨(R u93 Z1497 93),Z5093,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2476 80),(R Z5550 u100 100),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3263,Z6202,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z6484 u88 88),(R u1 Z44 1)⟩,⟨Z1029,(R (R Z4632 u39 39) u103 103),Z7614,Z1029⟩,⟨(R u35 Z1822 35),Z5251,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u49 Z2682 49),(R Z5713 u100 100),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3818,Z6682,(R u72 Z285 72)⟩,⟨Z1205,(R (R Z4946 u12 12) u20 20),Z7835,Z1205⟩,⟨Z2151,(R Z5359 u20 20),Z2151,Z2151⟩,⟨(R u64 Z2849 64),(R (R Z5823 u39 39) u103 103),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z541,(R Z4152 u100 100),Z6994,Z541⟩,⟨Z1405,(R (R Z5017 u12 12) u100 100),Z1405,Z1405⟩,⟨(R u109 Z2320 109),(R (R (R Z5465 u39 39) u100 100) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3034 124),Z6058,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4422,Z7318,(R u80 Z807 80)⟩,⟨(R u93 Z1530 93),Z5133,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),Z5573,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3323,Z6252,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,Z6526,(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z4704,(R Z7662 u88 88),(R u93 Z1083 93)⟩,⟨Z1838,Z5280,Z1838,Z1838⟩,⟨Z2760,Z5732,Z2760,Z2760⟩⟩,⟨⟨(R u72 Z332 72),Z3874,Z6810,(R u72 Z332 72)⟩,⟨(R u93 Z1299 93),(R Z4964 u12 12),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2186,(R (R Z5381 u20 20) u100 100),Z2186,Z2186⟩,⟨(R (R Z2888 u88 88) u128 128),Z5859,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z594,(R Z4256 u20 20),Z7090,Z594⟩,⟨Z1440,(R Z5037 u12 12),Z1440,Z1440⟩,⟨(R u45 Z2337 45),Z5489,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3094 124),Z6108,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4476 u100 100),(R Z7489 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5156 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),Z5607,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,Z6358,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3689,Z6602,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1121,(R (R Z4911 u12 12) u100 100),Z7713,Z1121⟩,⟨Z1963,(R Z5314 u20 20),Z1963,Z1963⟩,⟨Z2780,(R (R (R Z5762 u39 39) u100 100) u103 103),Z2780,Z2780⟩⟩,⟨⟨Z429,(R (R Z4060 u12 12) u20 20),Z6844,Z429⟩,⟨Z1341,(R (R Z4981 u12 12) u100 100),Z1341,Z1341⟩,⟨(R Z2240 u99 99),(R Z5411 u20 20),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z2969 u60 60),Z5974,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 Z610 80),(R Z4308 u20 20),Z7177,(R u80 Z610 80)⟩,⟨(R u29 Z1474 29),Z5059,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),Z5526,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3173 64),Z6154,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z925,Z4528,(R Z7510 u88 88),Z925⟩,⟨(R u64 Z1624 64),Z5181,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2577 49),Z5638,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3462,Z6406,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,Z6420,(R u1 Z6 1)⟩,⟨Z932,Z4540,Z7523,Z932⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5193 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z5654,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3710,Z6614,(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1145 u88 88),(R Z4917 u12 12),Z7743,(R Z1145 u88 88)⟩,⟨Z1972,(R Z5320 u20 20),Z1972,Z1972⟩,⟨Z2785,(R Z5770 u100 100),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),(R Z4070 u12 12),Z6858,(R u65 Z447 65)⟩,⟨Z1348,(R Z4986 u12 12),Z1348,Z1348⟩,⟨Z2247,Z5420,Z2247,Z2247⟩,⟨(R u124 Z2976 124),Z5986,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,Z7204,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5067,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z5533,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3206 u128 128),Z6170,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,(R Z6462 u88 88),(R u65 Z32 65)⟩,⟨Z983,(R (R Z4590 u39 39) u103 103),Z7554,Z983⟩,⟨(R Z1761 u100 100),Z5229,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2653 u20 20) u60 60),Z5693,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z255,Z3774,Z6658,Z255⟩,⟨Z1187,(R Z4935 u12 12),Z7800,Z1187⟩,⟨(R u72 Z2076 72),(R Z5339 u20 20),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R Z2837 u103 103),Z5801,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z508,(R Z4104 u12 12),Z6949,Z508⟩,⟨Z1368,(R Z5005 u12 12),Z1368,Z1368⟩,⟨(R u45 Z2300 45),Z5449,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3020 u60 60),Z6022,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z724,Z4377,Z7265,Z724⟩,⟨(R u29 Z1503 29),(R (R Z5107 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2492 49),(R (R Z5559 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3273 64),Z6214,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3586,Z6502,(R u65 Z65 65)⟩,⟨(R Z1037 u88 88),Z4652,(R Z7638 u88 88),(R Z1037 u88 88)⟩,⟨(R u35 Z1827 35),Z5259,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u113 Z2720 113),Z5719,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z291,Z3847,Z6704,Z291⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4952 u12 12),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2159,(R Z5367 u20 20),Z2159,Z2159⟩,⟨(R u64 Z2855 64),(R (R Z5830 u39 39) u103 103),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z556,Z4172,Z7017,Z556⟩,⟨Z1410,(R Z5023 u12 12),Z1410,Z1410⟩,⟨(R u109 Z2325 109),(R (R Z5473 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,Z6078,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R Z4440 u39 39) u103 103),(R Z7338 u88 88),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u93 Z1535 93),Z5139,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),(R (R Z5590 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3333,Z6272,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,Z6544,(R u1 Z102 1)⟩,⟨Z1101,Z4718,(R Z7670 u88 88),Z1101⟩,⟨Z1924,(R (R Z5290 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2769,Z5739,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z383 72),Z3880,(R Z6823 u88 88),(R u72 Z383 72)⟩,⟨Z1315,(R (R Z4969 u12 12) u100 100),Z1315,Z1315⟩,⟨(R u35 Z2197 35),(R (R (R Z5395 u20 20) u39 39) u103 103),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u49 Z2895 49),Z5871,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z599,(R Z4270 u20 20),(R Z7110 u88 88),Z599⟩,⟨(R u124 Z1448 124),(R Z5043 u12 12),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2358 109),Z5497,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3102 124),(R Z6124 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4494,Z7495,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),Z5164,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),(R Z5616 u100 100),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3417,Z6374,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,Z6428,(R u65 Z20 65)⟩,⟨(R Z957 u20 20),Z4552,Z7528,(R Z957 u20 20)⟩,⟨Z1723,Z5208,Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z5662,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3725,Z6622,(R u72 Z178 72)⟩,⟨Z1149,(R Z4922 u12 12),Z7748,Z1149⟩,⟨Z1976,(R Z5325 u20 20),Z1976,Z1976⟩,⟨Z2809,(R Z5777 u100 100),Z2809,Z2809⟩⟩,⟨⟨Z466,(R Z4078 u12 12),Z6864,Z466⟩,⟨Z1352,(R Z4991 u12 12),Z1352,Z1352⟩,⟨(R (R Z2267 u12 12) u60 60),Z5426,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z2984 124),Z5998,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4333,Z7216,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5074 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),Z5537,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3211,Z6184,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R Z6470 u88 88),(R u1 Z37 1)⟩,⟨Z988,Z4606,(R Z7571 u88 88),Z988⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z5234,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨(R u124 Z2663 124),Z5701,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z268 u8 8),Z3797,Z6666,(R Z268 u8 8)⟩,⟨Z1194,(R (R Z4939 u12 12) u20 20),Z7805,Z1194⟩,⟨(R u109 Z2110 109),(R Z5346 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z5806,Z2841,Z2841⟩⟩,⟨⟨Z512,(R Z4116 u12 12),Z6956,Z512⟩,⟨Z1381,(R Z5010 u12 12),Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z5457,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3026 124),Z6038,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4388,(R Z7308 u88 88),(R Z748 u16 16)⟩,⟨(R u29 Z1507 29),Z5114,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R (R Z5564 u39 39) u103 103),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨(R u64 Z3280 64),Z6228,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,Z6512,(R u65 Z69 65)⟩,⟨(R Z1041 u88 88),Z4672,(R Z7645 u88 88),(R Z1041 u88 88)⟩,⟨Z1831,Z5264,Z1831,Z1831⟩,⟨Z2748,Z5724,Z2748,Z2748⟩⟩,⟨⟨Z314,Z3854,Z6766,Z314⟩,⟨(R u29 Z1255 29),(R (R Z4956 u12 12) u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2177,(R Z5372 u20 20),Z2177,Z2177⟩,⟨Z2859,(R (R Z5837 u39 39) u103 103),Z2859,Z2859⟩⟩,⟨⟨Z560,(R Z4190 u20 20),Z7082,Z560⟩,⟨Z1414,(R (R (R Z5029 u12 12) u39 39) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2330 45),Z5479,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3081 124),Z6086,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4454,Z7354,(R u80 Z819 80)⟩,⟨(R u29 Z1554 29),Z5143,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,Z5599,Z2522,Z2522⟩,⟨Z3352,Z6284,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z6552,(R u65 Z116 65)⟩,⟨Z1111,(R Z4904 u12 12),Z7689,Z1111⟩,⟨Z1943,Z5298,Z1943,Z1943⟩,⟨Z2773,Z5745,Z2773,Z2773⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3885,Z6832,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1323,(R Z4973 u12 12),Z1323,Z1323⟩,⟨Z2212,(R Z5402 u20 20),Z2212,Z2212⟩,⟨(R u113 Z2934 113),Z5956,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z603 80),(R (R (R Z4282 u20 20) u39 39) u103 103),Z7131,(R u80 Z603 80)⟩,⟨(R u124 Z1455 124),(R Z5049 u12 12),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2362 109),Z5504,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6132,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z904 u20 20),Z4506,(R Z7502 u88 88),(R Z904 u20 20)⟩,⟨(R u93 Z1592 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2554 113),(R (R Z5625 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3451,Z6386,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,Z6436,(R u65 Z24 65)⟩,⟨Z967,(R (R (R Z4560 u39 39) u100 100) u103 103),Z7542,Z967⟩,⟨(R Z1734 u33 33),Z5213,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2614 113),Z5675,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3756,Z6634,(R Z191 u100 100)⟩,⟨Z1158,(R Z4926 u12 12),Z7752,Z1158⟩,⟨Z2044,(R Z5329 u20 20),Z2044,Z2044⟩,⟨Z2818,(R Z5788 u100 100),Z2818,Z2818⟩⟩,⟨⟨Z489,(R Z4088 u12 12),Z6872,Z489⟩,⟨Z1356,(R Z4995 u12 12),Z1356,Z1356⟩,⟨Z2272,Z5434,Z2272,Z2272⟩,⟨(R u124 Z2988 124),Z6006,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4340 u39 39) u103 103),(R Z7233 u88 88),(R Z692 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5084 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2468 80),(R (R (R Z5543 u39 39) u100 100) u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3259 u128 128),Z6192,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R Z6478 u88 88),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z4624 u39 39) u103 103),Z7605,Z1023⟩,⟨(R u35 Z1819 35),Z5242,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u124 Z2672 124),(R Z5710 u100 100),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u72 Z276 72),Z3813,Z6678,(R u72 Z276 72)⟩,⟨(R Z1198 u88 88),(R (R Z4943 u12 12) u20 20),Z7824,(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5352 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,(R (R Z5819 u39 39) u103 103),Z2846,Z2846⟩⟩,⟨⟨Z531,Z4133,(R Z6975 u88 88),Z531⟩,⟨Z1395,(R (R Z5014 u12 12) u100 100),Z1395,Z1395⟩,⟨(R u109 Z2317 109),Z5462,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3031 124),Z6052,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z768,Z4404,Z7313,Z768⟩,⟨(R u93 Z1527 93),Z5123,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2509 113),Z5570,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,(R Z6247 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z6520,Z88⟩,⟨(R u93 Z1076 93),Z4694,(R Z7649 u88 88),(R u93 Z1076 93)⟩,⟨Z1835,(R Z5272 u100 100),Z1835,Z1835⟩,⟨Z2756,(R (R Z5728 u39 39) u103 103),Z2756,Z2756⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3861,Z6798,(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),(R Z4960 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2183,(R (R Z5377 u20 20) u100 100),Z2183,Z2183⟩,⟨Z2872,Z5848,Z2872,Z2872⟩⟩,⟨⟨Z564,Z4236,Z7087,Z564⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z5034 u12 12) u39 39) u103 103),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2334 45),(R (R Z5484 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3088 124),Z6094,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4466,Z7371,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1564 29),(R Z5148 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z5603,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,Z6352,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,Z6560,(R u65 Z128 65)⟩,⟨Z1118,(R Z4908 u12 12),Z7694,Z1118⟩,⟨Z1956,Z5308,Z1956,Z1956⟩,⟨Z2777,Z5752,Z2777,Z2777⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4054 u12 12),Z6841,(R (R u72 Z402 72) u88 88)⟩,⟨Z1332,(R Z4978 u12 12),Z1332,Z1332⟩,⟨(R Z2237 u99 99),(R Z5407 u20 20),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2965,Z5964,Z2965,Z2965⟩⟩,⟨⟨Z607,(R Z4296 u20 20),Z7165,Z607⟩,⟨(R u124 Z1459 124),(R Z5056 u12 12),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2382,Z5516,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6146,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z921,(R Z4516 u100 100),(R Z7507 u88 88),Z921⟩,⟨Z1604,Z5176,Z1604,Z1604⟩,⟨(R u113 Z2558 113),(R (R Z5630 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3456,Z6396,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R Z6450 u88 88),(R u65 Z28 65)⟩,⟨Z972,(R Z4572 u100 100),Z7547,Z972⟩,⟨Z1755,Z5224,Z1755,Z1755⟩,⟨(R Z2649 u60 60),(R (R Z5683 u39 39) u103 103),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z6641,(R u65 Z232 65)⟩,⟨Z1169,(R Z4930 u12 12),Z7761,Z1169⟩,⟨(R Z2056 u8 8),(R Z5334 u20 20),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2831,(R (R Z5794 u39 39) u103 103),Z2831,Z2831⟩⟩,⟨⟨Z501,(R Z4096 u12 12),Z6918,Z501⟩,⟨Z1360,(R Z5001 u12 12),Z1360,Z1360⟩,⟨(R u124 Z2284 124),Z5441,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z2997,Z6014,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z708 80),Z4356,Z7246,(R u80 Z708 80)⟩,⟨(R u93 Z1499 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2479 80),(R (R Z5551 u39 39) u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u64 Z3266 64),Z6204,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z6486 u88 88),(R u1 Z45 1)⟩,⟨Z1030,(R (R Z4636 u39 39) u103 103),Z7625,Z1030⟩,⟨(R u35 Z1823 35),Z5253,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u49 Z2687 49),(R Z5715 u100 100),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3821,Z6683,(R u72 Z286 72)⟩,⟨Z1210,(R (R Z4947 u12 12) u20 20),Z7844,Z1210⟩,⟨Z2152,(R Z5362 u20 20),Z2152,Z2152⟩,⟨Z2850,(R (R Z5824 u39 39) u103 103),Z2850,Z2850⟩⟩,⟨⟨Z546,Z4156,Z6995,Z546⟩,⟨Z1406,(R (R Z5019 u12 12) u100 100),Z1406,Z1406⟩,⟨(R u109 Z2321 109),(R Z5466 u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3035 124),Z6062,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4424,(R Z7320 u88 88),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u93 Z1531 93),Z5134,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z5576,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,Z6256,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3619,Z6528,(R u35 (R u1 Z92 1) 35)⟩,⟨Z1091,Z4706,(R Z7663 u88 88),Z1091⟩,⟨(R (R Z1894 u33 33) u39 39),Z5281,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2762,Z5733,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z334 72),Z3875,Z6811,(R u72 Z334 72)⟩,⟨Z1304,(R Z4965 u12 12),Z1304,Z1304⟩,⟨Z2187,(R Z5383 u20 20),Z2187,Z2187⟩,⟨(R (R Z2890 u88 88) u128 128),Z5862,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z595,(R Z4258 u20 20),Z7092,Z595⟩,⟨Z1442,(R Z5038 u12 12),Z1442,Z1442⟩,⟨(R u45 Z2338 45),Z5490,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3098 124),Z6114,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4482 u39 39) u103 103),Z7490,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),(R Z5608 u100 100),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3382,Z6360,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3690,Z6604,(R (R Z163 u8 8) u12 12)⟩,⟨Z1140,(R Z4912 u12 12),Z7715,Z1140⟩,⟨Z1966,(R Z5316 u20 20),Z1966,Z1966⟩,⟨Z2781,(R (R (R Z5763 u39 39) u100 100) u103 103),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),(R Z4062 u12 12),Z6845,(R u65 Z434 65)⟩,⟨Z1342,(R Z4982 u12 12),Z1342,Z1342⟩,⟨(R Z2241 u99 99),(R Z5413 u20 20),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z2970 u60 60),Z5978,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z611,(R Z4310 u20 20),Z7185,Z611⟩,⟨(R u29 Z1477 29),Z5060,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z5527,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3183,Z6156,Z3183,Z3183⟩⟩,⟨⟨Z926,Z4532,Z7512,Z926⟩,⟨(R Z1627 u16 16),Z5182,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z5642,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,⟨Z3463,Z6408,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37001 ok37001)
