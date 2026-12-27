import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s35814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 1062950678270148646) (lf 57349)) (node (lf 99517816152213) (lf 1135019264605519939) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 9297978767246163886132) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372026984762366017710) (lf 1130511269750145062) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 385039) (lf 3285391) (lf 9076843028238220197958) (lf 385039)) (node (lf 2056381) (lf 6715398561528040243240) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 9298077847537477845046) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 90162369495048) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 55528357437477) (lf 94564442988588) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377215173) (lf 7895990184446622285868) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 7896161336625625464904) (lf 7852564549) (lf 7852564549)) (node (lf 141303956283625) (lf 1062931982679457804) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15771984011) (lf 1080971125167358006) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 7822230230848925761582) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 1117024657037197408) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195139) (lf 1044936278686892054) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3457357) (lf 107764488208452) (lf 1335443)) (node (lf 1499191) (lf 1144030866671910996) (lf 1499191) (lf 1499191)) (node (lf 12617969311018801217558) (lf 9371846808334429126708) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 141303419363565) (lf 138004682702958) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295408787) (lf 3424633) (lf 140753461166160) (lf 14295408787)) (node (lf 1548469) (lf 9297978760649094119464) (lf 1548469) (lf 1548469)) (node (lf 8389369933) (lf 1144014369366736950) (lf 8389369933) (lf 8389369933)) (node (lf 69826975260759) (lf 1044925280483049480) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1368103) (lf 107214061174830) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 7527091331768779194412) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 9372026963314640552008) (lf 7047274567) (lf 7047274567)) (node (lf 1024123) (lf 140753461166092) (lf 1024123) (lf 1024123))) (node (node (lf 1433647) (lf 117660831105088) (lf 1433647) (lf 1433647)) (node (lf 5033746447) (lf 900815587818078254) (lf 5033746447) (lf 5033746447)) (node (lf 62129722466349) (lf 138004279394312) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244301) (lf 8707836062781040951318) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 140751985377368) (lf 13221798021)) (node (lf 100617327796375) (lf 131948912312387) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 9150548929844295155764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662547) (lf 138001997496390) (lf 16443662547) (lf 16443662547))) (node (node (lf 100065692762246) (lf 3441023) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819292335) (lf 9371846801737359360040) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1080976068271767616) (lf 827459) (lf 827459)) (node (lf 136905775440087) (lf 134152767569928) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 6715398561535624495238) (lf 1135002771931029550) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874309) (lf 7527172396562072010796) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1135019264605683788) (lf 16577781927) (lf 16577781927)) (node (lf 141304224653533) (lf 118753162035214) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1071961176664260774) (lf 139648916504640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078755400) (lf 7822338317239982850094) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091565) (lf 137999849668622) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309861) (lf 891813892295540772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899282953) (lf 3490145) (lf 140750642348100) (lf 4899282953)) (node (lf 1116994424628740264) (lf 1144046259834699888) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 103972048137830297584173128) (lf 100062001102902) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434676557187077582389332) (lf 1130538760896692312) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14765490324) (lf 1116999921246863400) (lf 14765490324) (lf 14765490324)) (node (lf 1630403) (lf 9150548923247225389096) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 136347495694400) (lf 1892515) (lf 1892515)) (node (lf 2039929) (lf 130849266335752) (lf 2039929) (lf 2039929))) (node (node (lf 12416524453) (lf 1116991671687995444) (lf 12416524453) (lf 12416524453)) (node (lf 127556839325892) (lf 9371900847131911159852) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751456828358694338600) (lf 1144030862041153620) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 9445881521099734106302) (lf 891794095449096212) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12282405043) (lf 1144024264971190339) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 9298122879135705120814) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826572574767) (lf 140754333892628) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391797) (lf 140748494864420) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1062940778772955174) (lf 1106053)) (node (lf 134702859493557) (lf 963886874261880899) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406036) (lf 954862082686713908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144045712696983726) (lf 1130531060959739942) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5570207763) (lf 3482023) (lf 1044953867785797712) (lf 5570207763)) (node (lf 1466539) (lf 783718700582027304) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 8855392018564662329398) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618382004) (lf 12348145672) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 88255274378863047984037892) (lf 1135001675037114412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 6715425585324827770924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 9298113886230101524552) (lf 16443580645) (lf 16443580645)) (node (lf 136905641238713) (lf 101166210138124) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 59926403915789) (lf 1135014320695902262) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 9150395804158429397038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 1144052852273938528) (lf 16040960235) (lf 16040960235)) (node (lf 3326211) (lf 1107986673470193686) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3539279) (lf 140750643200068) (lf 872488965)) (node (lf 65425170161703) (lf 1080981569252753494) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881943) (lf 8855355988668131672116) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248952559) (lf 891820486613844036) (lf 17248952559) (lf 17248952559))) (node (node (lf 954862087049461892) (lf 3187075) (lf 1153052360986968152) (lf 954862087049461892)) (node (lf 2072765) (lf 963862685005905960) (lf 2072765) (lf 2072765)) (node (lf 16980353229) (lf 9298276005921082507318) (lf 16980353229) (lf 16980353229)) (node (lf 113039213253971786519593046) (lf 101166210138120) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 88858040197222780681601030) (lf 963865988708352046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 9150404810258172526636) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 954875277631717452) (lf 7449927719) (lf 7449927719)) (node (lf 2089211) (lf 101166075904014) (lf 2089211) (lf 2089211))) (node (node (lf 61026049777679) (lf 13087014976) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504246260973486094) (lf 95663954591790) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 68726792233005) (lf 138005219033096) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408153) (lf 8781713111068560949270) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 1108015263054217324) (lf 2617319431)) (node (lf 135801968320663) (lf 138546787385379) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 1116991671688233012) (lf 5973401685) (lf 5973401685)) (node (lf 2007157) (lf 1130534361642156102) (lf 2007157) (lf 2007157))) (node (node (lf 117659959222406) (lf 13086752803) (lf 117659959222406) (lf 117659959222406)) (node (lf 175926223028284) (lf 8855355982071061905448) (lf 175926223028284) (lf 175926223028284)) (node (lf 942187) (lf 963886874261880896) (lf 942187) (lf 942187)) (node (lf 140204310421687) (lf 972885277557686280) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8486322024707295297670) (lf 107214463828020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 7822338316140471222316) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 9372026965513663807564) (lf 66528037642343) (lf 66528037642343)) (node (lf 9445872513899808129212) (lf 1071975465952673806) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1433769) (lf 918844288233209928) (lf 1433769) (lf 1433769)) (node (lf 7718232147) (lf 9150503890549486485550) (lf 7718232147) (lf 7718232147)) (node (lf 139104127393965) (lf 16844980238) (lf 139104127393965) (lf 139104127393965)) (node (lf 3260711) (lf 1062950678135930916) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13557383307) (lf 3195235) (lf 1153049061109858372) (lf 13557383307)) (node (lf 136351858458792) (lf 1144050657881211000) (lf 136351858458792) (lf 136351858458792)) (node (lf 136903762026697) (lf 1144014369366474806) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104933028083) (lf 1130538761970434152) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 19193643022) (lf 878300894926897196) (lf 19193643022) (lf 19193643022)) (node (lf 46734412161093) (lf 1116985074618466344) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1135039055815114816) (lf 1990851) (lf 1990851)) (node (lf 66528306077785) (lf 1062977062656868360) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1044936279962468516) (lf 1144021519816441908) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 9298122878036193493036) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 9372062998708729348180) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304359002361) (lf 828752501456273430) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 16308953267) (lf 954875284275494988) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 1135002771931267118) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449960495) (lf 140754333909014) (lf 7449960495) (lf 7449960495)) (node (lf 3408183) (lf 1153049058962374692) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 9002983976757023670310) (lf 1597573)) (node (lf 103915996881045) (lf 1080980469741125716) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1116991671687970868) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 1130538757541249062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 3309941) (lf 1062977062656868432) (lf 14161191059)) (node (lf 1548349) (lf 7527082322370501181480) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 963870382258569270) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 101165136265224) (lf 2023543) (lf 2023543))) (node (node (lf 125906229469349) (lf 1144008871808360492) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 7822230229749414133804) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 9150548940839411433544) (lf 15906676933) (lf 15906676933)) (node (lf 141303956054201) (lf 17181376524) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11068532865973856059404) (lf 109964249595968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 120960038027460) (lf 7527091332868290822190) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943787) (lf 137998775795720) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 8560172038198548529174) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 1071965575314260038) (lf 1409392645)) (node (lf 93696104730988573316399126) (lf 1117010368419266646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 7896161325630509187124) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248952553) (lf 1130531062973005892) (lf 17248952553) (lf 17248952553))) (node (node (lf 188423) (lf 3416479) (lf 1153052362060709992) (lf 188423)) (node (lf 532543) (lf 1144006672785080360) (lf 532543) (lf 532543)) (node (lf 17047478486) (lf 109957605818432) (lf 17047478486) (lf 17047478486)) (node (lf 113039213253971785714155574) (lf 1107976775717404680) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 100617059377319) (lf 107214061436974) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 918828887084367916) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 9371900864724097204300) (lf 16040927463) (lf 16040927463)) (node (lf 68727329366109) (lf 1071947978161569806) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11142328850567594852366) (lf 131954482479168) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510223437) (lf 1144009971319963694) (lf 6510223437) (lf 6510223437)) (node (lf 110016824868412175078228012) (lf 16845832204) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3408159) (lf 1153052356557783062) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 891820483728162884) (lf 2617434119)) (node (lf 9076626847213796245654) (lf 139646433230915) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 9298239976024551850036) (lf 8120901719) (lf 8120901719)) (node (lf 68727329415221) (lf 138003205521488) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5972860937) (lf 107213658521640) (lf 5972860937) (lf 5972860937)) (node (lf 21475369022) (lf 7896161319033439420456) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 1135023662652096576) (lf 1892581) (lf 1892581)) (node (lf 140204310192311) (lf 108857020432392) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57727112241161) (lf 918841538447507508) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 9150503889449974857772) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731139051561) (lf 963886874932985940) (lf 57731139051561) (lf 57731139051561)) (node (lf 1720444884832141374) (lf 140753461166094) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 16174653609) (lf 109957605818435) (lf 16174653609) (lf 16174653609)) (node (lf 16309199059) (lf 954858784957300782) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368015970476) (lf 138005219033102) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3375405) (lf 891802891542118436) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9887797121270128132100) (lf 3178857) (lf 1044943972181082182) (lf 9887797121270128132100)) (node (lf 516147) (lf 6641602578033813061672) (lf 516147) (lf 516147)) (node (lf 136354006221000) (lf 9150485880549023481910) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664576181) (lf 1130538762238869612) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 352291) (lf 900814488306475052) (lf 352291) (lf 352291)) (node (lf 97926681115943860034904130) (lf 9298239969427482083368) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 1144052852273938496) (lf 1876069) (lf 1876069)) (node (lf 136905775554793) (lf 1108015258624950280) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7181017131) (lf 900827140072210486) (lf 7181017131) (lf 7181017131)) (node (lf 15772246155) (lf 1135001672419639340) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803273) (lf 1135024762163822678) (lf 136905372803273) (lf 136905372803273)) (node (lf 1157564759124410608) (lf 1153011674626949142) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 64325524299813) (lf 112161125564492) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704738771155) (lf 9298276001523035996206) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735787) (lf 137999715794980) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391803) (lf 1153051257985663012) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 9076861025044543668262) (lf 1597575)) (node (lf 9002857885867424759956) (lf 1117009268907638868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 900818887963639860) (lf 65426915254295) (lf 65426915254295)) (node (lf 1657386792662171728) (lf 16845832272) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3556941843) (lf 3277175) (lf 1071986461069115472) (lf 3556941843)) (node (lf 4094074925) (lf 7379517376979811090472) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 9371909859828724056118) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511271) (lf 101166075904008) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 8412526040113757855906) (lf 819750800632234030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118210990497927) (lf 9150395803058917769260) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 1117002666804510792) (lf 15369543845) (lf 15369543845)) (node (lf 9445854497302812229816) (lf 130849266335756) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12684992677) (lf 116553870237760) (lf 12684992677) (lf 12684992677)) (node (lf 129757137707204) (lf 8855256906177794457646) (lf 129757137707204) (lf 129757137707204)) (node (lf 68726792478797) (lf 138001863180296) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293449) (lf 8781541974282720559126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 127555697705040) (lf 4630683653)) (node (lf 105015777091735) (lf 1144031964036055126) (lf 105015777091735) (lf 105015777091735)) (node (lf 8191327264458147414166) (lf 9298113875234985246772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852679251) (lf 1130538759554515012) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691175955) (lf 3539325) (lf 1153055660864077932) (lf 3691175955)) (node (lf 8523341879) (lf 900812290893873192) (lf 8523341879) (lf 8523341879)) (node (lf 193520556802128) (lf 1144024264971190336) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775538359) (lf 12348686344) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100617059360903) (lf 1116988373152940067) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745223) (lf 1080958476085624876) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 9298122895628379537484) (lf 16577847527) (lf 16577847527)) (node (lf 14020088513050675216444) (lf 130854232637454) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12819226791) (lf 138546787123235) (lf 12819226791) (lf 12819226791)) (node (lf 7584096337) (lf 900815589428756526) (lf 7584096337) (lf 7584096337)) (node (lf 139104127639725) (lf 138004547862540) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522847) (lf 8707610890496253411364) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 1153030369411907652) (lf 13355901063)) (node (lf 136901614297269) (lf 1135039055815114819) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901717) (lf 900819985864589366) (lf 8120901717) (lf 8120901717)) (node (lf 66528305913909) (lf 138005084799056) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 153937533648904) (lf 918841537642201128) (lf 153937533648904) (lf 153937533648904)) (node (lf 581699) (lf 9298113868637915480104) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1117010363385823296) (lf 1876131) (lf 1876131)) (node (lf 9372063017957968232630) (lf 140750776483848) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11342766245) (lf 963877534721294388) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906183) (lf 954857685445673004) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 9371909876321398472788) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304358887647) (lf 101165002522644) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1466419) (lf 1117002666804314179) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 9371900848231422787630) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211051) (lf 1130531059751780372) (lf 7584211051) (lf 7584211051)) (node (lf 3457327) (lf 1062939679261327396) (lf 3457327) (lf 3457327)))) (node (node (node (lf 122891) (lf 3342697) (lf 8560262136579375169606) (lf 122891)) (node (lf 11585104751533025017898) (lf 774711501327269928) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1007709) (lf 7896125297933001785398) (lf 1007709) (lf 1007709)) (node (lf 136905641205973) (lf 140753461272686) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1400995) (lf 963864889196724268) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 6715398563727063498796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 8855355999663247949896) (lf 7047258149) (lf 7047258149)) (node (lf 141303956299961) (lf 738671705165299724) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11611234443) (lf 100062001127478) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 6715425586424339398702) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063176) (lf 9372026971011221946454) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 141304291852528) (lf 882806692101259286) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 11363716799950764785684) (lf 1080976068271767619) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134704738771141) (lf 7527091336166825705524) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735727) (lf 1130537657895387172) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375425) (lf 882806693175001126) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 1098979475289178150) (lf 286725)) (node (lf 134702322573461) (lf 1135019269370642508) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 9371765743541136310324) (lf 134704470204565) (lf 134704470204565)) (node (lf 1080995317913796782) (lf 1130512369261789222) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 3375473) (lf 1153049061244076102) (lf 1204243)) (node (lf 1564851) (lf 783718698434543656) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 9371864823832450269238) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 12348129288) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29139809902597) (lf 107213927219244) (lf 29139809902597) (lf 29139809902597)) (node (lf 117111478853765) (lf 783720899605282860) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 954873078608461896) (lf 7852564517) (lf 7852564517)) (node (lf 141303956283609) (lf 747687700647411724) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8633859947400709554314) (lf 1116992771199623222) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59929625468941) (lf 7896017207143898185774) (lf 59929625468941) (lf 59929625468941)) (node (lf 9150666052578913616040) (lf 1135039055815114848) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3219847) (lf 1062950677196406806) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3359055) (lf 972885284000301124) (lf 1597587)) (node (lf 30239992635415) (lf 117658683703382) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788950) (lf 7822338320538517733428) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16175194349) (lf 138005085356148) (lf 16175194349) (lf 16175194349))) (node (node (lf 12147925125) (lf 3449251) (lf 1153049062452035672) (lf 12147925125)) (node (lf 16980091061) (lf 9371765736944066543656) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 9150666024534118629430) (lf 14832804045) (lf 14832804045)) (node (lf 69826975260727) (lf 1062939679260966920) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30239724216359) (lf 918829992434565166) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 7822239236948668891180) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 9372062992111659581512) (lf 7047274535) (lf 7047274535)) (node (lf 1040507) (lf 101165136265230) (lf 1040507) (lf 1040507))) (node (node (lf 25841409253391) (lf 6442975267) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449698319) (lf 918829986595995694) (lf 7449698319) (lf 7449698319)) (node (lf 68726792429645) (lf 138004547862536) (lf 68726792429645) (lf 68726792429645)) (node (lf 3293453) (lf 1153040261929697302) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1062977067757174888) (lf 1105927)) (node (lf 135801968418983) (lf 131954482479200) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 9298122882434240004148) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 1130522267014070342) (lf 16443662515) (lf 16443662515))) (node (node (lf 117657878806662) (lf 3473791) (lf 117657878806662) (lf 117657878806662)) (node (lf 17114325175) (lf 7822338313941447966760) (lf 17114325175) (lf 17114325175)) (node (lf 827427) (lf 1117004865827602496) (lf 827427) (lf 827427)) (node (lf 136905775440055) (lf 17181376520) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8486322024707362447522) (lf 1135014320159031342) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120437257) (lf 7896107278036934131756) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1144026463994642508) (lf 15503777959) (lf 15503777959)) (node (lf 9445872513900345131228) (lf 129749620490254) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745468585) (lf 139646432993344) (lf 11745468585) (lf 11745468585)) (node (lf 1728595) (lf 7896125293534955274286) (lf 1728595) (lf 1728595)) (node (lf 132507057627309) (lf 16845832206) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162407) (lf 101166076264484) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 8560262135479863541828) (lf 9740205152082650513412)) (node (lf 136351858475188) (lf 1135043453861691459) (lf 136351858475188) (lf 136351858475188)) (node (lf 119311441764553) (lf 1080963973643763766) (lf 119311441764553) (lf 119311441764553)) (node (lf 112434676557187077582258228) (lf 140754334449752) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 157234323701774) (lf 1134999476013858856) (lf 157234323701774) (lf 157234323701774)) (node (lf 1663171) (lf 9298122875837170237480) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 138546787385408) (lf 1990891) (lf 1990891)) (node (lf 66528440393833) (lf 17180524552) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15637749925) (lf 1135006070465912884) (lf 15637749925) (lf 15637749925)) (node (lf 1044953874296258756) (lf 963864884700430380) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751488355205487591464) (lf 9150666041026793046100) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 9445881521099733975230) (lf 9003074038853966594068) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12148170899) (lf 1144024269602144328) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 9371909855430677545006) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584210991) (lf 101165137092630) (lf 7584210991) (lf 7584210991)) (node (lf 3424565) (lf 8560262117887677497380) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1098969576328790054) (lf 1138821)) (node (lf 101716973625493) (lf 963886881576763476) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 963869282075672628) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1974385) (lf 1130533259983028262) (lf 1974385) (lf 1974385))) (node (node (lf 5570224147) (lf 3178869) (lf 1062968266563715152) (lf 5570224147)) (node (lf 2056371) (lf 9150368779262130241576) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 9150539923744552026166) (lf 2056415) (lf 2056415)) (node (lf 9150688575524852891828) (lf 5368823816) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88255274414891845003001860) (lf 1135001672419401772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 810742495222071340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 9371900862525073948744) (lf 15638241477) (lf 15638241477)) (node (lf 136905641107641) (lf 118759604551692) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11068316684945203691532) (lf 1144014371850010678) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886871749) (lf 9297969756748374245422) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 9298276037806919712880) (lf 15906726091) (lf 15906726091)) (node (lf 3416479) (lf 140749837615126) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 108863999836230) (lf 1409359877)) (node (lf 65424633159703) (lf 1080981565829988419) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 9150503893848021368884) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419347177) (lf 1130512371275055172) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 3219847) (lf 9076861061328427384936) (lf 1237015)) (node (lf 1564735) (lf 92365419708456) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 918844280247222336) (lf 1810637) (lf 1810637)) (node (lf 113039213253971786519593014) (lf 882796790993436680) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 88859811084653856798556166) (lf 95663954444323) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 9297978762848117375020) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 8855392030659290234956) (lf 7986798663) (lf 7986798663)) (node (lf 2056435) (lf 90165322481678) (lf 2056435) (lf 2056435))) (node (node (lf 11142112669538808283150) (lf 131948912050211) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1504262754050588686) (lf 1080959575597252654) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 110016824881924623630630988) (lf 17181925384) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424537) (lf 9003074039953478221846) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3293529) (lf 140753327554668) (lf 4764803079)) (node (lf 7010591510958326464662) (lf 138549404860512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 1135006070466150452) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867123) (lf 1130537660177088582) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1543675913) (lf 774711505823563816) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028284) (lf 9150503887250951602216) (lf 175926223028284) (lf 175926223028284)) (node (lf 876611) (lf 116554675683392) (lf 876611) (lf 876611)) (node (lf 135805995245751) (lf 1044942872669356040) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1384489) (lf 900818886352986164) (lf 1384489) (lf 1384489)) (node (lf 57730333810761) (lf 7896125292435443646508) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243881) (lf 9298276018015710412876) (lf 62129454243881) (lf 62129454243881)) (node (lf 9335178535360133824700) (lf 140751984590862) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 16174669993) (lf 954873077803057219) (lf 16174669993) (lf 16174669993)) (node (lf 5839151123) (lf 9298077843139431333934) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368016167116) (lf 138004279394318) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309863) (lf 1098979475154960420) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217674757) (lf 3260771) (lf 9076861041537218084932) (lf 42334217674757)) (node (lf 516157) (lf 1144052852273938499) (lf 516157) (lf 516157)) (node (lf 119311374647496) (lf 7896107283534492270646) (lf 119311374647496) (lf 119311374647496)) (node (lf 136905641320661) (lf 140754334580840) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 157234323701774) (lf 819749701120606252) (lf 157234323701774) (lf 157234323701774)) (node (lf 55531042086981) (lf 1134999473396383784) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 1144046255204073536) (lf 1990819) (lf 1990819)) (node (lf 1693419988264583272) (lf 1099005860212703240) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1400875) (lf 100066497396790) (lf 1400875) (lf 1400875)) (node (lf 630859) (lf 9371909854331165917228) (lf 630859) (lf 630859)) (node (lf 136905372803301) (lf 9372081013107238862932) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304359002353) (lf 7305649325995941199894) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8929043885775664726162) (lf 963882481382768716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974708232082422267924) (lf 1144009971320225838) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523735143) (lf 1130494776941264932) (lf 8523735143) (lf 8523735143)) (node (lf 3424567) (lf 8781713118765142343716) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1153040263003439142) (lf 1138823)) (node (lf 134702322458773) (lf 1080980466318344259) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587159) (lf 1135006070465888308) (lf 48934106587159) (lf 48934106587159)) (node (lf 62129722695761) (lf 140754334040102) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 3162487) (lf 1071984262045827152) (lf 12013723795)) (node (lf 4362575925) (lf 810740298346299432) (lf 4362575925) (lf 4362575925)) (node (lf 1126021967398977738) (lf 8855401025763917086774) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69827109511283) (lf 891795194289242120) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 125906229502117) (lf 1144021519279570988) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839069255) (lf 7896017206044386557996) (lf 5839069255) (lf 5839069255)) (node (lf 15906676901) (lf 9298122893429356281928) (lf 15906676901) (lf 15906676901)) (node (lf 136904835801273) (lf 972885277557686284) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11068532865973856010252) (lf 112161125400640) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 129756131049668) (lf 7822239238048180518958) (lf 129756131049668) (lf 129756131049668)) (node (lf 9224444023324234301610) (lf 137999715434504) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178761) (lf 891795194960723990) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 1098987173078532166) (lf 2483134469)) (node (lf 101717107957927) (lf 1135024764781297750) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 954862083492184116) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011731837160) (lf 1130533261996294212) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 450583) (lf 3441021) (lf 9076870070726705397868) (lf 450583)) (node (lf 8523358271) (lf 7527172394363048755240) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401323098192) (lf 1080973869248479296) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 113039213249465437307715638) (lf 140748628738056) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 127005338443943) (lf 1080959575597105187) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852103) (lf 954857684640202796) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 963882476886474828) (lf 16577798375) (lf 16577798375)) (node (lf 68727329366077) (lf 140748628738062) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11142328850567594819598) (lf 136350381572160) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965261) (lf 7527172397661583638574) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091627) (lf 138001863180300) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440927) (lf 828753601907441700) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 7969885260326791331908) (lf 4764917767)) (node (lf 9076653869361651826838) (lf 139651063988320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 9372026952319524274228) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867093) (lf 138004279394384) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 153933104447496) (lf 900812295390167080) (lf 153933104447496) (lf 153933104447496)) (node (lf 21475369020) (lf 954855486422417448) (lf 21475369020) (lf 21475369020)) (node (lf 1925349) (lf 1144030862041055296) (lf 1925349) (lf 1925349)) (node (lf 135805189939383) (lf 972886377069330440) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57727112224777) (lf 954862082686738484) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 9298077842039919706156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 8855401042256591503444) (lf 66528037642313) (lf 66528037642313)) (node (lf 1720444884832075838) (lf 675621313334919188) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1974445) (lf 109964249792584) (lf 1974445) (lf 1974445)) (node (lf 16309215443) (lf 8855392014166615818286) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 17181925390) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391789) (lf 1153030367264423972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1207006484530044938) (lf 3211625) (lf 1062958370958999622) (lf 1207006484530044938)) (node (lf 516139) (lf 774711499179786280) (lf 516139) (lf 516139)) (node (lf 136354006204616) (lf 9298059833138968330294) (lf 136354006204616) (lf 136354006204616)) (node (lf 139104933028069) (lf 140754334613612) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 417827) (lf 900827139401121836) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 9372026945722454507560) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 7822338331533634011208) (lf 7315726437) (lf 7315726437)) (node (lf 136905775554745) (lf 140753326931976) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154468875) (lf 954863182198366262) (lf 3154468875) (lf 3154468875)) (node (lf 1053954476615417994) (lf 1144008871808598060) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803241) (lf 1144031961552781398) (lf 136905372803241) (lf 136905372803241)) (node (lf 1157564759124410608) (lf 828753600967917590) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 64324987297813) (lf 112156629106755) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 9372062977818008420398) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192090799) (lf 1130531060825522212) (lf 132507192090799) (lf 132507192090799)) (node (lf 3473723) (lf 1153052357497307172) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 1153051258119880742) (lf 1204363)) (node (lf 9002839869819446395028) (lf 1135023662652096579) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003847) (lf 8855337974269622157364) (lf 65426781003847) (lf 65426781003847)) (node (lf 1657386792662138960) (lf 138003206307928) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3556941829) (lf 3309943) (lf 1099008059235991632) (lf 3556941829)) (node (lf 8389107765) (lf 7822239234749645635624) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1080963973644025910) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511255) (lf 891802890870751240) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8412490009117514285188) (lf 819750794189783086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007083520135) (lf 9297969755648862617644) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892455) (lf 1135017065582428232) (lf 1892455) (lf 1892455)) (node (lf 9187586568371679461560) (lf 17180524556) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15906218149) (lf 116561319460928) (lf 15906218149) (lf 15906218149)) (node (lf 7449747527) (lf 9150404811357684154414) (lf 7449747527) (lf 7449747527)) (node (lf 68726792478765) (lf 138001997414408) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326217) (lf 972859988790345750) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 129754720993360) (lf 4630814725)) (node (lf 101717107859607) (lf 1144031961552699459) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 9371900851529957670964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896979) (lf 140750642700356) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838921751) (lf 3359103) (lf 1153056760375722092) (lf 5838921751)) (node (lf 516143) (lf 8855337967672552390696) (lf 516143) (lf 516143)) (node (lf 193520556769360) (lf 954875276826345536) (lf 193520556769360) (lf 193520556769360)) (node (lf 140204444672231) (lf 118759604551688) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 127005875364007) (lf 1116988376039227438) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 1116987273641459756) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 9371909871923351961676) (lf 16040911047) (lf 16040911047)) (node (lf 14020088513050138345532) (lf 17181376526) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 16040452263) (lf 138549404860480) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 8855337970971087274030) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091621) (lf 138004682096652) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178789) (lf 9002758795676143108132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 972885277557784644) (lf 13356032135)) (node (lf 136901614297257) (lf 1135039060579942512) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288969) (lf 918834384642506806) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300565) (lf 138005219033168) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 153937533632520) (lf 107213658783784) (lf 153937533632520) (lf 153937533632520)) (node (lf 614467) (lf 9371900844932887904296) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1135024762163740736) (lf 1925351) (lf 1925351)) (node (lf 9150697582724241866934) (lf 118753162035208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416524455) (lf 98962489499700) (lf 12416524455) (lf 12416524455)) (node (lf 128107668906181) (lf 8855392013067104190508) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820872) (lf 1080980466318442580) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304358887615) (lf 1062950677062189076) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3691421747) (lf 1135017068199903304) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076869) (lf 963865984212058158) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856929839) (lf 1130533258775068692) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506479) (lf 1071946878650286116) (lf 3506479) (lf 3506479)))) (node (node (node (lf 3154239499) (lf 3195245) (lf 8781623065464292442182) (lf 3154239499)) (node (lf 1564861) (lf 8855211866882985787432) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 918834385984782390) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 140754334629998) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1466531) (lf 963864884029186092) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 783720897457799212) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 9150503904843137646664) (lf 7852630117) (lf 7852630117)) (node (lf 136905775456473) (lf 738672804676943884) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15772000427) (lf 107214598307894) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 810743594733699118) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063144) (lf 9298276023513268551766) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 141304157634800) (lf 891813891356016662) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 11363716799950764670996) (lf 1080976073842098252) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 119311307415701) (lf 819754094670823476) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773485231) (lf 1130538757407031332) (lf 140203773485231) (lf 140203773485231)) (node (lf 3408193) (lf 101166210482214) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 140749837746214) (lf 548871)) (node (lf 103916265447589) (lf 1144026463994478659) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 900818886352961588) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788374702) (lf 137999850012710) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1543675923) (lf 3408241) (lf 9076861042636729712710) (lf 1543675923)) (node (lf 1564843) (lf 7527055300772736909352) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 7896161326730020814902) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 129749619933192) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 29140078338053) (lf 1080958479508570156) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377247941) (lf 9297942734051098345516) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 8855392028460266979400) (lf 6778560549) (lf 6778560549)) (node (lf 141303956283577) (lf 90165322481676) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1417261) (lf 1135007172595253302) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 810743596881182766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 1144046255204073568) (lf 1925227) (lf 1925227)) (node (lf 3293443) (lf 1071957876451164182) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 1044942878038360132) (lf 7158066364012550996100)) (node (lf 65424633258023) (lf 117654187327555) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 7896125296833490157620) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363561) (lf 138005219573878) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408773) (lf 3506553) (lf 9076861052532334362712) (lf 14295408773)) (node (lf 1548461) (lf 900812289283194920) (lf 1548461) (lf 1548461)) (node (lf 16980353237) (lf 9298239977124063477814) (lf 16980353237) (lf 16980353237)) (node (lf 65428660084791) (lf 1098968476816801800) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 25841275035655) (lf 954858784151855150) (lf 25841275035655) (lf 25841275035655)) (node (lf 8486466154191170060422) (lf 7896026213243641315372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 9372081006510169096264) (lf 7986864231) (lf 7986864231)) (node (lf 1007723) (lf 972859988789870606) (lf 1007723) (lf 1007723))) (node (node (lf 61026049810471) (lf 10939531328) (lf 61026049810471) (lf 61026049810471)) (node (lf 7449665551) (lf 954858784151830574) (lf 7449665551) (lf 7449665551)) (node (lf 68726792429613) (lf 138004682096648) (lf 68726792429613) (lf 68726792429613)) (node (lf 3326221) (lf 8707908120375079010326) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 140753059119208) (lf 1006706695)) (node (lf 105015642742935) (lf 136347495694403) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 9371909858729212428340) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880275) (lf 1130531063107223622) (lf 16577880275) (lf 16577880275))) (node (node (lf 117659959222418) (lf 3506559) (lf 117659959222418) (lf 117659959222418)) (node (lf 17114325167) (lf 7896125290236420390952) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 1135019264605519936) (lf 942183) (lf 942183)) (node (lf 136905775308983) (lf 891820483057057800) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8486285992611741450374) (lf 1144009973803499566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745221) (lf 900814489917128748) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 9150666036628746534988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9445872513900345131196) (lf 130849266335758) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1433773) (lf 139651063988288) (lf 1433773) (lf 1433773)) (node (lf 5839167571) (lf 918829987938271278) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 138001863180302) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211559) (lf 972878685588357156) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006739467) (lf 3539297) (lf 8707836088069808390212) (lf 1006739467)) (node (lf 1116994424628740264) (lf 1144050655733727352) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136903762043093) (lf 1116992771199598646) (lf 136903762043093) (lf 136903762043093)) (node (lf 112434528969722038816768052) (lf 1130533264412213352) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 19193315342) (lf 1144006675268616232) (lf 19193315342) (lf 19193315342)) (node (lf 1728707) (lf 9371909852132142661672) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 139646433230912) (lf 1925315) (lf 1925315)) (node (lf 66528440393817) (lf 1044953867785797640) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 128105521160357) (lf 1135014320561684532) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557845983430) (lf 8855401020266358947884) (lf 127557845983430) (lf 127557845983430)) (node (lf 136905372803303) (lf 9298239993616737894484) (lf 136905372803303) (lf 136905372803303)) (node (lf 9445881521099197104318) (lf 9076861015148939018260) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 16308936883) (lf 954875276826345507) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 1080959575597514798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735147) (lf 138001058545686) (lf 8523735147) (lf 8523735147)) (node (lf 3522869) (lf 1153040262869221412) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 140748629082150) (lf 1204357)) (node (lf 134702591025317) (lf 116554675683395) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 98962489475124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946281) (lf 1130534359494672422) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 3228021) (lf 1071975465952673872) (lf 10134659219)) (node (lf 2056363) (lf 9297942731852075089960) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 9298113876334496874550) (lf 1728715) (lf 1728715)) (node (lf 9298262528114529304756) (lf 129749619949576) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88255274414894044026257412) (lf 1135014320024813612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 7379508371979579588652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 963880277863219272) (lf 15638241445) (lf 15638241445)) (node (lf 141303956185305) (lf 129754720993292) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11068532865973856059428) (lf 1144021519950659638) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306960629957) (lf 9371756733043346669614) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 16844423176) (lf 15906726059) (lf 15906726059)) (node (lf 3449251) (lf 7305793441184017317910) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3260753) (lf 1044943977549987910) (lf 2483101701)) (node (lf 11437260579116744491030) (lf 1080981571400237142) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441649815) (lf 9298077846437966217268) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177961) (lf 138001863278660) (lf 16175177961) (lf 16175177961))) (node (node (lf 188435) (lf 3375485) (lf 1153051262549065832) (lf 188435)) (node (lf 4362592311) (lf 1080956277062369320) (lf 4362592311) (lf 4362592311)) (node (lf 2072797) (lf 954873077803057216) (lf 2072797) (lf 2072797)) (node (lf 113039213253971786519461942) (lf 972868784883023880) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 88859811120682653817520134) (lf 95668451147822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 9371765739143089799212) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 9150539935839179931724) (lf 7986798631) (lf 7986798631)) (node (lf 2056427) (lf 1062939679260966926) (lf 2056427) (lf 2056427))) (node (node (lf 11142328850567594852390) (lf 131952334995520) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1504262753647902734) (lf 1116988373153087534) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 110016824881924623630630956) (lf 137998641561612) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473689) (lf 9076861016248450646038) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 140753461772398) (lf 1543626759)) (node (lf 9076653869361651925158) (lf 138546787385411) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 1144013269855109172) (lf 6510288983) (lf 6510288983)) (node (lf 66528306159669) (lf 1130538759688732742) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5972877333) (lf 783718705078321192) (lf 5972877333) (lf 5972877333)) (node (lf 175926223028284) (lf 9298077839840896450600) (lf 175926223028284) (lf 175926223028284)) (node (lf 942147) (lf 1080980466318344256) (lf 942147) (lf 942147)) (node (lf 140204310323415) (lf 1062957271447273480) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 22542605918217) (lf 900827139937992756) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 918828888426643500) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454227529) (lf 9372062994310682837068) (lf 62129454227529) (lf 62129454227529)) (node (lf 2089087) (lf 140753058463758) (lf 2089087) (lf 2089087))) (node (node (lf 1974447) (lf 954873085252239432) (lf 1974447) (lf 1974447)) (node (lf 102158438002440724053245970) (lf 9371864819434403758126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298240007368016167084) (lf 138004682096654) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3326247) (lf 140749837729828) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1206988890263601156) (lf 3309923) (lf 1153051260133146692) (lf 1206988890263601156)) (node (lf 499755) (lf 1144052856904466556) (lf 499755) (lf 499755)) (node (lf 136354006221012) (lf 900819987475267638) (lf 136354006221012) (lf 136354006221012)) (node (lf 136905641320629) (lf 1130534364192292972) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 303139) (lf 94568939257900) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 1144006672785342504) (lf 46734412128261) (lf 46734412128261)) (node (lf 1597603) (lf 1135043453861691456) (lf 1597603) (lf 1597603)) (node (lf 1693419988264583256) (lf 140753058463752) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3154485291) (lf 100060054945846) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 1080958476085887020) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899593) (lf 1080981565830070358) (lf 136904835899593) (lf 136904835899593)) (node (lf 141304358969585) (lf 738672807629848598) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1482805) (lf 963882476215304259) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 9150666020136072118318) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438291503) (lf 138001058660388) (lf 69826438291503) (lf 69826438291503)) (node (lf 3506487) (lf 9003074047650059616292) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 8707908129171172032550) (lf 1204359)) (node (lf 6936804533563976614036) (lf 1080980471888609364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 1144013269854847028) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792662171752) (lf 138001864130628) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 945853788350218387) (lf 3211639) (lf 1099005860212703312) (lf 945853788350218387)) (node (lf 4362575917) (lf 9297969753449839362088) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 9150548930943806783542) (lf 1810525) (lf 1810525)) (node (lf 66528440377431) (lf 972859988789870600) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 125906229436549) (lf 810743593928343587) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 810742497369554988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 9371909869724328706120) (lf 16443547845) (lf 16443547845)) (node (lf 9445854497302812360920) (lf 140750776483852) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11611234469) (lf 112155286855744) (lf 11611234469) (lf 11611234469)) (node (lf 129757137707210) (lf 7896026214343152943150) (lf 129757137707210) (lf 129757137707210)) (node (lf 1941613) (lf 137999849668616) (lf 1941613) (lf 1941613)) (node (lf 3211529) (lf 8560181045397803286550) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 140750777417798) (lf 4630618117)) (node (lf 101717107957911) (lf 1135024762163740739) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 8855392017465150701620) (lf 135804116066455) (lf 135804116066455)) (node (lf 1990771) (lf 1130534361507938372) (lf 1990771) (lf 1990771))) (node (node (lf 712727) (lf 3473789) (lf 1153052362329145452) (lf 712727)) (node (lf 4228309039) (lf 7822320299542938452008) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 1117002666804314176) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204444672243) (lf 107764488110088) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100616656707719) (lf 1080959579020197934) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874311) (lf 963864884029161516) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 8855401037858544992332) (lf 15638257863) (lf 15638257863)) (node (lf 14020088513050675347548) (lf 127555697704974) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745452199) (lf 136347495456832) (lf 11745452199) (lf 11745452199)) (node (lf 6510223433) (lf 7822320302841473335342) (lf 6510223433) (lf 6510223433)) (node (lf 132507057873101) (lf 16844980236) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473695) (lf 747687703466000420) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 8560181070686570725444) (lf 4765048839)) (node (lf 9076653868811560468630) (lf 1117024657037197379) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 9298276004821570879540) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867061) (lf 138004547862608) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1261056275651919880) (lf 900827139132686376) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1597507) (lf 8855392010868080934952) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 117654187327552) (lf 1990885) (lf 1990885)) (node (lf 9372063017957968363734) (lf 1044943972181000200) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1333088032240467976) (lf 963869282075574307) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119310502125765) (lf 9371864818334892130348) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 9150548947436481200212) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304358953199) (lf 8707538824106122330132) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1974441) (lf 1080973872671359048) (lf 1974441) (lf 1974441)) (node (lf 14430134419) (lf 9150539919346505515054) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 138001058529300) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3457325) (lf 972867685371740196) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1207006484530044932) (lf 3260777) (lf 1107994367903793222) (lf 1207006484530044932)) (node (lf 1007679) (lf 7379472340983537303592) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 9371846809433940754486) (lf 761939) (lf 761939)) (node (lf 139104933028053) (lf 1130537662861443182) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351843) (lf 918841537910636588) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 9372080988917983051816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 7896125307828606435400) (lf 7852597349) (lf 7852597349)) (node (lf 141303956300009) (lf 140753461166088) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7181033515) (lf 963877534855512118) (lf 7181033515) (lf 7181033515)) (node (lf 1679437) (lf 9150666019036560490540) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 9150666042126304673878) (lf 132506789159081) (lf 132506789159081)) (node (lf 141304291885304) (lf 7305658333195195957270) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 11363464594523139899412) (lf 112163273048140) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 117112149942421) (lf 9372080992216517935150) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735783) (lf 1130533259848810532) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506491) (lf 1153055656032239652) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 1153052357631524902) (lf 1335435)) (node (lf 9002857884217955877012) (lf 1135023667417153620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 9150485879449511854132) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657386792527921232) (lf 138004280049768) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5704687637) (lf 3342711) (lf 1108015258624950352) (lf 5704687637)) (node (lf 8389107757) (lf 7896026211044618059816) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1116992771199860790) (lf 6241820749) (lf 6241820749)) (node (lf 69827109511223) (lf 90165322481672) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8412526037914533249156) (lf 95661806960675) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 9371756731943835041836) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 1144024264971386952) (lf 7449944167) (lf 7449944167)) (node (lf 9445854497302006923448) (lf 140751984590860) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15906349229) (lf 117658683621440) (lf 15906349229) (lf 15906349229)) (node (lf 5436399631) (lf 9297978763947629002798) (lf 5436399631) (lf 5436399631)) (node (lf 68727060930637) (lf 16844980232) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178765) (lf 1062931982679932950) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 130854232637520) (lf 11074183301)) (node (lf 135802102669479) (lf 1144031966183538774) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 963869282746941492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986896947) (lf 140754334285892) (lf 7986896947) (lf 7986896947))) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 9150485872852442087464) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 963882476215304256) (lf 843877) (lf 843877)) (node (lf 140204444672215) (lf 127555697704968) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 127005338427527) (lf 1135002771930857507) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259986953) (lf 1135001672419377196) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1080976068271931468) (lf 16040911015) (lf 16040911015)) (node (lf 114852565098911132447113276) (lf 972886377069330446) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 16040583343) (lf 138546787147840) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 9298059828740921819182) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 138005084798988) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195173) (lf 1153012775078117412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 108862792450183) (lf 3440993) (lf 1044942872669454404) (lf 108862792450183)) (node (lf 136901614280873) (lf 1144046257687216240) (lf 136901614280873) (lf 136901614280873)) (node (lf 8120967257) (lf 954863182198341686) (lf 8120967257) (lf 8120967257)) (node (lf 68727329300533) (lf 17181925456) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1548437) (lf 1080956280485314600) (lf 1548437) (lf 1548437)) (node (lf 680003) (lf 963862685677174824) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1144031961552699456) (lf 1990887) (lf 1990887)) (node (lf 9372063017957162926262) (lf 127550328799240) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15637749927) (lf 107214464090164) (lf 15637749927) (lf 15637749927)) (node (lf 1044953874296258756) (lf 9150539918246993887276) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751488355205487820840) (lf 1117009263874277460) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304358756543) (lf 1098979474081218580) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3557187603) (lf 1135017065582231619) (lf 3557187603) (lf 3557187603)) (node (lf 64327403610181) (lf 8855401021365870575662) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211047) (lf 1130537656821645332) (lf 7584211047) (lf 7584211047)) (node (lf 3522863) (lf 1098968476817162276) (lf 3522863) (lf 3522863)))) (node (node (node (lf 3154239495) (lf 3244397) (lf 1153040265150922822) (lf 3154239495)) (node (lf 1548467) (lf 9150359772062875484200) (lf 1548467) (lf 1548467)) (node (lf 1558312547454173258) (lf 8855355989767643299894) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 136905641074869) (lf 140754334679156) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1351717) (lf 963877534184423468) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 7527055302971760164908) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 9298077857433082495048) (lf 7315693637) (lf 7315693637)) (node (lf 136905775456441) (lf 101165136265228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745452171) (lf 1080963977066709046) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 7379508373079091216430) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855486620552901755048) (lf 9372062999808240975958) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162371) (lf 101165136740374) (lf 3162371) (lf 3162371))) (node (node (lf 101716973740197) (lf 1117004865827602499) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 8855256909476329340980) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 140754334023716) (lf 140203773452463) (lf 140203773452463)) (node (lf 3440961) (lf 972878685722574886) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 1153030367398641702) (lf 77978150488493595035746308)) (node (lf 103916265447573) (lf 1144026468625399884) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 918833285130879028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144046262788341934) (lf 1130522264866586662) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3422724115) (lf 3457393) (lf 1153052359779008582) (lf 3422724115)) (node (lf 2056383) (lf 7822203205952626606120) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 954863183003811894) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513076) (lf 90162369511432) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88253503491431971867082756) (lf 1080971124496269356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 9371729710346070769708) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 9150539933640156676168) (lf 15906709733) (lf 15906709733)) (node (lf 136905641238745) (lf 1044925280483049484) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 24741897609229) (lf 1135007169977540662) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 8855247898978539700270) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 1135043453861691488) (lf 7449976939) (lf 7449976939)) (node (lf 3318163) (lf 1098979474215436310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3457359) (lf 1062957276547874884) (lf 1089541)) (node (lf 65424633258007) (lf 117660831187030) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653084887) (lf 918833286473154612) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194345) (lf 17181925560) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295670933) (lf 3539321) (lf 1153051261475323992) (lf 14295670933)) (node (lf 16980091053) (lf 954855485616947240) (lf 16980091053) (lf 16980091053)) (node (lf 1810645) (lf 9372026953419035902006) (lf 1810645) (lf 1810645)) (node (lf 69826975031351) (lf 140748494503944) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 56628003282983) (lf 954870335063883822) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035945575395639430) (lf 819749696624312364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 7896161338824648720460) (lf 7449927751) (lf 7449927751)) (node (lf 2072827) (lf 1071939182068416526) (lf 2072827) (lf 2072827))) (node (node (lf 34637770711055) (lf 6442999872) (lf 34637770711055) (lf 34637770711055)) (node (lf 1504262754050588742) (lf 963865983540789294) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 59930162339885) (lf 138005084798984) (lf 59930162339885) (lf 59930162339885)) (node (lf 3375385) (lf 1153049058022850582) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1071986466035187820) (lf 1543577607)) (node (lf 135802505322663) (lf 136352529055840) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 1080962874132398132) (lf 66526426882133) (lf 66526426882133)) (node (lf 9224480056519836713138) (lf 1130533262130511942) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 3539327) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139650796011694) (lf 918826689403387944) (lf 139650796011694) (lf 139650796011694)) (node (lf 843843) (lf 1144026463994478656) (lf 843843) (lf 843843)) (node (lf 140204310421719) (lf 107757508788232) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8486322021408760414342) (lf 1144021519413788718) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166948361) (lf 9371846803936382615596) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 9298239989218691383372) (lf 1908841) (lf 1908841)) (node (lf 9445872513900345000124) (lf 17180524558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 16174669997) (lf 918844280247222307) (lf 16174669997) (lf 16174669997)) (node (lf 7718215763) (lf 8855355985369596788782) (lf 7718215763) (lf 7718215763)) (node (lf 139104127590573) (lf 138001997414414) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227943) (lf 1044936279626416164) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13624500363) (lf 3162467) (lf 1153040265016705092) (lf 13624500363)) (node (lf 136351858475176) (lf 1144050653250650179) (lf 136351858475176) (lf 136351858475176)) (node (lf 136903762043081) (lf 1135007169977516086) (lf 136903762043081) (lf 136903762043081)) (node (lf 112434676557187076642734132) (lf 1130534363923857512) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 19193643030) (lf 783720896249823267) (lf 19193643030) (lf 19193643030)) (node (lf 1613893) (lf 1080956277062631464) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1117024657037197376) (lf 1925283) (lf 1925283)) (node (lf 66528440295513) (lf 140751984590856) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15637881001) (lf 1144013269854871604) (lf 15637881001) (lf 15637881001)) (node (lf 127557845983428) (lf 9150548925446248644652) (lf 127557845983428) (lf 127557845983428)) (node (lf 132506789404873) (lf 9372026969911710318676) (lf 132506789404873) (lf 132506789404873)) (node (lf 9408965512754617893054) (lf 1153051256911921172) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12282388627) (lf 954875276826345539) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 1116988373153349678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438324271) (lf 1130522263792844822) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359031) (lf 8707908128071660404772) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 8560262118987189125158) (lf 1335429)) (node (lf 134702591025301) (lf 116561319559252) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 1080962874132135988) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856946257) (lf 1130537658029604902) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 3277173) (lf 140751984590928) (lf 12013707411)) (node (lf 1126004373065187498) (lf 7379508369780556333096) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056403) (lf 9371900852629469298742) (lf 2056403) (lf 2056403)) (node (lf 9298276040562678857908) (lf 17179983880) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99517413531813) (lf 1144008874291871788) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 7527082324569524437036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 8855401035659521736776) (lf 16443613413) (lf 16443613413)) (node (lf 141303956185273) (lf 135252279214092) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11068532857727317475340) (lf 109955995164736) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062970472097464516) (lf 819750793988456494) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943819) (lf 16844439560) (lf 16040943819) (lf 16040943819)) (node (lf 3482023) (lf 882787995705966614) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 1062958376059502662) (lf 4630585349)) (node (lf 11437512784544503578646) (lf 1117010363385823299) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415255) (lf 9371864822732938641460) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248952557) (lf 1130522266879852612) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838659603) (lf 3391869) (lf 9076870068527682142312) (lf 5838659603)) (node (lf 4362592303) (lf 1134999473396121640) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 963880277192015936) (lf 17114587351) (lf 17114587351)) (node (lf 113038991888536552793096246) (lf 1062940778772611080) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88859811120685952352403462) (lf 95663954616366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 900814488306450476) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 9298113888429124780108) (lf 6912794663) (lf 6912794663)) (node (lf 2072701) (lf 140748494503950) (lf 2072701) (lf 2072701))) (node (node (lf 11142328842320922066958) (lf 131948912074816) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436448841) (lf 1135002771931004974) (lf 5436448841) (lf 5436448841)) (node (lf 110016382146554406048989228) (lf 137999849668620) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359007) (lf 1153051257046138902) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 140753864425588) (lf 2617368583)) (node (lf 9076653869361651925142) (lf 138551552344160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 9150666023434607001652) (lf 5973401673) (lf 5973401673)) (node (lf 68727329415253) (lf 140754334302278) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5972877321) (lf 92369916002344) (lf 5972877321) (lf 5972877321)) (node (lf 175926223028284) (lf 9371864816135868874792) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 1117009263874179136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310323383) (lf 140750642249736) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 57727112241189) (lf 918833285130903604) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 8855355984270085161004) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 9372081008709192351820) (lf 66527500738633) (lf 66527500738633)) (node (lf 69826975227967) (lf 1108015258624950286) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1417385) (lf 963880284506996808) (lf 1417385) (lf 1417385)) (node (lf 14430150867) (lf 7896161322331974303790) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 138005084798990) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457321) (lf 882795692287361060) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1207006482449645572) (lf 3342691) (lf 972886377069412422) (lf 1207006482449645572)) (node (lf 1007677) (lf 6420241649148895789096) (lf 1007677) (lf 1007677)) (node (lf 1117012018962530504) (lf 8855337975369133785142) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 139104664576213) (lf 1130537662727225452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 319523) (lf 107213926957100) (lf 319523) (lf 319523)) (node (lf 55530505150469) (lf 9150666016837537234984) (lf 55530505150469) (lf 55530505150469)) (node (lf 8929278100447367282850) (lf 1144050653250650176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1693419988130267224) (lf 1071986461069115400) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3020251147) (lf 107214598045750) (lf 3020251147) (lf 3020251147)) (node (lf 13758980235) (lf 1116987273641721900) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 1117010363385905238) (lf 136904835899561) (lf 136904835899561)) (node (lf 141304224751857) (lf 8707601875600417259542) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 64324987412517) (lf 963882483530252364) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400518164) (lf 9298239972726016966702) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523735087) (lf 1130512369127571492) (lf 8523735087) (lf 8523735087)) (node (lf 3359035) (lf 9076861023945032040484) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1153049059096592422) (lf 1335431)) (node (lf 9002857885867424759972) (lf 1117009263874179139) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 7896107282434980642868) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992464) (lf 138001998348358) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 3252619) (lf 140753058463824) (lf 1220629)) (node (lf 8389140541) (lf 819747495453573160) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 9298122883533751631926) (lf 6510321749) (lf 6510321749)) (node (lf 66528440377399) (lf 1062931982679457800) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 6641602578041397330052) (lf 878300895061114926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 8855247897879028072492) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 1080973869248675912) (lf 16443547813) (lf 16443547813)) (node (lf 9445854497302812360888) (lf 129749620490252) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15906218155) (lf 112163272884288) (lf 15906218155) (lf 15906218155)) (node (lf 1062970472097464516) (lf 819750796135940142) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722712141) (lf 16845832200) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227913) (lf 8707754997987748134934) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 118759604551760) (lf 2483200005)) (node (lf 105015777091751) (lf 1135024766928781398) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 9150539922645040398388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913395) (lf 1130537660042870852) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838921751) (lf 3506557) (lf 9076897092324469669996) (lf 5838921751)) (node (lf 516151) (lf 7896107275837910876200) (lf 516151) (lf 516151)) (node (lf 193520556802136) (lf 1135017065582231616) (lf 193520556802136) (lf 193520556802136)) (node (lf 136905775538391) (lf 108863999754248) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 127005875314855) (lf 1080971124630487086) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453641) (lf 94564442964012) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 9150548943038434689100) (lf 15638257831) (lf 15638257831)) (node (lf 14020088513050675347516) (lf 129754720993294) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 16040452267) (lf 136352529055808) (lf 16040452267) (lf 16040452267)) (node (lf 7583965257) (lf 7896107279136445759534) (lf 7583965257) (lf 7583965257)) (node (lf 139104127639757) (lf 138004279394316) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490079) (lf 7969741127546529169444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 9076689904751377694788) (lf 11208417415)) (node (lf 101717107974313) (lf 1135039058432458864) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973385289) (lf 9372080995515052818484) (lf 5973385289) (lf 5973385289)) (node (lf 66528306044981) (lf 138004682096720) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 153937533648916) (lf 918826693899681832) (lf 153937533648916) (lf 153937533648916)) (node (lf 565315) (lf 9150539916047970631720) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1080981565829988416) (lf 1876163) (lf 1876163)) (node (lf 9372063017957968363702) (lf 1098987168514752520) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1333122667058085924) (lf 963869282075697204) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 128106595147973) (lf 7896161321232462676012) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 9298122900026426048596) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304358953183) (lf 738671708118220820) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 131953073684648) (lf 1080973869248479299) (lf 131953073684648) (lf 131953073684648)) (node (lf 1744981) (lf 9298113871936450363438) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 137998642053140) (lf 1957999) (lf 1957999)) (node (lf 3359023) (lf 1044925280483409956) (lf 3359023) (lf 3359023)))) (node (node (node (lf 3154239499) (lf 3309929) (lf 140750776565830) (lf 3154239499)) (node (lf 417835) (lf 7822194198753371848744) (lf 417835) (lf 417835)) (node (lf 761931) (lf 7822338321638029361206) (lf 761931) (lf 761931)) (node (lf 139104933028021) (lf 1130538762373087342) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1368227) (lf 954857684640227372) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 6641611587432091074604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 918844281589432392) (lf 7047258181) (lf 7047258181)) (node (lf 141303956299993) (lf 17179983884) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11745468587) (lf 100066497658934) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 9298239971626505338924) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835670185) (lf 9298239994716249522262) (lf 136904835670185) (lf 136904835670185)) (node (lf 141304291885296) (lf 8707610882799672016918) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11363716799950764785700) (lf 1080976071694614604) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 134705007239381) (lf 819754092523339828) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192058031) (lf 1130534359360454692) (lf 132507192058031) (lf 132507192058031)) (node (lf 3350935) (lf 1153056755543883812) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 891820490707484740) (lf 1597579)) (node (lf 9002857885867424645268) (lf 1144030862041055299) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 9298059832039456702516) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 138004548485228) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925139) (lf 3375481) (lf 140753326932048) (lf 12147925139)) (node (lf 12685058221) (lf 819747497601056808) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1135007169977778230) (lf 8389369941) (lf 8389369941)) (node (lf 66528440148023) (lf 972867685371379720) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8412526040113556504708) (lf 95668450885678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 819749694476828716) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986815079) (lf 9298239987019668127816) (lf 7986815079) (lf 7986815079)) (node (lf 2056315) (lf 1108015258624950284) (lf 2056315) (lf 2056315))) (node (node (lf 1062952877763674276) (lf 117653516083264) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449747471) (lf 9371765740242601426990) (lf 7449747471) (lf 7449747471)) (node (lf 68727060930605) (lf 138003205521416) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195149) (lf 140747555340310) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 17181376592) (lf 13221666949)) (node (lf 135802102669463) (lf 131952334995552) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 8855401024664405458996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896691) (lf 108859906195526) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145159) (lf 3408255) (lf 118209782145159) (lf 118209782145159)) (node (lf 1040447) (lf 9298059825442386935848) (lf 1040447) (lf 1040447)) (node (lf 942181) (lf 112156629106752) (lf 942181) (lf 942181)) (node (lf 140204444672183) (lf 129754720993288) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 127005875298439) (lf 1135002774548742190) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933703852101) (lf 1144008871808335916) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 1117004865827766348) (lf 16577781959) (lf 16577781959)) (node (lf 141304224719085) (lf 140750776483854) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 131403384971431) (lf 138551552344128) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192777) (lf 9371846805035894243374) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091597) (lf 17181925388) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227941) (lf 882806693040783396) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751537157) (lf 3473761) (lf 1062957271447371844) (lf 2751537157)) (node (lf 101717040857256) (lf 1144046255204073539) (lf 101717040857256) (lf 101717040857256)) (node (lf 8120901705) (lf 963870381587300406) (lf 8120901705) (lf 8120901705)) (node (lf 68727329169461) (lf 1130531064315183192) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1810581) (lf 1080971124227833896) (lf 1810581) (lf 1810581)) (node (lf 1614019) (lf 8855401018067335692328) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 131948912312384) (lf 1892547) (lf 1892547)) (node (lf 9372058511608756486326) (lf 129749620490248) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 128105521160359) (lf 1080971125033140276) (lf 128105521160359) (lf 128105521160359)) (node (lf 118760746303684) (lf 9298113870836938735660) (lf 118760746303684) (lf 118760746303684)) (node (lf 108807456308923179341512744) (lf 1135023662652194900) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9445881521099734106334) (lf 140749837598740) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 92487031301390908245950482) (lf 1135017070347386952) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 9150548926545760272430) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523751535) (lf 1130538756333289492) (lf 8523751535) (lf 8523751535)) (node (lf 3195187) (lf 1107975676206120996) (lf 3195187) (lf 3195187)))) (node (node (node (lf 122887) (lf 3309933) (lf 9003056051943247773766) (lf 122887)) (node (lf 1548459) (lf 9371720700947792756776) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 9150503894947532996662) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 140754334695542) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29140078370853) (lf 94568939520044) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 7822203208151649861676) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 9371864833728054919240) (lf 7315693605) (lf 7315693605)) (node (lf 136905775325369) (lf 972859988789870604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15772016811) (lf 1080963973643788342) (lf 15772016811) (lf 15772016811)) (node (lf 59929625468997) (lf 7527082325669036064814) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150634525732254580904) (lf 9372081014206750490710) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3187075) (lf 972878684648833046) (lf 3187075) (lf 3187075))) (node (node (lf 101716973740181) (lf 1117004870861127756) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 9150404814656219037748) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144046262788374758) (lf 138001058676774) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3473729) (lf 1044936279760633894) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p35814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec79552298a6614bc07782d90f2a1e6c3cc922911561fdc42b862710d220643e58fdb2462161c31a84cea4630b64077852f025a0c5411084110db548be7ea8fc3244a48b437e823f245d48a629780ef05b21e543cd879911561fdc42b886910321f2c18a812b0822068491486daa45f059c133522d9fa23f540258fdf244648ae40988a90f264832914c4e30c6a180c26785871fb5489e8b39225819e3db2911c2d90a56105418a52218376457a90fc1bb0289487637a8fe0a43718dc35752198a2a485e1fc830ca42b03447ab5213a22a2052908c009002a0ff410780a8a41f215c3e5520da3ee018a905c4f30ac110962148425092548262b09207a34a21c2902c73f0b9a138c342520385ae14041ee82f6887f1d547f0443d887a121c21f512f80b644ba900c3cf087547fe31f851509dd47f61ef82f6a1c30b7c87051fb845601428fcc32906aa158427b8fcea3ef00b40148f04a3eb14ac20f831484a7215c3cc425184a20a0c12951f38a121c242bf51f1809a0194003405181de01428f7c42d064947b60068009018147ae00480c280a3148c028812ca3d318fc37986da843f0b8418f421b843e09f410d51e78e460afc3a891e5a19e039a889c05b22251aa626786a910d222ac44a51e3a3c2304c14e8b0aa3c30a5c149829516350326242847f05861d8a062c0c9002a0312347c6bf22c11a2628f84f50c6e156c43888a911261aaa2eac2b12309135634784d50d1117462ea84d30ba1477e45a87d591121f528eec5210ac1476e0b681b0a3b3146408f43f587ea124a8ebc63f23ab145434351d38582092a8e8c08d0185473e3fb8878821303b401981890211473604680a8a397337c2f18ba88dbb1ca439387748db31b6426e86dca39308bc460c8c10fd7228c3f551c78a721d5436b51c58dae1b54124843887a30f4432351c381f205e4012475b802e13ba0dec1bd0eb618028e0c79500c546fe16c80550629223e440888ea37b078414751bb81ee14f427751b9a1be1e4a3dec7bd236f22ac3ca51b5a1be21c28d9c063102622a43c951b1869e0cd46cd51af87ca22cc41bc8a3106d435e39090d68c8b13bc395864509251f0e16c80ef0f86204c096869f062946b6298857a915f09e43fc88bd0fdd1e2e457878b10b612da450c2af05991e363c688a0a3570a5c39b51a985ae0bd28d3c7bb234b22a440951a381da042239bc7210e6d4686390829b0e6d467e16b84f706820bd28cec7a10f7d466e0cb828ea33313dc1a28560a32f1a0c3a3519586d612641c35185a30a12da8c9c4a305f60e428c8c729095e1b443b1518f856e02cc073518d857602040745153855e454a8c5c67f0cde13ba8c4c29d0b521cea8c3c4b9230b0b3c8c1c86110c620028c0c727094a19d43a5517f8942167486b517d884645ee42187b28e9312a43a451798772177c85051778e4e1d1c3a4863f0a1e13ba8bac03f06111e0e00387830f010c9e02c8326a2e71ca435a8763090e191a8b8c4b90ea645be8668858a2db21743d5c8a30f550c9e17084350a7e0c9a8b5c2c50ecd45a62858306a2cf03dc11d815f028d459627c8108a2c703dc0ad823b028d4586161876087ff0ff423643f387e60ffc249515f81ee14dc0ae8144a2bb1abc25f8560a2b7128c1ca51598cfa1c6a8abc1e10499455601f80a8a2a70a5c1675151807e100c054514f811a031a3b3c7290ecd45361e78492a29714441c6830e8f0f1e1c4485149a28621ca8a3c51900820c2a8a2c857101d450e45587bca28307b4131513f8a6a44ca89ec08f051d44ee01e8213015144e60dc81b5051d44de88482f690932204424513589260a04070432185c20c82899c2e1064544be17091328f5f44bc3d743a98752436e3c787b48e6b1c8439a4827a1b6209a899c5430645052607b81488127024c0605131811a0302411c823225f22f442c512d814a0284012512b89c61a1a894c4a3080d449e1708326a24b211425c512385c2150c193512181ee150c0a4511f8bae186288ec5d72237165430c51198ed2338a3d0c8970f4121f645e88228fcb225c43e47918f221f9288bc7270e9144564558808a227150c0a3511190fa225c405483f917a20fa3c7c78f104d1f4e45887d2908b435442d48438f1a210a3f6c84510c61fb2887c80f10ae1f02886c4a9072d442e2ca861ca197133c86588068ec31ca43b05109901222ac43951078caa0a6c39c51058b12173245dc8bb0c31160e3f188a3116516062c084d10b05440e26884d30bfd440629c86d6917722ec45e8882910f1e3c44350ff84aa0a240e050fd81f203ec14750c98e46177c86450fb8f8622a440350f98e4e0a9c2e4874aa1ef438c16550f583f243ce3fd87e191621f82878c2e305ca124a877c3c5084543b6170853b21d7016419150e983c2439e0bb829f051d4396390865505961cdc871d0d50ff5438628a830ca1bf22a43e14607a18a0b42302c60509b6181a86ec7f90595219e16588038f22200a3eec7910fb91dfe3bf8867099d436e44488c28fb322243ec47d7917a1f5a86cc3cf0811435e30c873b110a435645888aea1a71fe4868c8bd0f5d433e46287b790c61eda866c8bd1175432e4548866a1930acc3a990c7859e431645d88bd0ff10b4e1dc84b885a30b4c13582d0a1870ac407350c186da0e3a85fc3b90762351285ec2ad05a1) (ReplayFast.packedGroup 6 0xff4239440b8816120420752418d8a10f291fc2df061948c62698602a45b12342448436a44f205c92d86ae89830fec1fe84c11f9d483e1038268a3df081c0ff828ea2d3161c2d750cb8b0e432a8b3c57b0b02142c1af489382ce4952409c53505c20d648f747c385b208ac8fa92350987483c40b40af87c63f72041cfd701064934057814b09e2130c29a887f112615ea261c8131fbe02bc3e18fb51f8601240a584bd1fa2130c92885311fb649640a58fc3098618b42c0835b1f9e14047ee92571fc1130e7ef804909e2130c25e8df11fb213ec27e8fdd1f9e494c26e85311fb6459c7ea9223102e215c3e592410442099a8b3c2df06b60fe42c0868b22d21a1431882a30e91204e0578fc3029613c425e8533244e15fc7ec84fd1f9e0d6c1ab8fd510263f423e1c0af029613c429b857b0afe3f0c8b38f6d0f86224e7e784fd247e3f623e1c35b249d02be92680ae898314047ee43238716124a124c6b509dd02be05792490491091e0ae88928487090c123828e849302bc26184bd1fa2012c12485370a6214cc7da8fdb1fbe48b401380630f321e4c42b88a90f961f0c09585e31f86059c3168aee849302bc2788fc302ce224a057cfd909fa3f3c16f80af0a6a0c8a057cfd909fa3f3c16f84fb1fba13c47e880af09ba14cc916835b07f210bc8b486850d1612a415180e0815f012c7ec84fd1f9e13ec7ee84c1097a02bc7ea920d0f361fdc40c92231fbe18fc26084bd0f361e643fb885710321f2c18a92310822105c1248fb4815f012c013835b07f2018c3cd87f710320c54208846e81073f5c0578082a3370d5c2be40afa49a02bc283814b233614d4921519b815e489c7ef814b1fa2012c295925109b614dc2988fb51fb63f0c8cd92599faa488c40b88570f96099c07782212481466e0a58fc304ce18b42c0835b1f9e009c0778fdf0a56012c16c85071be2088492c81a1058204bc3e287cd11561fdc404881905ea47d41ba8f6d0b9e08d40ce919aa4b349647f0525f915621a4267525d8a560b648fa841f102e1acc92dc857113549666f881d704d206740cb81e1051e0b0c3bc52578e7e1dea928c5070296490a913c507029614cc449c62d0af5224607b8146815f493405747878f0e203a2f4c8a9112502be05785351fb2052c2f48fd510fe3f3c01792571fbe489c7da80491f864964928857b0a123f74372863707ba480c4078857112219940f68264a4b33f7c29680ef05ae3f5411092510af6134c2848fdd0dca18dc901880f10ae21b43e5889b099e04bc355858703421d343008fdaa44f02bc2f49226a4af052c7ea8fc3019e3db4917c23f04cd21fe29a83570a1615fa2f4d22f015f49347e8804b05b23f640a58fc30bd23ed4077852f015e14c42998fdb1fbe161c02f826710fe3f5491180d1102a3d5c455886904d2133c10786371fb921fe43f8fd8a48304bc0d48f2a90ff14c492892571f9e3f6c11085870a5e03bc16c9241101e215c43f87cb025e3c140d085e30702075c0c285aea4af0d6c92ad2510b0147c6201820f0d1502be0a58fd90bd23ed429780af1faa204e133804b0442033c0688f6d1eae08fc7ef82692446105410788171fba215c372863711361aba057c2671fb2009c2f48fb50a5e03bc02582d9044202bc7ef925309a6142c2848fcf1fba18dc8f8880f10ae21b43e584cf025e161c40951f185b249047ec48139fb606843138602815f009c29780ef00960b6411f8f6d1e0a494c2858fcf07020bd440388a90efa204c18a80af23e23caa929c57b24a318c47f045e980960b6407b853722ce051c7b6823d1fbe47d440a88ab101217a4927c0cf1fa917a616c802701963d5c91492411f9e142c21740839fae020c2f49249249b46dc7e152499f8618b429a85072491491e2c485cea48b08f40a3521d85ae00bc17b45e981063f5c9228fb50bd248dc90e922c8d4b162430145e99fa247dc29780ef00960b6403187950f361e6445587f710ae21a440c87cb062a48d409581a1248e3f7c35284cf0b0a17a47ed924b8c3e14c430152478a5e03bc09581a105b2491a922cfd70a6e49147e1871322ce48947ea52459fae14dc0418507248a3f0a217c2df085d49260b3857aa48f14cc91884e30c6a133c2f48fdb0c3e180a922c15f248715ec91fc62b1fc1092636d82491ed9020e7eb8fd9010648fc7da8049241a1e544558809227e0d5c7e782d7005e490617a83811e0948fe91792279faa14d49138fc2a36f1c3c7f046b182fe0a3a191c35706451ab68db8808898b1ac426286aca47b00bc901522f8a6a0b841ac832281073f647eb8fd1010648ba91dcfdb24730e94795442f807e10ba91ac0ef0a5e04b23c0c53722cd020e025802700c61e6c3fb881905b2020c7da87811fbe47d491a8f6ca46f1c347f052358a6e459c7e1523388da48a61eb83fb05ee3f3a3c0c0831f6a1e0411e8fc28f0314dc07b815d028d020e025802700c61e6442b87cb0f361fdc40c82d901de14bc0418fdf23ea04b47b682212451009e013802f00561e02914c52f05b21e6c3fb8819062a104406240838a5e03bc02586fb01063db491987992452215c11087cb025948ce03180cb004e00bc3c0cf571f9e0fec16f850b085f0d6c18640838a5e03bc02582d9085e3f0c11f80c7010602347ab802b00c61e543cc88ab10ae1e043e580070256)) (q (ReplayFast.packedGroup 6 0x8fc1048fd51d3a130426a8f5708de3db421884330b2e3f3c2b183228b2f009c8cc856390ee215c3cc920c8983009c3738fdf086a489221fc2f71f8608247ea8e9d02b6498a20bc2d709ee47f217bcfc3047e10441048fd51d3a009c2a38fd106ca0b64290804b062a205440b88ab10ae202443b926101a23f747ab82f723ba46642788fcf05be00fc91b42f781a23d5c01386e10dce3f7c8f88fcf09ee00bc22c82f6864700fc0138df10ac2482c27884f51fb23f74201830f22960c8a11fc2091faa3a740138fc3082e130411f8fdf0a3e158c046859700b210fc8a78fb5044203bc024812d0f9a1fdc43c91508b2f158c013823f1fbe147c26084171f8608247ea8e9d0a8e3f441b2804b2446105440b89cf1a222adc42b825b10ee453c8cc856124c200247e784f1246e3f722b1ce9d041248547ea443f82b6495a11fc4c1082e3f0c74e823f09aa3d5c8a7804300b2015c7e88fb5087e483226ac2091faa034474e44c19eda11be1048fd5019e3a7220bcfc304123f5474e80270dc21b9c3748fdf1fba3f8431f80cf1eda08fc8f491c70a7e3f6c91c8fd088030b6420b43f588020fd221fc0ef004e14843cd87990fee215c43c87cb2416158c0958fd90c16068493342099d3a009c8e7843f082210ac2168fdf1eda011c7e1820905ea499423742f5844208ac7da815b249108260138e9d087e473c2158fdf085a3db47e18df10dc21b8c7f08fdd04123ed48fd87c5115620240658f5707fa083c23984d506aa1cfc7e78fd91e0a47dc16b84f707020bd2104c0f700b6150c0ad9113028a08cc89c820904d111be28f889c887f473c74e8fc3087e012492c815b1f6910fe7e191cf1d3a009c21f8f6d0b2e1b6c31a8fdf0a3e459c02c8027229e088411d8fb501de04b43e687f710f215848fc84f509823f74385846e8db7165c74e80270dc218d47ef86e31fba0ffc8b346358b2e473c21f8f6d00b23f0c74e823f229e459a2cbd1cf087e3db402c8fc305c23a7401387950f361e6490288ab0fee215c7da8869101221e43e580ef0a4604b4110914f018e3d5c006802b0c6a3f7c2cb856123f213c427a84f71fba485c7e7459785c2009c34b86e31fc23f742cb8fcf06aa48622cbc02705ae13dc17a84cf0abe0dd42c2860b0b2e3f642878fd68c6b01648a78f57004e14fc92891e906aa3f747e784f507c6176e16b82f6887f3f0c8e7802724d23ed4291843f1fbe47ec3e687f710f2176c2b091f909ea13dc7ee8fcf085f1c2c21745db887e3f7c74e80270dc21b8c7ee80cb07fe3d5a21fd2691f6a3a747e191cf01963d5c29f86ff004e148c23883551f9e0b5c27b802f087e43ac236443f8dfe009c29180ef2466203c42b886d0f9604ac02882210db21b6c21f86351fb6176c26752338dfe48ca934ce9d1f86473c6f880f700b6150c0ad9113028a032c119913924a703747ab52058f361fdc43c8795115620247e191cf05c23a740138df101ee016c2a1815b064a444c0a28355047a08cc0dd91391f9e3f7c7ed82d709ee00bc17b851f0abe0f5c8fc860b0c1a1b843718fd91fc23f74287819d240948ae077812ca39f3a740138fd105b21484025922b239d459e8b38f56a39f3f449348fd11f86473c7ef80270a8e1e6c3fb887924a63f74385847108da0fe41b051cf9fa23f0c37f91cf047e1b6421f923aa39f3f0c7b686ff239d49a674e804b2419499e2f18fdb0a721a92915c41124560c52932c7f70f3648328aec1bb2475227643c889d22b9498e92b9224a4c313d437491dca2a346642b08fcf09ea3f741079150a4af03dc92b4417882e0c5292dd12f04a14966024925901ee3ed292cc049008e3ed47b692578476444a929c4f50dc647728f8c63f0a2a47c2922c5412489473e74e80270a8e032c7ab847106c20fec23651678056018a89bc87710ae1e64031512380b6448a875c02707ae0fec2608fcf0abe0b5c01791369faf1cfc2e548938f36473c2af47efa39e1e6a013c7ef004e0ca47eb853505c243ac74e8fc31fae459c449481380b2204a875d0eb1ed949461708059086a0c9291bc403061921ee455887a8fdf3f4401387ef112648dc7eb48939f863f5c0138329112548be2128470a36f3d5c0658f6c8fdf3f5419d8e9c885f0fe423740af8a160fec2174083917a1fbc13c40279fae020c01380591eda3a747e180af22cf1c4c92740af9f863a7402c8f6d249e0d6444940279fae3f0c8db8fd701063f449298fb50a5e3a747e1804324ae3cac0b380271faa459c06888171eae215c44d826904ce48bc10782211fbe3f7420a86370dca1aba013cfd71d3a009c0418fc324a63ed47e8852f24ae059c79580ef05b2010c6f8826904ce07841108239017e02bc103828f24b204bc3e288ab24a149667eb81a103523f6c29886270b22180a057c52f01de0b647ab9259025e1f144558809074a3f6c29886270af613c42858fcf015e0bda92cc1a103523f6c29886270af6075c284829f0439459e7ea8fd124460e947ef8fdb0a66189c8b35257a4a6017292ac63f0da902be2858509015e3f3a929ce9d00ae3db492780571eda3f0c0af8fd100861c4c0658f572422099c7ee87131be2088411e8fdf0c6e49743a680df01ba3f843bc87750c561d2a928c80908da48a62609228a49b138c301408381063a72924c0f72225490e3628250881f) (q (ReplayFast.packedGroup 6 0x482e0f0824ea40b143408d803d1eca010483581191de23c7c01491ff03fa4124103820d216e14041f185db10221e6c03151ff9de247f60228f4ea3f314a402491f78352018c8ecd1b90255471e79590ba83fb42cc0fe91c7215600240a58ef123b240640a68fef007a3d948f89138a3eb034485251f19de2032c0688fad102642928ecc5371de239c48ec8fad0196033c8248f65214a051c389920ea3b31e0482451c79de2054c7f7803d1eca44e4778904902a240640a5925701963eb20fec1fd2165081e77891cf214a1c4c8e382072109473e778834d2139471e778887f20d647161a1909ca36f3bc4103c337213907f6778814b1ce246dc85581fd1fde053480c90490a6e1e047a78fad0196033c7b290a50e2609a4103814700b60e9484241fd8296143408e811b053e41240ca91c51f5a3bc4738820b03fa3d9414780d1047242943898266a38b3bc4065904904163d928dbcef1029639c40a88153203241247f7820500b644e684283a51e9d08160cc814709a2047408d81fd032a44e41478237028106660cc8205022d0c2e1ab830aa32f1c3c85d51958a8605128c8c11d023608140ca828ea3130dec559517f83c20b04127517588fe10ea8b3c50d023545961ef85daa2c714148d1910f0bb522464488145023a11bc08d515d8a3204728a8c5190235453e0858feea2970ca41aa906b213a184444c43998a46054409543938726120c1cc489d913a225a200c0530801451e33484eea24318dc90186af22272134406510790b212da87fc4b721f31fc442d408d811a4552875c1e907a143a60bf84eea1c3100c1874fe189b6172a7efc45d089a35d27eec5310a0e187c2bd4fdb8a0e15ea7ecc379233d3f5e31391ac9fab0b0c1474fd189e6184c2ad4897806a225a7e7c5010bb53f0e05b83149f6b0fec91f4f6d816a2ada7abc27b04a93cae38688bc9e0b14cc37892549d3b484c18a482b9056202a6f8c40321c122f6318858091630dbc03448ab858243fa454c37b2351228e383840c913b442444cc4f70abd130e2618808912f0dec8cf48898a220c2a440c1cd0af921e60dd853d028921be2a1832490db15048e2414782b6051a435c72122fd21a6029925c8d131b8c344486386724982123c507048d218616f91fe8f8701543e1485785b247d20dec62903792156076916490a71c848c448518e4e465a427c3b123291cf6390873c821b03b4086410781da041a085c0ed02150bc616b82f085e70b5c17942f985ae0be2097c0ef025d04a60778128862b0b6418a412b81de04aa3a8c7230ea1201639091068e731c8439c473b8e421cea3a9c7230ea51ee640287b88fe7218c3f9483b90c621823fbc86310751e263fb87888f4b1fdc3d2479b8fee1e6a3c2c8570f09212e42b884a902f215c40b47a390ae1e8a410c88910412076444881c8f9f22243e747e391461f8a3f8c8b10fe11df6458877c903f22c440f480f917a203a3f3c8bd0fcd1f7e44087de909b220444c482b912e20aa0efc8ab03bd1e7e455879e800f22a400344cf90de133a41ac86d099d20c643584ce88fb215423e482f90a211f2407c84d08f91fce429847c8fe3213c23e43cd90620f323efc82f079909e63f982788efb1fc413c41df8fbe077a003c77d000d1e163c280068f131e24003480980aa48d227fc0f523b10f4639583d0821313fc08447498e4e1d223fac2df22e91f3602b91628c8f1cac323418381f2060a3afc7290ebd1d8e39487628ecb1ca43b2414581ee05120a1c0f702850dce1718372823f03d408f411d81ea047208cc0f50231046e07a811a828303dc0a0430985be0c22187c2df061d164e39685928e8f1c9c3a347458e4e1d123a1c7270e850c96170832483d703ec0f5411781ea045a3a5c7270e950c2e16f830a860f0b7c18347cb8a7e49423c0c0570f011f2616191908f33016c89046db85be451a31ac4a921f1165e14482850499017e1a2805e825b148c07780510259158e306855a887f11f413c843f10a51356371921a898314ec899446f858243a221fc8630fe910ce3fb87cc882f023401284ab06de0e52186c233051d0bd68da855e83ff12bc8b5405f80724664884841680a346d42b040279d3a01440a58fc3004e012c92c8fd0804f3a7401380511f8637c40a581511f6a017c02d8543028e495c7b680cb24a501b6388826680bf009c74e8fd100a205447da80f71f86052c02f823b00ae45740a0405f9d3a3db492780271d3a01440a88fb5061a3cac00480151eda0bd47ab8fd1067a148416c8fc3029637c49088fdd09ea017c2198fdf23ea1b8c40a88171156215c404879f10ee48a42ad80a901ba182c0ff913903ae3c140c2806500d910ce11e86ff04cd0c7e07b823d0a82050a186cf6d004e3a7402881511f6a37c40a58fc305ea3d5c7e880dd028e14f491d414781ee051c0a2823322710bd60658e9c841303dc92240519d3a009c10483491f9e0b7c1a88fd5067a3f441948fc308660fec01f830d09e2136426885110a2a3f647ee831f082210ac2168fdf1eda147c17a86e30c6e1abc44c88810f9221d4028855d1f6a18340ad805b243e3f6a219cfc31d3a009c10483511faa0cf47e88329086610b47f0871108e110ce8db8e9c8863016c899432387ca0bde42d823f916220d2104ce9d087e3ed40248027087e3ed429182f705c2) (ReplayFast.packedGroup 6 0xdac1c245838536160c39c52138fd61eca908c53d028548168668752a3ff200c45351f58bbe1d4a8f8c69b0ea1471e04080eaa38b043c10b51b7879e10e28cdc6590dd946461b583aaa2cb178445d514f8b82445a8a0c8b7107612ca85bc059226122ee45d8752a167436c1d550aba3be0632852c44b0975209e41383a6a13b17bc3a9508581760c4c1d480ea8b07160c0fc506ba1aa2012824c753104e0eaa80cc49f0ca61ce27f7c7f311890fc61f884929f9f1a9c3a84fad85721a743a84f658fba20a27a7c51702313c7e4598ef18f1a1bba6f8c37309251fbe01f88888fdb00f408b478381561a4412744bd8a1a046221fc119022e134400481448613142c8cd42798a5e04aa132c3c5087d07ae04781ea83fb42cc14741958a4601241cc922b03b60ad40b2c1b10fb209e2043c3e31f9d00ae7788195203200ac043814d02ca00f47f74087a0920c247788f4f008a021c835802f00c6094c43b879321be065480c81fd2456088413290ab09ee1584370826320920c247788f4f008a021c835802f00c61e548a1802b03da082c8a74265832a40647788f4f008a0c24043906b005e018c3c990df03fa48ac11090490f2a450c88a802b232e1e0c0b38fef04ca14140f6810a83fb41241848ef11e9e0114043906b005e018c3ca9143222a00ac0ca9019097a148c85591971fde042c0f681fd0f06059c13247839de200bc3898709214a480c85b41fd897a3bc4043906b005e0c247a7804500c61e548a190490056065480c85232156465c7f791a3030a1e4c86f81fd044204a40d0862702ce075a1acc4e30d150c26043906b238a3bc2043c0871e3d0596015819520323bc40a681511fde41248e390aa810f00ac01f819520323d3c77881652156054429180871be242dc27a8309214a0d4437492190fde1582184c165215600ac01f8087032a406477881511e9e0194014804507f60c241ba83590f2a481403143599de200a43cf806e810f3d3c04390a506aa4272043c329010e4122103c4dd2499021e0ca90191de23d3c02281652156148c0a892190f26437c915822104a621dc01580870ac21b843748263041e42da0b2cf4f02ca42720d3c059087505960158357015e4294778913f00b2033c7d6402ba0923d94778802b23e902268a0810a80573bc4065802a810f13c427c84f51fde42dc020921e80f7146490d402b9e9e05948558ef1005601140ca901902a24844031879321be0e640778523088648ac0d3807b210a07f429d8fad00b210b4893407b805601140318793234a1e5416c831500f61e0c0428089010e08bc3f6842282cb3bc48f89085032a40640b28fef029a00ac7a7804502ce46dc031820703fa189c3ca91151e9e42748b290a50e260d642c051659de200ac8c884f10a1645928c8c1fd0a6246b42be870906ae42dc901906a82cb07f428681650c4e46428b2d16520d5465e01e91c6a323465c8d646438c8607aa8a5c03d0a2e084c08e4fb586aa3ed2738c51900820c3a218c7fb059908ce290833d005a081627c88928333060c147419583fa14f47788e71037608140a581450286004c00484310c4e42ac0a990491fde08dc1198199051e0654859c591030510c60fe81bb0a7a48c40fe81bb0a7a052c0a2800902863bc473884312156054c8248fef046e08cc8c84431829607f48d69197209108160fe81bb0a7a3bc410290ab2442057431380571f5a10c48d690490e2647fa218c1fd0c4e48c2102c1fd0a7a3d3c778820521660ca419e8431210942ce77892191e3d08160fe81bb0a7a3d3c1028fef02b2051402d909da10a0e7484e4205840a412243fc4e309a61a2a102c79522863bc40168855030a13e4129887703fa06ec29e815b028a016c842833d0a42157c30581d683fb42cc0fe887f2156484c1028fef244a13e428e914b0abd48969098f1f03fa3bc443b82531e9e486601491fd808a018a102d0b310fe42ac102914b8c224272102c205214a47f41298877242642cc43f90ab0a3a07f444c855f20d613c427a909d008242dc1cd83f9210a452c91f42059de242cc0fe8205203201249098f1f21763d3a102d1fd24323eb4738805702b248948358041040a41228fecef123fa484c7788f1f005207f40315219a4263bc478f802903fa011c031904924323fbc43f90ab0f2a445478f909d112e41ac0208ef1216607f49098047242a13d485b84f1243d48963ca911524263bc478f802910fe42ac27b916524063d9485b803d0426412428b81610239487e0b0820d0239486e020923ea4333bc402392131e3e42cc43f90ab03fa13e490a909ca42f00a403152158052147430888939126018a909c87f215648467789205869e42728ffc0cf214947de0d48398a39f00fc6f8430b8a160c2a8e3c1650a1a4626105811c90ff21fc0b39048a273016489f50bb8a5200a48fb487fa1664274909904903fa42ec89c919710fd44e684e8f1f1de241ac1c98343231142ee85d8fef213a0ca47788f1f005247fc0fe90b300c61e5488a88a9242a41aa454c505115142ee8599139213a473c83591c7240a14347788f1f005247fc0fe837b00c61e540e991150af646a428090bb0e0242da8e7d2050a1a42cc8e7909d242248561ab921387364212908c1d30af9473e85991398a6a44e28e3c329239e471c852520f86da164a906c5350af9)))) (q (q (ReplayFast.packedGroup 6 0x4632918c4d124614df605b80d6a6f702dc7c55379851209fc8745377851209fc10b5375816a32429b9c49f0e754dc60f28646a6df085c10c936d807a046a9b5c2ad059d4da647f890309dd4d9e51f8a4309dd4d962cf8b4ca6c707943369172a6c30a7c9afc0a7269107fe35e81fe83c7078c012535d8cf61c5a9adc4a305f64d6699f8404a4db463415d926c844706ac11180e2a6af12ac07053458d9e4d129aac009224e0d929a9c36d06de060a874d0fd21d20a3a9a7c2af269d4d460b5819ea69f0ab45cb534d83ca0a3a9a5c0bb01c54d2625380e0a5e70a3c87e817b09dd4256977918ea017402c9799094a68f17f427753458d9213ba205c4690815447e88f8766a63b1ee498e53438176039a9a0c80305a14cfe246838ea4df1674937533d8bae06b2205c2fb08154cee27785f70276093299cc201033d193e327925e8bef1ae436184ee8be717cc2fb84eea54f12ac9535085856e42128b2c2bd22c945c639191709d3b0cbc74e52ff8c5e4bfa97ac52325e9498624b9260913b0d0444e50bb809e42ea96bc67d25ad0c1e28a83068ac714742b1530789ea4c1a982c50326094ace1d892b2a38b0a7c8e2423382a608ca8fbc04923ed22a601988a8a2c700ec8b147df85ba1f7a1e6c2dd0799077e07981de9f9f0ae47e7531b85464c6a97dc15d25f509e602a8278a4bb12b492e52c38a2e4b0a922c49f24890c2629a8308a47b0d1c91e40878072021a7dac03f1f69091e29b824690af014c42b50e5852e43928d0d0f72341190e1018642a1c3145487051518082454294ac4ad252921be02d886e89ff010427f53378e4e0aa43a585c50b6e124c1e984eea6670afc86890cd26654cd691d916f05a54cce95080e70d2202ac21d533189320ef425c48bb877222ea997c0a501c14b5e0f080a725ad4a8615f8750a3a704c48e94307860e12ac950532d853e11bc995c48501c14ca605990c2a64f0ee4991517da2fa039a992c0b501cd4c8e22684baa64312dc98fd16f0ea14c761b5849d08f94c6e33b8744a6330a5c80c5317807e0fd491a53158b921d22989c2c50bf21d82124c6bb04914c4636e8e5c871b0e2c1c68492a61f143c9694e9d8a4200bc27b930f23ba11642288e9d0bb54c3e017887310e244548d285db08924b52986c3a901c9190e0478642873301241cc50e1807e43822b1c4f30ac54b9e31192e6a6171624984c53b0bfd4c1e28f86e30ac14c160f9810a85eb0bd4095405180a204aa981c6750e8d443e282803b221d1d6e00c875aa21f46a488791a29f87437c8d28fc310114c0627b91a8a24b449439d52df8a0e1c3c96f52ff8e7e1dca939c04124e54bf63688254a5f718b429b92e4a5f318b428385cea41b18b4283920ca5ef14e43015273833649ca90fc517243d1e5e03787a10f2d131e0a680628253487c08e820b081102e607790df025604a426380b9000d20ae41591a8a5eb13cc0a8855ea5e7053c01352f1a31a4bbe86982cca5db1c2c238519580b6465290ac34f09f2054c90a52eb8faa1ffa974cfad219e463a973c53b0d494b96283857ca5c71af421b52e189b2009296fc62b0af5492e2c4924aa5bb1da43a347bd8f7a041a96dc6ad05e54b663348646a25744ac2e6519da33a01c296bc25904314a3e01e928e8467012c11952d580960c52969c58923750d8e16f82e106c54b4628f86e70ac14b3696592cca59f136c2e952cd8e1a1d1a965c5090e0e15e2964c381069246a22bac57506c14b1e15882cca58b02d40724851894a0a8c42852c3841a0462960c5b50b7a13ba95fc5110a1e101292ec76f24b94af63b782a9095a4a5488b866925614aee396858f09254ae62df84a9079e118c17d92a5080a43048c552b7887a11041e78472a56b0f3c2318406a51f084c94752b389320e22958c5bb0b6613ba957c6710d0213ba956c4dd09a21a2a955c36706be14d489352a98f5e12ea953c0e1239e0e4a952c56725470c5c1ae52a1a39e038294fc48d091210ea94ec0e903271ebc25b418f832609b40c7529ba0ba3b741989070a5330cac1a18eb6a52f0d0c1a08eeca0d34184767834f20d146e68dc922aa52b0aa43a35293a19a48ea948c3c508920fa27dcc4ad24b93a8e7518fe702a23ee2947c517023d4a3616291418d7a12bc3b1485389324504429528b8b7e0e3a944c3c5101d4a1e0988250a4cb17e493248a78766229a942c80308f9499616287648fc7195414e859f0e6e22cc45a87e30faa4992941d0c50ea14a062a08142812b0f5404a527f8aaa42c293ec16d024606b20d8c16d010206c2929d253116549ee2f09279857e1d4a3c8c7910ddd49de14c927581fe07ea939c513023549c60408f6583623d941d543598a1e0d642e7526f89421cea3e8c0830fa20632936c7db036149ae2898118a4d31afc3b147db8f6e1f6a933c1230355499607f818d04ee07da931c5170a261d2a930c45307d106460b68190a4bb0aa488b52598942214a92bc7d30fc2495a1c4c36b0711495e0c8827703f1495633b8746a48f143c92348a7856622ea3c8c791114d494e41b83e8a4a304e48e9524f85da0bac3c28834a49b0acc3a852458536197c39c48a59076229291dc2bf23e948e63c783aaa46f12241ca52358a2248fa919d0f70e7148a634880ab04a148961659221a1c61cea45dc5df117523064608750a437) (ReplayFast.packedGroup 6 0x539687182d0a9c713742688684a4670a5c91954e1a6320a5c87b54df8562537625c87af01d1536e22e8455199d536615d929ca9af126c24c84971a5d5356158929ca9a720ec25d54d1889a117422a8d54a99f113422e8cd8a99b2bec14e8bae83470aec0d154538cd6514aa65c2b323e3431c8f854c989d2135c3455465894a5192923d295248e3ee2a63c50f0b9d53168a8926b0725530e252918b0e8d08b622880b528224c920d1d0d10fce020c07181a3045953060049126a97f051412854bd818a3e2c9bac0b326e952ee15b9492a947145c3435485a946521462554a38caa528aa5cc513023d052602b8148a96f006c0f381fca75f09749d74f35894e101a0b2c16d02c93ca625787649d133ca479a81531d1152d62e386730e8952ce61984491879484e15b92129d4f03fc75354b1894a1012a57c50f0d1952b687188a0a9570a949ab54a9894e0a9499754a780ae024aa52cae701fe2db2a51c6531865528614981f8a93f167c87245298a4614a430a549d852e1ceaa4dc37919f1526635b83d3086d191629f8644a92f02749485495a31e1a74a49c7b30fd64f02a0ec463283952460b682990ef94f060ed93c08e7b0a6c39e53f9815622aa9d2c2bf27f247c28e9c2c102620afc8e993a50499523e3e9877d03de0632a1dc6c508ca1c629b2d3651a822dc42d08d82a6cb50ec2ce9364a87750ec5b65315854e4c52a46c2a70cd21d1aa45c2a7051d522628985caa8ef1af4a3b54878d7e1d9aa42c6591abd198e34e8662a907025c0fa5481857e4252a16c2b3285951fe27084e70bfd51f632f849f013a160aa3dc29327e951e614d926ea60712949815467a8f2519c5f554798bde177c5f24fcf816e3f3aa3bc465240106ce0d987f8a8eb110c9f15473855a0acc6505471816a035aa35c4a928d551be05586910bae22aaa36c5950c921d2aa35c5c5277b19cc3a1514785864ef232bc4a90e921d1c2db85c5228d19363268657099d51a629a84eea8cf178c6c254658cea1d0aa31c4472335518609888aaa8430a24a10545f8c9243628e4c1db18c13f3e15c86a723923f3a895c50f225509ce0f4866b07a106ce8689444835f06cc13981aea25344a42469192a8bb19e43359346a6870adc9a1545ba50248443b35459857247d2a2bd0cd0d2249328aec04122b9484e05d822f2426039aa2ac5090d0d514e33c84eea7ef12241c8466785ca0b7c2024663a7ee1fe225fc667097e198aa28c2b323e9513e14a818ca68f17ec9a3544da19a1d42a25c2a326de1d2aa24c2bf01cd511e1518683094a1d2aa22c2bf01d14ed69da8d0308b23462a1fc555287e4062a21c5090d0a13742bd5441a1a6463aa1fc459287b194c78f543b8b5234f2a1cc31706c950de0be88b0a86b113c66a5433812e0382a18c463079e44a617d9128a85f143c2e641158146045410d542da18e1d4aa10c755284150ae4438614a3bf477c39b5429895e1d9a9afc2a126bd509e10a940b023550965938b7325d22dbaa11c5130b9919b60f0867b0cda4cea358c72d0d6150860df824ca83f0f3c23184a3283b0bec202541b89464362113c2b92542089c073534d8e564d3296ec2a30cee4b728a6c4a32299506622c8d50a82f19dc3b49294a82b192c3bf539189560a849c853e982464fa2a09c295059d4cf6090933ca8231ecc3d580d6a81f27c44fa8024a81b43c425589f4a80719f425394028f070afc86890cd0f0549a61619268a817085428b8218a813477c39e540782da4faaa02c217051e03f40b5818ca7a311249e85403814e4362a00c4a10b3a1cf29b7c2170a264dba9ffd353051d4ff62558396a7f712a42df874aa7f323143db9324a7ef433495053f585660b3a9f9c0ab2799427615e909c831705b40c550d988ca43629f8c6bf049d4fbe251838ea7db14fc36b53eb8bc649b2211c69f078a111c05d8422a7d31f6c0d553e78bea1d829f2c48f090a101a9f1c0ab01ad3bb62988eeca7c31a7c9e853df8d3a1bb29eec29f042603829edc4df09ca17fa9ecc53d0c014f5e29b857aa74b1a4405593a4a7ab2e5c9748be6a7a70f4c35b866d26e14f461e2917ca3cb0afc8f29278a79f0cbc76853cd83c2092a8dbc319236d4f2e8d6857b1ddb14cc3b34eb39dda3aca9e4c7e50b5d4f1e15f8fcf01764792100c201051d4f160f086bf04994f0e1ee9028a1df112487753c1816608ba9dac45f08ae35720a0d2810f32050402b843c9ddb3a9c0a78eeca73f07849cf846f0e564ed29d3d3a7193d4efe14b8738a77b1b443b353bb8cee4ee63b79294a76f02ac073531b8b821dbc98d53b583c211bc160872d26754ece2fe916aa7631da435f80c90e8d4ebe33d811104354eb62c68182a757165439f818d01fa085a9d4c5bf0e914e9e575812317d14e968f292a08f074a843c180e6a67f120499f53a381f6078a91bc47f246d4e86396817b051d4e7e14f81130cf6085a111d0d10fae088c041539d850609ec10c539b82da06329ccc76d0d1d4e5e86980e6a72b076404153938ada19ec38d5391814603829c7c1d901fa085295ac2fb25694e3602b8144a22344442d75363813e028c012535d858607842b8876d26c61a3c35f935d0f9217c42fa824d049e1d6c8dd802301854e2e86980e2a7130ac49779324a70f4e0c167538585f60e4a9c1d0d301d14e063fc937fa1a2)) (q (ReplayFast.packedGroup 6 0xa427992c8a8cb0e048d454238c52384aa03c72d0e4e501a984c72d0e524c22a03c19b28454fbe21586de8abb13cc306855ca787397c19e8d9ea6b3393c71e83311b554a0e39387290ee11f0e6ff8de51c2e1f0c712523da47a367c72183311c5d48f691e8d99067638aa91ec32d068e366a8dfc5191f6943ee3738e24a1cf385c02a8dfea0db381402a8e40a09f1b9c70d4fcb8e5a1cac07a82df0a3213ba178c4fb07ba0de41784fbf9c8a38c41988da090570de427e882b07813ece1de859d2249342e27b832f23b932ae291856085eb148c17a41a385620a4c0ed82c903461fe253ac2b3111f126cab048118bc245c2406c2b1230d1f1e04094068f370a742cf91248e63126ca6e46f185823eca330c0b32822463a264c29f21ce4e8430144bf8f421f1a1abc22110110c9e193907720b20cfc83e4327864e419c195908e864f0c4419984be83df1bf437a8ec30df61bd437e9041064e07bc37e86f5099240d41ab87ca89931bd437e903f073a3cea263c02d098d07be37a86fd0df6410476181ef064f033c7c541ef8dea1bf481f90290df64104378904f1d8648f4408879b0992040c0f7832706bd07be29987cb206a07bc2be8627073641320f7c04b005e052c0314165853207bc1cd82b502c916c629791be89931bf437a93ee897f4184196907685f30be487d812e820755cc081410d80760432081ccab0e6215bc28585070ada1bc437d86f502062afca3294b528d62ad453a8d0b1565040e37a86fb0de21bf4285949b0dea1bf42868fcd0dea1bec37886fd0a1a142c65584bf020603fc655850b0a0e13c437e86f10dea1b8482790292096176c405880d0fca223c33084c90b620e0478847879f963efc1ee8fc4897f13c43709041209e40a47e693c3007612fc3c385da9a1716848364cab8dea1bf428685070a161cc4655902920963f342ce859f221d32ae65586f50dfa14342b78fcd1a1632b48024d0ba4924a0479d903503760e948264cad829a3b0a655c7310dea1bec37886fd0ada141c28586bf1956410482593c30b3a342c9ac8cfe99571bd437d86f10dfa15b4283850b0e6232ac34892829957410482593c30b3a32b49ac8caaa9374f0c820528385664a0ca804731aae61bd437886fd0a161bec2b6856b20821cc468293c3a786413a9f7c6fb2ae11cc639886f10dfa1434053821a8e631bec285856b0ada1cc460d86f50dfa55c2398c6f50df61bc437e856d0a1a15ac283850b0ade3ee4a4d9573157632cc3988d050cbe413a398d04f2ad60f5c820902920961cc49f78fcd0206480c40688492aea1a44370956d08c2539ea73924caaeb113468b55738dea1bec37e850b2ae3410481483471d855296a528c46a93715bc2b5856d0dfa1beca4d556f9d6a0f74760549b9a3e2bc40308ebb08b6360a9f7d3ef067e526aab6cd210d7a343aab5c48d09061012836d06d217155a675f8fc9029a4002836d0a707ba41b2ab3c59d217155969998858a6b3128c9ac51a18526167c8d0556381660adc7e34fcf83b63f3a0d9c1b305a1558614b9184a4430a5c2cf92212825547633b951caabf1864443885eaabb16fcaa6555b88ba12eaaacc2cd29a7534c4005557858a1d82aaad4c52aa703fc01355518976460c9fa554fa2de12eaaa6c76f28c9483e2db920eaa97171433f874aaa930a4c1665547810242caaa2c44b096d4fae04093eaa4a7491432f9252aa87225435753c584b24f129aec25926b93a760258e9ca5ff1c1497f54b5854e52d29a5c2b726954b5e15092d6a60b00dc982419582a2065299bc4ad266d02e602680b8a4af0a6492b51218dca4482892c49b22494e8e150936327460872aa0c44d133954fe22d8455195954f63628436a40b481425b4325885a0c92772cec906823b92a9dc45d089a2d9aa9cc217239e0852a9bc29d0e7154d68b792789fff0d8c7ff8366aa671454187553187f20862a97c2b1264954b602b91d0864b0164192552b9faa12e2a94c54309dd549e15f9170aa4b117422d8d22aa47126424b8ac2aa4306042c9551f9d6a0cbc75b5025a04a0cc481644318e7643541598430aa17418c764950b1dc95476151874aa9cf539c462531fa63e12e2902d20510b1546e141827b042d54661599186aa2f12eca8ad18305a1544e256874aaa2311a41b2550f86c20b7c17e84eeaa1b0acc8b855098b82511a83cc0c10871418ea849063066241e2a85c32f1da5542619e834920a5541e24c84971975541624c84971781540e24d84971439540614b93f4a9ff144c2e954fd81be43c49b154fb8a12143410b54f98a1648faa7bc49b092e3342460c69d0d4e3362118c8c1046153d61599184a9e711542268cc8a9e311542268d568fef1fdc40054ef8932125c4f454ed85464abc3a5538381563f1a967c1e10586092a0c9c4d1259d03960c980e4a5e71174226845b1a210fc61fb83f0a42b012490a52e1853e4bca807c27b0ecd3ffe970830e9fc70aec5d14b4187022d027eac7af01cd3f1e0c980e69f6f0ac49c14fb3a68a1d9a756c72903c23f52754cead1f66053c0a98ea89f673a640a88fb29d5b3f1c7ff814d1d793a7e7f18e9f029e054c7564e9f9d3e05447db4fe39fc63b940a6900ea9d7117422d8abc9a0f117422a845b1a0d242614a8297121153a624d84991989078e15090fd03c60a3aa73c83b0971) (q (ReplayFast.packedGroup 6 0x12c0178db51586394c1b08ab5157e194c6854ac382c6452c72c84cb0e5a1cac39380f50a1a376472a838115863c126ecc50d159b1cb43938dd90b952b0e56688d9158613bc329856915953c163938ab5157e0f743298e51157a1c3472e4ddd806a51926ecc62b1cb936ee6d68ddd1bb1187e286872d0e4e36e42e5861f073636ea6eec37b06f237746d84ddf86220d826eec1631bb72e542898db89bb336b433283110996058c5598ac31bb2465c1b04dd98cca058c46c8727159a132c55983110e5a1cac07a8dd90ca62b2c1b0850d0b5d37666d681632296388a6d6c6650622132c0b18dd71b5a2acc6ec8dd515860d7c0b18727159a528c6ee865315961c446f04dd99bae36b433284cb02c61214247840d27ca145c6ef8ddb1bb136b61bd8dac9bbf1c1c3948ab315962b3c2318ac51e0a1a6c6ef4ddb8e5a1c9c2908dad113a182c30985cb1bb50d8e2b88362a31308349f2868c9c6f1c4436e4e318e561ca42a0823d0dad2a3e55f8ab50cbe2a3a6c8c72d0e5206ec9ec4b9f82a2384a5cac03d2311228e73586e31cf9222e2f185ef1a411b6e3b88daa8b5f15a427744cb865216bc36d84cb11160cdc1988e2c911736741958d9889970ca42d786db0996366c71583431c8116be19485af00f619962488485072116be265888b247a16bc0b183290cca160438693589117222c2d784cb015e22364468d9b1c820d34721488b8b5e0ca40b1888b0cca1602446c88d1b3a0ccc6cf488d866e0cec728466582c61244242866522a20e42445c5af0996058c242848f11164574451923c91170a04242828b091e19f420487130431199624884850b860e522d7c5af0996368472283371ca516be26584cda362367419e8e408997132ca9491bf06521334718855d8db615360b18491090a49cc1ca44cdaa520ca41a78351099a15742a681510b5e44bc70045af81ea14643278e048abb1b842a78fcb0aba1b8ca0395311cb1157624582e101ea121439684910a32191472d454f8dc21cac3948e2f0a9e55d471c454f8dc21b8c70a95311c6d15367168fcb0a76395c7e5851b02c6153c2ae854c8a9f1b6c1ba816322a20614439887b0a9e15462c3860d0b5d153e0b1854da4e63952266d529065238b40b1915d00f655b410683f91c35132ea9491bf0652058c6d08d9922a2457436d807b0996154427984f50a9a153c6d18da70b8619f457744cbaa5236647e5853b1b4a122c17080f5090a1cb424885190c8a36a4194807b07ae1b6c1ba816322ba07b48a88185237e368444584cb099a36741a586111b3e0fe46d386e30cca22343f285af1729222e07a95291b3214643278d951f9614ec6d2848b05c2121439684910c8a36a48df8da11b3a03bc194807b07ae3f2c28d816322ba07b41a58d9f07f2369c37186370cca222c3bf8587172b49cc6d1491b9b2a03bc29d8da51b52146c14682870e520a2c0218059063a364412a81c11b1e08ac0d48b95173e04bc540891b0bca1a843e2855124bd54a6a94834106923672a94d1bf2a5236828dfc0f50a1a46faa94c3431ca54fbe39587290a7e4fba7ecc02f1fb1193e396872b05c254a22d5c87b0c9e16aa0b1c15902c54876884921c8dab1cac39486d4a59313d429091dd11321b8430592c88dab150436a416382c2058aabcc72b0e521bfcaba53ed8e561ca49f655318e561c9ca9855779b3a0d2c6cf55758a7e10ac36a55738dd2466290ec4f706924872ab8c3491c5955b627a8e58a9471cac393820d0e16528aa98c20d2945538e1ca86daa9371cac39486d50dae104411084c2a8d33914733839b1ca547de34d8e7e8987130c2d851bf8e5a1cac17094689a1744dc6854fc38f86372672b83a51b911f0e1ce839b1b99058e6cb8dff02c638547e591bf1c2e14d429d8e1d1c423f0c7e5853b1c4214d470e87c310e2437c8fb8dc2a80f1c9c37086e3209e388c1fc94e28f873f2c29a8e1d0f864c261a78e18a5934a0c71351bf9c320e746e147c3a5ea074670f94070c5e389a0b1cdff03a2385c0b18e1d09ee365c198852f005e01240a588930c16501c70f86131c3115be5df85df177510d639493da83a31cb439580f505c2074470e850d28d107466ff80f503a2365c02484351c4a14b4170814b069215bc29d8e210f8622647e1c60b0c1a501c70f47c3869200bc02491368adf14b46cb802f02961cb439580f509de144c0888e1f0f8621cc88a8fd91c3110d6170814b0e5a1244395848b090a1ca43e584350a7e191419486df0daa13c42b782210dc204b470e41d182961cac14387290516092c0b18d971bfe38746f2852303a238948df92c91c2a4c247e18e170a7e033c36f842b1c354c2627b872b0e5222642b0860b0dc2501c880949b1c3d3f0e29180491f8621c2964cfcb0a72388424580f505be121439684910a32191470b839b1c3146fe1a4833d1c2a385c29f8fca83a3365c6ff8de502c638740a58281051647ec86f887103a24b24194835106920cf470d8e151c2e46fc27f953100f54b269838e23251e032c6ea47c38e561c9c27b83490ac24c1c37094a31c4507460b18e1d1bfe052c6f291fb21be21c43e291150a46365c0e8819b1c3e36c49648e150f860ca41a8833d00f6386c70b83f92612388c71086e30ab91f0e2798dff1bca47ec86f88710d22148c3e1855f2612526e3068e20a593) (ReplayFast.packedGroup 6 0x58c39484f7233e201c88a90df10e613f456788d509ee13f4179837f099614347058523009232ac91582210d3a4fbc015450d89ee13f417984cb01ea193c28b8e6f260e00acabc8e1e89fb0bcc1bf80030cca132c0b1815106ae387c70582652af2016c43c8e6f005639b428f86e30c22156a1bbc2f3237e0dfc33284cb02c62acc1ab8e6502a244bc70542f38cca0bcc1bb83571c8d0dde1798e2b06ee391427b800306fe0d8416b86650996058c39687270e520de47ec8cfd138e2acc403911502a221cc70b8e0304ca23647258e490b0e1474a0a856286ef0dfc1798e2b005e000c33284cb02c61cb439580f50a1a144c72384fd06f246a440587e506ee06142d78e490a6216b4277860b139246b4727870d06bd16be307916886ef0bcc71580030a26391c1bc837f005e132c27e91a9100e143416b81630e5a1cac07a84bd22ce004427783771c96083470b437f85e60dfc8df8d9a8b5b1cb4395853109de27ec3128e4e8a270bcc8df86650a2618ac727437f85e60dfc6cd4551873e371a1bfc66506fe0d5c6d142f185e21ba488a88731fa110d67078485091e101470383dd284634aa1bfc37f05c2000c26581630e5a1cac07a8da11b4a366429d84ef0a2e369c21a8d8d0c2613cc44b911510e6156c2918d9500b621e221ac6e30dd236a46cf95791b2d0dfe001839f1b1d0dde28d85310a6614dc7248e4d1c06161c31b80ef0efd09960b1872b0e4e145c8a585fe810f480c88495728007199400183571ca9000e70c82f31c8246fc729864b1cb210d42d781851c5a132c0b1871f010e3814924805b044208f472d800310f2395a001c51f0c6e13dc16b85870c1a158c344887310e21d3c43d911524be17a42a885ad01e2000c07986af06ee0dfc39982650bb5021e1798e41237e394c3258e59086a16bc71684f70996021c26886a11cae22742b146a1a37e394c27b84cb0d422276439911511391a86291872d0e52156c30581c50c01021e8df8e530a4603bc27b82d705c2132c0b1872d09221cac245848501ea19145ca84ef1cb6375c29d8637010e432c72b464b82c61cac3938517229638642ffd4a3231116be1798e41237e394c33284cb1b6a17fc72a85af0d4239622d7c5af1c3117fe396872729fd16be21a8e2d0e4e0e042d78d4b0bfe1c4472e45ff8c9238b42428727091e394420283dd1a5d16be71684f71bba445443985631cae0e043248485091e39742d786f90e22396c72884050a3e0f742ad859f169116be5a8859f0c52351221ac6e30dd2396c70c95791ca10bce2d78db50cca0bcc21a85af0bfe394c470835711be395429082d90996058c32587ed04163862325c4f71bba44544399145070239642428727091e375c20683e316922794697859b106a167c325855a91bf061421a85af0bfe394c27b84cb1caa237c72b85870c1a36d41c091111bb9237e2d785ff1ca60bcc396872911bd238627b84cb0e5a1ca41ab8e551b6a0e046ee880b0fca1a840c285511cae237e46c8e0502a23672350c163258638622ffc5af0cca1434566850d0b5e10d4332831109961cb439580f51caa17fc72b85270b0e237c27785330a6e396c702906d1b6a03bc27e82d90e520e046ee8807234a1dfc2d892230c6e1a543508e511cb21c1c6a648df8b5e39542ff8e570b0e10d427e86650996058c394801122ce06146da83811bba281c40585df279117fe2d785ff0c4a39722ffc72d0a621ca42ff45af8e5a1ca43e185af0a62189c2ff45af886a16bc1bc837b0cca0d5c6dc45af8b5e0e746e545af91be199418884cb11c216ba561c7110ee523863e188df1b22199428982f30c26382c0a88da291bf1f0c314839d1ba523660dd853d0c11235633283568b5f0d8467c45138e5a1c9ca4443578e5a1c9c1ab44359c5a0e746e242f385e619943968727086a38cc1abc51306ad10d61798e2d0cca132c0b18435156a2aca21acddf05e6132c0b180f50a1a10d4716872d0e562354277853111bd10d628682f31c5a058c396872b01ea238446c85af0c1e38d4298843509dd236607a816305e61434716866511b22ad61be8db291c338b471e862511bf0e6c71a45af91c2237c2d78aee91c315c42b388e109dd2366370872d0e561c9c39488d909de36ec71e489d9bba36d244cc6850e063972179c2f3012e0a04995461f88d22ba21abc19b0ba50bce33284cb02c61214394848f1b5a452c55a83d7080a342c30f803506f62acc46c8acf05e611a42318807222a2b2c5628ac721be21cc34d889915860d5c29083b911392b0e396872b0e4e03d428684ef0a66159c2e5802a9133132c44c8dd906af1ca473486d50db20d5c704461f9a16058c6d6914b091e121455a84050cca0c44265861f15860de41b08ab29133148430988989587058c6ed8163229636f430f83d7099636345618db68c3f187c6ecc50d0996058c396872b0e4e1ca407a837915662364567846908c613bc5658ac50a66159c34d87711cfd342e0b18dad2296123c2428ab5080a199426580f51a16394c2868dd91caa3c141c08db49e0b1cb439587270e522acc46c846909de39746ddc5670ee1342e0b18dad2296123c2428ab5080a0f5c33284cb1a1639546da8381156611a49884d0b82c6452c72c84cb0a262e546ce8ac3a43a4b2255ac1631b5a452c332831109961c9c6dd8e591b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e1a063c0390296025c26b80230032004416f882b0e0e1c4c50c80cb00c2274c2348467141e02744ae82a10436086408d81e12956031c4fa8efd1ef20dec7be4a198e261c1c16f8ec114323ad2415c03905be20ac7658ebd0e163bac50cc3e3141e11a423289d30626289a415c0230032032c03089d308d2119c507809d12ba20ac4fdc0c31f0120ae01180190e2209640638fa680730b8416f8039084e20ac82a8ed500c240b44e9870b08d241fc1f18a0e90570b843898eb70e261c1c17082df00c240cc80f89d307c611a4507442785c20b7c104c30d06be274a01cc2e105be082401c835e8413052c26f84d705c2274c2bf80611da900e60a584df09ae0b8416f83290412407c81680390af640ac305882b0c5a40ba104ca470296135c170801909d20b7c50c89fb04122b347498ec51b3602d45138463084e283c87883e3095a1a1476b4acd8296137c26b82e10022032c7ca8f750af605347b58ab583a6046a4fdca4714320b8417289fb156a25ec34f869d144e294c2578440956b27ec5238a190652052c26f84d705c20b7c55a8a27016a1a6c7498f951f1a294c017857b1f26182c4158f9725be3f748b04ab5812e0b8417284630882283c23f8a31813a257415080e09433110c01180190186118c2148a0f112e293c4d4943d263127ee194814b09be135c17082df20ae420401c857b20ea182c415862d0055279625492dc938f0a8c10c494383c20b0c9f84903aa3e0cf41a4901e91eb0b7c1728683094a1032470c6532465237e14991f091b3076c34f921291ab0b8c16f85c92219227614d90f724892266498846f12f5225e39384ad21e10e0683083811e35220614b936a90f7293c2d4890290f30acc990480b82a636aa403c85b21aa4912087c10f0262060a3f2c2c327891dfe05590c28efb0c343b8c51713211d3e17182df25151cce0408f508dd342744a146e3852a4e2236dc6db13f616a448346db8b3a167c47a46a185ee0f9a19dd06306760d441a390548c9712bc249432d865a0ce4765461f8cea192a186c30d0c3d199627284df09ae13a49b389f50b3a293a325c2df05ca52c2322ca1d05d2280a2a7c4af0a9d187e17082df0c3e3b24769832b1db5187e17082df0c3e0cdc1a190528c3f0b8416f905b066241ba2b1c2e105be158a309c2b72a5518362b8835c8bff0b84172953c866745b406b430d861a0b8416f83328bd30d249e745db869e3b122d7c0230032004400f83af076a503a199c5ad1d8a0ccc76345ad867e0cb4768430d868e0c322bac5571dd1158e81a9029065e41122aec45b0975156e42d84ba8ab303c4079877c8a9f0b8417292e28a9b0b8416f85748a3320841c24435886a27d228bc2df05c20d7a289c45d089a28c2286c45508ba286227bc45d09ed13f61d883b913f513de1d889fe89ab11544e644cb85c60b7c1c8443585c60b7c2518390885711344e7430d85c20b7c1a6833b20a108de11b830c86ff134426d85ce86f314dc285888122bd0dde022834f00c50d5e27c855e85e743840704265853a167c24d873a841b0204496416382c62ba46c085571a31058e0b18ae70aa62ae20b1c5550ab2345a020c03b0bb5000e0208e1904ca058c001915d0a321214247820d172a10241bc426580820bcc1328e5885e7010400185190e561c9c1fc889884cb0994001816322ba0a04145864904320fec1bc42659c6e010472e41d1a09e43ec730412984b24562020c16300060104132812924e6391a094c1d1000615742a68355025239c20e8c26503a10106132800302c649cc6d18e1f04ca000c0b192730a9a39c42ae8fcb22a2010490f81291cde0d6c2348e65073639b429e85391c16074c01581510dc6187c1dc8aee84cb09940018fcb05e646fc2988d9b07363692179c0030a9a39c42ae826505e60ddc1b287270e5211a436d42f380061534738855d04ca0d540948d9684cb000c0b1915103a60994001854d1ce204a42ae83571f9638748df85310ad20bca1abc3570aba000a1abc48b00060b7c07a8519090a1cb4248854704ca0d94322859502c645743938729072a39c409491590ee2389a094c0030a3201040b18485091e04a2132c0031f96058c393872904ca0d6c1aa83570a7a0ddc2a68e712a221dc4215837f173e39aa215c6131cd50dfe564837d1b7d0de62a68e7086ef000c0b181d322a10d5e001826506aa0d6c2ca87270e521534738951105e61dd431942f38e521c9c3b882f19cf60e6c72742658b2a000c248848529c5000e265816301ea000c1bf82f3237e0d5c13285432492016c32782210a2e21e4897912706ce104421582f106ee38d41cf8dc486ef3f6440391150bd221cc1bb8e75073e373a1bbc377073e39dc28f84d486ef37346e886e30ac5099617991bf000603d413282f105c21cb439587290a7613bc88186291cd50bc66e5839f1ccd09961ab837f0006132c30982651c02148c0a8804925ea21c486f922b156a088417991bf0cca132c0b1872915662b3c1b3844327de153c71c8acb0d4e119c562426580060d5c30982f306fe199426583791fb2445443992f51bfe099470783771fa20bc43718e072af238421bbc51f0a3a3844706957908690d5e001835711aa38cc1bd8db886af19941bb83571c650dde17991bf0cca0ddc1ab8e6486ef0dfc01782f3237e000c1bb83670cca) (ReplayFast.packedGroup 6 0x10d2518d52f146d23f608e8023003228c43b58897095e030c1549295095a3ee42e093a901c2144c1ff8fa3148e02d447e4a47861a0b8416f82950baa12641af89c894630fc45078a3113fe280c08e8a47094e27a4229878b2631291e14b872921e212bc9c489ee9463283c518466586521992521c297101928c61d8811d1353545425c48d1876212e244cc45d0a9b545425b411d8efa15344df8313023a26a4394844310a70c4c259885921a20fc44cb885311de558c8c6896f08de24822a6c313023a1dac428877d0886291c23f84af25ba11b2189c49b093226fc3a78996823b26a418989b7023a0c344c8854d04d2117481b411d935228c41898a431292135c0088443148e11fc25784710a9a234408e802701fe22644774a479352499449089f523190c4e30683130ac626844cd89490046006400880c30152027405a8f529463290c4d48a308c1b0b8416f830d0c1a2642189c2e10046006423484651322030c4d08313016a3e4a518c9bf12920b8483b8a310966423c42d90d5100a49144db899b08ca11a44d083131321290e4a489a90eda1dac4db89bf0caa126c14d8739116e20ec2598a3188861df2513d06b10b528662df8fb8941f126c24c8a0293f7027433049f58f5e12d24e9c4ab21e126a61f8895c92f71174ab1495d8762265a498c7af2ab5229645286ee92074a54317874a91bf170492e48db8b7e497244cc2a7229d21ee1b085470ddd00e601c887b05a226a243dc7f926fe0734498474f89521d3a415c45700c2036a332c473061917fe06d87ab0ffa0b322d7c903204a3af22b1c2e100460064172876d0f9212bc35e80c1088113b6a9780b52821109e0b6808124d90fc617182df09560e4201cc03907e2293c14b89a887e326a444b8727007209bc52184e509be135c0118019002213a400f8293052a25749b488d526be503c50783f114a6109c51385af118a1edc8c6918f1131109e01c826b14864f1c992897b0f6e11bc462927b12610fc6257842687130ecc1c440399352158c01c83f112ba505c52990c914850fc601c81ed07e20aa42568023002210d605480e087e300e42b189a90c3e11942ff40399352290c52783f100724b1c3fd90d524de10d201cc1ed149e00e427284d7004600442748a0f0d1a197c27685cb0cca02a47b144ed89ca135c011801105c60b7c25583970b9a02a4a5543f1949e158c52182e305be25741f8926f13ea12ac1cb935f0b2a4dcc50743f192ba293c4d488b9100622044bd83f125ae283a1f8c95d1172200c4d48a4f110225ec0f08259116620dc45690cd148620ac1f882590032250c8e8872909da006400f84af29f920ae527849f054200e427284d726ae08642e586650c923d9c94887770e06153c51345639352291c2b1895d1056293ca72901926be283a415ca43112e0b443fc90cd0bfe16be25783f08ac7291c4d48a4305a21fec86a85af149e225c2b18779095e17fe9c48a268b5f0b8c16f8655100a49bc39b849513ea16541cb456394860b443fc90cd21a2463c9c4897b144e1f241f8d45114a500e61f884ad094e293c5078039148e26a4214c29726320fde87192c6807326a41f884a7141e12b45278721090a11fca0680390a8e0b8416f83f706ba119c213c093144d0fde1f884a7141e12b4242847f281a12ac27284df09ae13a416f89d305d20fdc9b385cb0cca0eec82f43f787e2121423f940d0956274c2d784a7141e0ba425681d309ca135c16f887b0ba6417a1f8c09707e2025c01c854705be0b94063840d07ee11a438587030ac6274a1fbc09707ee0b9416f840d09ae13a441543f7812e0872104c2e10046006417284670bfe41e2049c3c5263a54ba01cc0970412283c04e895d05424d5c049803911b60fdc25681cf13ea139426b82df10f6174c7428ecd06f63b7a1fbc09704120fc65188a0e8413025c06383f7012e0b9416f84a7081a031c04983f1041211c21f8c09726be031c2328a4705ca0b7c253840d0c92110c4ae89a905620a4c16691ff0ddd024e04b84df09ae13a416f82e50196109c0498a0f094e10341fb89d307e24b2c383842910574d7c343442993a6129c17082e305be1c9c917874f0b5e3e4c1988f8e87e30b8417182df1f7e40941f892ed08523e441988f9487ef025c17282df094e10342318a27105625744d483e385264e22049c03911b6109c17082df11be0d8404e895d0072236c1eb842707ee059c15080cb012e006416f821903c20f8c0498f7891bf0fdc04e895d05420f5c04b82e105be11cc4e9825d204a086438681e107c640a21fbc09d12ba0f5c065809705c20b7c1fb847313a61c1c12e902487ef0a8426b84e91432008c00c84670aee09744fd421b8566237a104c7070e163af201cc2e105be00e410440c785be0b9479a403985c20b7c063803900c20d844e94039818e00e417082df1d96086c4e9832b2535086e17082df06c1031e06384df09ae052c2bf821b07ee0a8404b84d709d220ac50cc685095a0382415c4630d06289c52789a9052e4e221fbc4d7012e13a4345945507ee087615480e08437025c16f82e50436257404e8a0f094e103210dca470296025c26b801104360784150821d1352046c996893126be03841578a0f092a12b44708a4e8437052c13384df0296135c2bd809700222ad410d43e38196006450783e30126)) (q (ReplayFast.packedGroup 6 0x1432172c3c7249e4142104c85921a2004401c811d231a07344a3410f8a2e125424280390022047417082e5112e0fc43328443096e216442d886521a2435440183d90efa0824239846b021e1dfc220410f8d8a1bdc37d832f021d082600880390a2e121444b83f10cca110c08e8495096e216c86a83d901be08221ecc99b137e25744298ab4841300e422184b710b6435442c90cd06261df410492792142296c312896e841300e417082df29aa0e941d18f6120ee38fc82890ff0eea0f6410489f514151df61d882b129aa281c3b8c39f2409199601c811d092a0c4c170877d0cca0d8c3ba850d211e41f41cd90a88ccb0c3417289e312e223f4ab284b88c4b1c343ba4517a1e20c4c312401191e6004427284d709d200e400f850d0a2e1dec3428665136226dc4df83f10ca6172cab389968ccb125c1589563173e3f1c4c480b50f9228da28bc0390022007c3328897095e11b43b880110072007c44b890d095e199447e80390022007c44b84af08da145a479c011133600e400f82b10a1a36cc7e38b9f016a287450584af112d13561ce9086802300e4008899b138a125c22a84b710b243346d19278802324dc39380390046004415484ad1b661354510845529aa558c25b898d10ca200c36d89130102251c070846f015113561598937112e00e426a885910ca43448668803213a12c44938db7142a23cc46a941328a2241a479c2a9095a256401c8971038a504c4e788f2942b12b427284d707e2119c3bc8da7038a173a26ac4b70886145c26a4937807224dc50a4a5b94d2288498c8a6c942b540c4e29335136124de01c9503126e298452d8a1505660a5c4f4c455230924dea81893705620a5c7d9918508aa0fc44f44937aa064cd45364927926e249c22a8d8d220d36e622a85d49b6f0b846dad24d0d221dfc21e4db387e253ba27bc4b9096e13dc27e4da7a22e1d0c15194c8921b13f446a890c9b4726c42ef89c49b3f15548574d8da19a48ec4a34811857e4c9422692a88463076c11842bd857a204251ec0b30c251356221830d09a928c615f9324945b126ca9b49df9d6605340a99016939323cc4e4925913bd256626f84d7259a15e2486c2e305be0e4448683928f173b8c0a6900c8bb71e2c39d4335866a176a312cfc306260b8472485511c81183624f83c5013a494a189c3130071132e39080928703110c186836309a90c4e312838107e2175c1898a0f2a4d0c4e2658959062628b4221845d0c1a26da516c6250702175ca9a84b292b3132c312838107e204742eb861f29de543230fc2b30ea6231441d84bb0886117430f89588c4b0fc4312897187620ed44e4462587020fc4265811d0bae0b8416f84f724f20afc46292050f6e126424b897101d227a4258839d08c60d74312907c89ef110c1b184f69407119c1b149ff895a19d421a496f85c20b7c1ae846713ea28f21c0c4cb0c52132c08e83f1140e0ec4265811d07e2281c16f8623070125664ff89b714d21264a8644cb87e200e427e84ca8db70ac4a0944cb92b2132c51682e305be4ff47dc86db213d25664b793da899728b448684e509ae132c2e7490d89ca135c4ac85ce8db71b6c52d890d0b42280a516c4e509be071430149efaabe12ea4e9c2bf24090cbe17082df20c241dc197909693034a5c8344975854649524b8cd8d0e4e283a4b7c039003e1d6444b877a87030e0484f495f8772556a4acc4a90b99199e253866692930a5c937410f92e222044ef401f8032008c08780c11b66007c08e896f0ed225bc4a4898112be28b422689590cc125261dc8019004603044ba8f9e821f007c08e82c30d7e043c8a087610bae25242a74959813a0aa49818a14929325244d8895f07c628b24a4c9d3129227344ac49d38046006406189d31342113405a8f8b1f461c2c94a49d385620a4c16587ff110e0ee430c85951f712736a8a93269123096c943410f803e04743b4810f0a9f153c5188a5a8a9f153c14b829b1291153e1f884fd1b463ecc4f78996821f1da400f811d0e5212bc2a7846508ce110c38689d3141e13f425b885b21aa273c4a689df248a273200fc2a1023a008c00c8d9f0ed2369c39484e509be135c01180190022007c16186bf04b2250c8ab81e10186153c38182171122043c7564da7818236cc4b74d9f9b4e096400c80231b3d369e01180191b4e0b0c6cfc0c11b3e36ce17082e5095e1af42204dad8936558a4bac0b3016a25d26d3c0230032450406189431b3f0474a0b896f9b3e369c869896e9b4f0ee44d889811102296a6cfcda31b3e28c64df8a3714621ebc9934d9f893612e442c90d112df463c6cf82b112dd368e4d88a2d14b6126c4fa4d9fa31e4c944ba4d8d892a43c2685c47522f9290e24d8a42973f126c566c2970ba92ad69228948939f0b8416f89cf25360cbc529c33d1d8d291e3b49314939f0b8416f90510bd241c247ec9cf139a125c4fa441d9392273c1b5841d21fd158e410885e823b0fc447e8563023a0aa4529411d87e2047444b8a52823b0fc447e876d023a291c324929514a7283c08e89ef076204744fa8a43146d27d622689f52a5d27be1588a0f13de293e22680b51f8d291e1f88a4713de54bc3d8823f21aa293c9dd930312a227a404e84972521293e50793bf1405291e23f8499076212e424c80230022216442d90d121aa4efc51893bb2606) (q (ReplayFast.packedGroup 6 0x16c470987810882040c7184041807644548a180410cbe042a043c05f1cd6389c0b38ab680bf00dc72780cd006e393c02f8e630672148471380031bfa1cac2458729091e021c709853d01a221b411e86f30dbe36ac73e841102a64b54903886281a30044395872d006e393c02f8e63010e384c8dd853d01ee0ce42a38e2709161c9c2478e7f086e10543738d131a221c5433d864928a6145460b8d011c7a0f6c1ef858303b60cbc635825b156d021e19c80031bfa13e40a78055010e39fc96892072445021e02a80031bfa053c19c852109f214e4a4d86e1195604b44388221234a07ba02fcdab1c4e021c37f8e311c26017c01b8e4f067a526c29c80cd9cf60e6c72e408780be00dc72780031bfa39fc6d5802d00960cf40438de92366215a043c0371c9e36ac19e80031bfa00b473f805f0a4213e42a382d901da1c9c39480871c2603348ee83570dc2228c189860b0442034440484c31ce61f14219869b0d2a450c2678d250b362152189c0371c9e0cf40018dfd005a148427c872906260d8c34f832525aa469c8d1436389861a6c63a4325830a151c45186e1067a000c6fe802d0a4213e416c80ed0e4e1a7c34b92d5102a205c8a1925f10ee042c2cd835703da39cc305912a86271c9c3948d250d3a31ca068c0031bfa1cb439587270a1e50bc342818507ae0fe48b18e3c810f000c6fe84f9006e393c71387290476056c04340cd867a000c6fe804b005a44da043c33d0a422b0454c86a70d3a482496a405f8006202c6fe4037865e017c7318087006e39ac40980af1bd237840658daa806f00dc72e834f1b5500de0018dfd09f2021c02f8e63070239fc7138491090a03346f480d1006e37847da83fb0a220a1e1ca87f481a31eec8a190df10e647ec9838e131cfa03dc28a864e806f000c6fe80370e561c9c085930503da39f438591d4819b017c7318087070239fc71380031bfa0c9421684d1085e3ed473e8de1260e45249824087810e36fc72e8e3d000637f43968491090a1c9c1bd83130722443c559818503aa0b8c2e940879c7a36ac1a18e5c80bf0e0473f848b050e0a2c2478443019a38f402f8de9087610644378e1304aa08ac63583471b55017e06683811cfe017c89c8e6a80bf000c6fe8e3d0a0a00ec713872b0e4e147c3738345010e017c8cc8e7d1bc221cc107911500820f5ca578312819b0e2c29a8e6b072e0e041c585430a6a033402c8e1301a236aa066ce7f1cd61b9c709844309160a1c145848f1bd210ec12a84190456325406683630e290e2e22183811cfe000c6fe848b091e0e2c73584f907b24b4443890df07e237a421d91fb10de384a1f8c38107160f6471380591b5603443e68e1281a3000c6fe8e7f1cd613e4968887121be147c02480d124563784110913087b30e2c735839786a236aa1c5c72d0e56142c3ad9132870336ac3e58de91c4e55e40678e6286c7473c6f041ef8a721cac39491010dbe104418a833903de39aa197c011000637f4396872b1b56054c0a68e6b1c2603dc29b92fb09de142c71e8e5d06860c4e71e8e73000637f41468491050212146df819f072e06245a0430d855212b48e7838b0e950b962c08533020615f2171c5d10a220e42170c7270e521c343b942df8e4e1ca4561418f81fe063a08ed4f302390b5601792db00c5003600691ea83970ed41dc8cf8823b332c2248cd4821f0ac47e340c7a13a433c8c6403985265542011d3150e0618d200fc76f275100661da84bb10ca200ca094011818e00e400f8011094e1ca487884af0a2604741f884fd0976216c86a885921a2008c00c80c309ca135c170810f134226c44cb918d264a02d424c836b124209ac13a926f0fe226fc0e285cf11de3ee42d087570056106c7cb410f818e00e400f8011094e1ca487884af0a2604741f884fd2a2d031e0878011018e00e4232844308c60b8c25d8859219a434416a84df09ae0b7c4c8918d247624844d881cb0afe273a16fc10f0022031c01c846305aa110c17184bb10ca200c00892c705260b7c9af894c85c70fc44b842df80220a5c149829526be259447483b511aa187c2f781c5122d0b56008810f018e00e42318443138a278c15883b50976219440182cd052e0a4c5368969014e23d2063c011061a00e406380a705aa27144b489e305260fc45038499258e460c27b42d58072043c16a83f1132e257424c95271b4617bc0e6892085ab0afc00880c7014e00e418682e104121fe442c82d52a92253216ac3f109ee1264a3d8950841343448668db4821f043c4d082b10412110c01c84b1112e223c51b410f8072082422184b1112e0fc450784b710b24344a97810e8413008c00c80c30022135c27480390962129c0638667112e43c405386870a9e0fc450783630e3e00e418682e10856390c20e8de6821f271451889a080230b8c16f810f08fe0e44008810f091600e419782d505ca540c08e84b710ca200c42d90d510b2433417082df09621df410495272a021ba4a6a8313074a1dd482881c5140619144e442e58072540c25b885b21aa0fc41ec42d580720044197811d05c20b5416f874f29de0e04464899b138a265c4ae872306d612ec42c90d12a4e17942f582bf288a3f1c05880ad00f2203c1d282e48a1b41bc1d2908c86270c4c1709077074a42821c0c01100721d3ca77832f023a1df44d4432f8702) (ReplayFast.packedGroup 6 0x18c096815f0256022407b81210a8e000c396872b0502122c394828b091e085c084851109de146c2a08561086e1c6c4388d11157a348c60e91a5026e385c2008c71082a0ae41184109800a387c002805f09f2018c09680891c2e47744399143021236c20afc0051c3504ae0028e1b00be001409580cd1c2a385c0af816582a6365a0afce9d1b2d04b6395848b0e52123c370886d03a104ae89780628113017c0318089225e151c9e18e4281130d4419c912f1b35018e02f812b009f017c002800300c600dc044860b0c5237b46ff804f1b85022601b87270e521dda027c4f9009e3882031c0031bda053c6ff405f800a365c02f80370c620b8400280031bda017c01b8005025a05740a5815f032a018c70d8535005a18c47118dff0092470400885030e5a1cac39391152286480c8d18e15030a142c04484ef1c3e27542cf89da80c700b438f8e231c32385c6ff90e70a0614bc03187950f26450c86f810b234609e4915839d02c9065602f80370c621c9c39487010ee5057e0028e1b069a3862096c6311e56160417287011c320334096888d069a0d0c1848e2e825b000c1458281042e1244242848f1c3604b4184920d080a0e3c0af814d225e37fa0afc72715762afc5478ab30b3a39ba096c48f091610dc09684851c4a385c20a8ab71a02033c0a684051bca37fc02b8378825b0f5c71183e107ba375470a803f29f103360018dec8113141c31585cc80bf001470e405191521ab490b40418092131a002c03700061ca416f800509f213cc02f92ff1be9001617a8037019a0104028815f05be0b8c09680050442000c38f8195034a21cc438914321be46941cc82b5011237ec016810b10aa07b40ed94910fd2098c11780cf0e223982044c0030e521be417886d9082216c46f7802d0111069629187270e5206920cac2df006e0334020805102be0bd4171812d000a148c3938729032a21cc0d2c55f062632aa0cac225034a0b7c01b80cd008201440af82f505c604b4002852301de450c0ca925e844b00dc066804100a2057c16f82f505c604b400282290a461c9c39489e113ba1a742b0898f10e20a5c16590df0ff20e64102d0cd2139069601b80cd008201440af82df05ea0b8c0968005044a08a4291871f0e4e1ca431b86970d4615846918d2510e21c1486f8e7519720e640d28297038722bc1654195806e0334020805102be0b7c17a82e3025a001411282290e3e1c9c39481951a4a2b0465c829705961fe41028b4703862efc0ba8082840b05c404141958a46000c38f869d0ac221c443b90df04a60e642f381751cae37dc016810b10aa0ddc14c8194800b088417180030e5237ac7028e0d01da13e430882050a3a0d5c002804b10e6380c1788e11062a497c2c38e0b0c5e179469043158e5218dc34b86a31c1e1c1469142e3800605440a98dea825b0bd416f815f006e0104066805100061c9c39482e31bee383427c8523009204b491586e121be1dcc438860b06ad0b8e17a82df02be00dc00187270e5214741718049064a48ac18a90df004e37ec43886110df24bd43b9862f1be90b8e16f851d05ea057c066803700061cb424884850e4e37ac702802d0c220d5c439914310aa06146d7810905c6382a102c0031bd600b428e861104090c9628e80030e52012491590df10e24c1c18a80271bf2184497f92f51be90c5628e922b21be21c4393872909f20d5c09683138c161b843b942f585be057c01b8041019a01440018d9d1b2a36946c9861109f2053c0278d8e85e31be49f642e38c5e0b8c2e6404f8352013c17a42df808236840208037019a014473380031be638240a6815f005a47e46e5415f806e010471b815e846708cc1a783411b3108ceab88d9c83df52443fd40518e4e1ca4314877305be1b8438286f900a1017e00184f909ea37e2028c72900a2223430281a100be07bc6cd8d9d073a363a028c0030e5a1ca429d86010342057c02f81ef1b52364c6c78d950a3e13e4027814f00a107be0f784f9005a054c17888710466437c1cc8e0485e332ac2b0851f1c2108ce438887721be094c1cc83771b8107be0018deb1bf237ec0a88399236a4c1a02fc0031be638247348dcb0a5a013c6d0814d00bd057e0958e531cbe0d346d0412baaee0d3c1a88e50819b00dc06686291b2103360668041225e04ac0af87c30c223922066c041225e0334a34415f9cce0e6c72240cda25e0334095cdc91c81033689780cd01a3000c1cd8df704663692066c5511c91021e01d912080bf47642634041808200da02ac05517ba177c5f140558bde178c6bc4053911615ba020c70f02ce22f201bc32f008200dc7278dab066e3972020c05f1cd600dc7278e270e52014c20880550082384c0af86d5158247dc55e40419c4e017c73581670081015637e87131cfe105473140418022017c73580551cf614c40298411006e393c71380031bfa1cb439587270e52234c55f8ac123e613bc73e84f10a1638f402087c51012088435386df1cfd015601b85d705e23972029c05f1cd600dc7278e27010e033473d852700a6206421980d11c26015409581670e5217bc56040d18916123c3c0844108721bfc71840538b620c5470980530f0237a2066c011010e017c73580371c9e389c0018dfd0e5a1cac2458727091e14c40b388d3157e47cc2778e7d09e2142c71e8041102a)))) (q (q (ReplayFast.packedGroup 6 0xaa415886ff0df6200441d87f921a20ac499286e712be2b82373c4950dce53ac38fc3b909751bfe36c849505521d2c2db92950de64fec3bc954b14f62bbc46e829526ae4d7c04b938908ba09a41fc8adf0cc202ac37384af0916107c92d92b68de71b6415482b10cea18d437987f90df7552436d8a71014e4d5a379c6d90cea18d415486df0562125486886f314fe1b6c992880115ca20ec3738ac1076a1572379c2b121a2039c05590cd0db219d431a955d092a49e495085d70d221bcc1e7940308ca1b9c202843d225e0c2438d825f1156075a379c2b121a2433436c955d24764c9456f46f1895e45ac26b848a8dd312bc24587628dcf0f3ca0e464783d2191a36fc76926051b763b593a88db3126c24b8ad926be2abc54a82b10526137c9c480ab01662b8c55083cf0db22bd429c84af0f920b0c368826908821dec27a919504a11b6624d8aaf0562125c56c935f152a55243fc90d1219a48ec8c68af1039a2a321d5c2af08ee0eac7b2882904da219a36ad37f10b11ab6393948a806700cc8ce91a28d470b0c16085608d2f0ac497793428d2b181c93d468783b6528219dc0f901ea0cea342c2a7033d19b63a4874b0e021de2333c2a9095a240a332d2f90c623ee232ed51d0aa1191605989188a2f03dc07c8516867717240cf41bd84f603e407a819f038a073c27384e1037a0cec3224657893610e219dc595055609ec27384d9002e194449a892d11760ee44a28a43058624fc48c833b0ed244c413380b31ef91946040851c8c8b247c4d6862b934a02042f183b91e8918964ce95451365133e32e8651099d187e24d8a4e89e3095c27846098c1218ca307c6d10875180640085f790760b4a2f9c49b07ef0a5c1fb88048bd72114aa245db913a09c4a3e45d389364efa223c0b3088d16c622983568b5b463449f459b88ba161e24d84b68b07125cab1457f88a213b22b7ca3313d6496447c456388aa0d5a2b0c9c1018e247a2afc7f928250876256821c8aa3003c01089fe8a9f1d4c30784b88a870ae4a49918e8a8322e440195488a7312bca3b452f8e4e0aa487e45278ef2445a290c49b2a8914767db82d08a2f0b040e044838d761ad40ca954c84ff16cc241876508fe122488b827f0b25120e13d8285222e120c2c945138492458227ec6cd082d13de1d9919089eb17e43b344f38da212bc1e8828b22d513c6098915689df3df47ac80cb1d7113a61dc9124867752ac07084ad0b950cb619d950b0b5a0cb476244e580be0e04298835c888f111c9f044dfa5de039a26ec721093e1fc226bc17f241d107e64d841f0552329424d8c6309ae32249af8bfd0526129c06e9389258e324c3fd90d5100a4efca2f8ca2883f318c26b8c8926be2ff414984a7193625f407082b127124b1c64987f91002434441d918d01ce107c5cc80ab07620ed463e8c6f286e464c231812d091246da26bcc631936133622a951506ad131e2d4843889870ba424e83ee8963113425b448f8cb20fa220fc4bb0972115420f8c8889171b34363805e88730a5c9124433855212b4997441f89363294154845d089a328c6499303083e318a215d29107b64c9220fc44308563294252867519360aa43a58595083d10bea2b87f88857129c2178465079e10ac65384af0d7a10cc21d88ad01564344861443388ca0f3c4be8729095e1af4249843b086e326c02c849b277e192486c84050e360294096836f061510be23283cf0e0a1be486c842b194e12bc21d90b7086d10ae397874d0eed107e22a845b191231bc1e7840505ce0bec63e849907620dac25c841d8ac60e1220bc4af0ebd10062568fb9252a0e3ca6343fb84ea4c921fcc2b107e3504407343e1aa8e46321efc0b527a10f6e41b87b280a30d0c02843d98fb606ba1ccc3b310d50e5e0328797243108a626d825903c213742688228871f0a9ca4694b5222e16e402f438b8a72445c2c480628703162429d805e86f315c438a4363a606553413e827b22e61d842fa819486af125c25b433985fe0e42197c3c508410c967ea84b48643215c20f922680230044378431580224e8a189c01125c10bd600894ec83c700440f142f18022530a172c01126c50b8e008945285c3004432b42df802219b2145c011268d0a1e008945c85030044874427980224de2129c011273d0926008934484670044124423180224b4a117c011261d08a6008933a844b004499b4205802217ca0e8c0110bed069600892bc832b0044958416580224ae20afc011258104ce00892ae825b0044896412b8022105a084c0112385034600891ba819b00448c54063802245da02fc01109dd00960088024809f12bc35e875e806f00dc7a4839d20f500de1cd839f1e79001612c9156800300dc36e804f000a017c0318001006e1bdc248848b090a1c9c394848f0eee18bc11980cd08ca0a1c89a40cd899a151c00181690642087c984891a809f018c02740898936176a031c037000a017c393912f0e521ddc30586291c2e034470c40018002017c002800302ca37b2000c063225e0014066801100be13e40028063025a0224395872d01ee04ac084851509de146c2b08875109221c48d2887322861c9c001828b0502473c10a868d07ae123c2458541086e19240af87291c4a385c911841500022adc68a8d1308c22154099849b2a6e2edc10288ac8213004402f84f9000a) (ReplayFast.packedGroup 6 0x20ec754862903aa14848a382668a4300b40e6918d127624a4290892c89d700b431481cd123e26ec275918d018e1a8c86889c10ece216436889a509361892275c02d03a6073448f88ed12d605b404082bb27d24632273c02d039a16b2270c9bb0b52264a19dca4b11fe16a44f841bd805a06f443a8627114506f607a81bd06760e7c797433b81ee06f41cf8e8f029a3cca0dec0f701ea1e2c013402d805a06f44d6852f067624d40e282c50582241452e841f09b30a54a40433b805a19444d641bd805a295c51f849b037a2374303833b135a0a5c9c482b10baa28a426f8455015614e4508433b805a295c51f849b0eee26b452e82b3037a237414b84e109b229d445195192466113422a857d076219245148a11283e27da0dec02d039224d452b89ad02174e048a9402d837a00b439484e109b203dc07c80f5067607240e282c5119e23b40e085d709ce43f4148810b0af63aa413482a30ef5042e3b489bb02162692273c1bd06760724467802d058a138426c80f701ea228c454857b0e264504457888c8217167c085433b837a139c27086030c56247a0dec1bd005a0ac419d8a4b09d60a5c978892c86770ac41dc8a43067643443fc82cf217a0a44433898486770ac407b80fb231a463ca9780e7127e261451980ab058a4bf20dec02d09ce13840de8603058a14ba0dec02d067606f21d5c3b90bc602041d594de867703dc07c82c5038106f601681bd0552219c19d8645a31e434c85e433b91d61f1c48c41bd805a197419d852f058606f41dc86851232191449184990c251a162f187328cbb139c27080f901f613ac301892d041a178c3e38f510ee623fa275c2b109ce138426c80f709d603ec0e282c526d20a549c484df144602ac05992fd12ed181e27084d90af61dec451410b8772126c86b402d805a042c2e6c60728a1145e14a90c8805b042c01685df2476230c44389a5077218642ca885311da167c4dd82a9095a19743e1410b938251fc158810b128a46349f590d104da4372085c2b1038a243c14a84df0166145a016c5cd0d0a1de427084d9005a25140e4857b11462392016ca6528fe0abc2f18855039e243c0b6802d2162059c826402d839e243c14a814b01ea3fcc07b901d1cf213e429185531dea00b4024804105961e543c987f92286437c041810b03b648aa42aca6509c213642bd927f11c91a162ef86848ee706f43564685a8fe17341599451118e200c3428779282645e447f46858b9a5144a3f84e109b207140e7857b0ee60cec342833b039e03dc07a901d1fe642c40a788d7076642823b9c4e109b215ec463880301ee03d43b9901d1fe642c40a788e322a623322e6d47f09c213644e089b30bbe23243b985cd039e233c2bd927e8b9b26ec27384d911da173442a48c985521c9c87e89c10bbe26cca3f84e109b213ac06386a3123e1b5c4b581c90d3a233c2bd8d9e8d2f0a4c34b455183aa199c154821d041e154413448bd9e2240fc1be904a90c741a44c0909706923b8a429c0f901ea214a342c86301f203d4342486389ce13642e585cf0e4e06f443148afaa822692454d005195a3f32451c0f701ea21c244bd045200a053c7e64239847210ec44b95410adf242416887fb21aa4e242b74897934a288c4849388911b03dc07a888ba0263f940a68ee690ef128421c487581ee03d480e8ff3029a3bd2439c29d24b216a4855487193be3acc7de81511fd1145e28b898a90df167c86b486da17a02cc9c548678e520b0c87e4863854a43f2242c48521f9206686690d11032039a42bc29f1d5921562cf90b490a70a940cf4819a4524a8240bc2e3102520565558613152d204e253812d21b1202e254874a9013404439f9012848b0914120828e810b02140268006812b079c04a47e98cfa1c623e6c4a50cea1dbcaa685bb0b661d1c38a827d0aca0f4402f47cb89420dac23e47c58cea4ee23e1c2a92a251eee14e8797a9ca1cea3c0c2b1272e504a3bec7f92a911d6e15895488e9f12bc35e8769058a1d8a241c76909060d8e33a836280a3014424c95230e9e2b243ad87f921a246340e68a848eb70ac4aa4935f15211d3e02884990db2548c15482b126be2a44aa487f91002433441d83b924762b3caad86df1595014636c8497092a0ac402882a90e9e29dc3be874727f62b54a0987f91002433441d875a8efb0ac424b80510db21d3c53b877d0b2a16fc39f8ad528261fe4868918f264a2a6c56887c911762b6a3adc6d9092e51443ad477d8db2125c02882a9092a445c3a78a770562504c3fc880121a2433441d918d150e073456a923b0eb70ee456d955b0ed22b5a3a7c2a926ae172431a914b033e074c0e2816b15aa4fac54340518db20144a5586f38b9218d420183928dcf16fc1c940518db21b9c341843305521cac08d86f3056209a49ab809708060ff43a78a7114fa0a4caa4845d09be200478585ff1f8a408c058883b00a2556a3a7c2b1052a137c28e804d07261cfc7e68f111d8640a4028903e8e930b0ca1042df84b20b7a197c445065d0ce62558338888f0adc22341cb8762072a2f4c3410bd10cee153833a84ff1dac13f44f5858a13d2396c25912851cae254954a821b14140864279850a09e2327c0f70c9d1bfe14c948e84470ad411142df85820b7a37dc2b72929094e12c8252851b0adc9e04279851a09e2373c6f30db2)) (q (ReplayFast.packedGroup 6 0x8cc1b784128a330b6416d83a6871b52b492c43858c0e0bcc53588d714a10bce179838d0ed21dbc1c28a051476297c52882a90562146450f940312ce156e1dc94d32a91146652882d705ba125c1ab885b047e0f9c04b9356871b0bcc15484ad12ea4c0c1c68a51140a259c50f8497262a244414c89c30baa29421c6d2950c920aa498182f305ae0b7428c838d144a28244f6849707ca4c5441e873311f50e3694a8fb905524c0c25689750e4e23cc25788d3071a08741ea91548a330aa498189990a322334154930313324a5432482d705ba0f94419887d0ab6013c2eb88ed134d156e94a864905ba0b5c154930313320f9411f885b144a0ee425a451985e614645158a1913d914661549303252a3ee425688f311a61b744d743858ed2270a179c82105520b5c16d82f30ed2294452f8499077a156c50f91810b2a14641c2455b89320b5c16e82db0a320e142ca87c30c920f9417b84ba8a33207c2ad42f390420dd415484ad1f724a5498185950c920bcc471851911e6211c512451986ea238c16b82dd05b6294450f8a5f07ca0ef428c883891e719a428782d705b2013c17a9053119e407a410c37505ae0b7416d925d0f8a4ee4099876f0b2a238c32488f307ca20e44108385076228944778a5091e7282450f88ef8bea013a476c2d905b60ee41d34823904612ea475c85d097523a61f38a0c90c321844ad48e5893612844f948e391ba283424e89f291bb125c24c89e691af0b6c16e872109361fc442d858690c3127c430468585ba0b6c25b868510b22016137880e8de30ee437845eb893617ac402484785ae0b7416d8e3b21fd181e05a860690830ff420183930e7e419a3f9c3b90add1a1616e82db230a09d487f460791ae181c16c82dd0842210c42e88470f72210407382750fe6126424d89990d0a26f44ca82a90dbe1b744da895f135d235e42089a691ab514452048d3843a00fc870830f0a221f0a467c70b0e221d1a2b0c2590ac1223616e82db21fd18ae4d3862b148920be04e888c8c0f0b7416d8841016a181c42388430f72039c13a882f119b125c4d348cb847e0faa40dc2d905b60d4c40d90d110fa463c1d3896d0bae177c8a389c2919349e445bc39f288922be1b6802c8fe70b7416c87f291471fdc1f5488d8cb20faa1a9c2d705b2154c1db835290eb1a0c31a486793ae43244f0447d88fa106495046f185b20b6c378486185ae0b74922865f235d215616e82db09424a1431248538b2a19243e148418c0e45eca9746a385b20b6c1d986a323e90ea604083a8904f0a5c1d985e310d5205e0b3836690270b5c16c82fb283e0db4829831700c51fce2a7884108411f36324873b0b2a4d6a1d4c2d905b60ea407447738b2a1f0a399c8030db51ba616c82db0dd11bc635194508dd30ecc91d86a38bbe209a23ec2dd05b611f43dc80e68c1f4b1c3fc90d10562137c8c780ab0c1e261a342d44901ce0ac44e1465d8e420b7416d880f0fe222b445f93bf0dca4a82315c2d705ba194c24f91af2631189614b92c68c0f0b7416c80b508410fae1f5847507dd16b61518677276115be22e951683870acc391816d052a070a2b0c1e1138d15462e0876b1f71153e16d82dd0fe114be2b883668a43491445b883b0ac5144ea428c491aba197c6c344f3855212b42df93fb0dce48dc1ca92a7091a4a7c1aa844084470a5c39082b104464372275c2c328520032241d1610905139e75d814d1f891396400883b0ff24334159849b0a9e195a270c25f1f99122e8669450890b442c3e144159ef63e2420a8f7e8907105c06240018002205a209c0011025100600087cc871f0004241438b80021ba21c0c0010de10d8e00084f286770004289431580020d8a17ac00107010bc6000848a85cb000427242e380020e2a170c001071d0b7e000840084530004114401180020042145c00106290a1e00082f484a70004a87424980020bc211cc00105c908ce00082e2844b0004170420d80020b7a102c0010515078e000828683a3000412941bd800209220d2c00104650656000822482cb0004102415f80020742099c001034904b60008194825700040b240fb8002057a07cc001026503de000812c81eb000409540cd80022182031c0010199017e0008062805b000402f402580020092010c2c50586050a00ec5ef084d005e22e9184800300b40ea8001119e073446682af03a6232c007c29525e1000601680010c5e18b44514001800200b407b800f002e18c480d400f800200b40078627003a00840a68e8d073e3bba010c0f51e5a0e7c7f5401d81ee03d48048027029a3b7a00bc001001f03dc07a8ea3001e40540a68ee8801f054c0a78eae800306f4000802d01ee03d431885511d510006016859503a6000491b833b001e0b443fc90d109ce290c1d8802d039a042c491400f805a074c27088ec800306f42ca802d039a13ac3b68561005a18c407b80f51d521c4474f876d0df2074c0e6800f004203ec48482d10562147426f87f91002083405590d109ce1c8424d800104b2095400b80df0152480400e839506d21fcc2098a39125217bca16401d805a074c2b7401784f600b40e9935701c2120411c4001805a18c40ea81cd001e03e400b8021003a0b1c12f82a103c64d7c242849100020e547ff44eb837a1dd401681bd0c6203d407b84eb05a21fe486884e71002) (q (ReplayFast.packedGroup 6 0x153e16283ad8a76180a183cfb90ed211f2172c2a908860b941d68769252a183c469854f060d183e16b82d920b10b96172860f0d431a8410e460f85ae0b6423e876920b10b9625784430c1e234c23e876929324a547dc804f0ce61624172460f8552110c23e87690a9f08942b4836485c71d5417144898a12141c3e1441d88aa286a1f2c2ad0032153c1f2841d14d6110c2268a35137a0f3ca0184af12c60a4c307441d85521b7c3e286752302297c2ca845b089a278451d941f083a28121f2c54f055a00641f28488883b0b5c16d8499077a107499843e588b6110c33a87c5094e4d7c3a683e50c6a181c478898f12960a64433460785f655ac1c843e58e460f9437486f113290f964fc849907c91226244844d14691226221940312c6116c4ee83cf057e1c8c16e82db137a55243fc880f2666126424491931401153e15680190a9e1174531454f8032181c2a787bb08b6276440289fd09321c8c1f2c3e511a120160958a550de226d23ddc45d0031181e22e844d145d153e221845d089a299c517935f12c226d414984af0562137c05580b324021b444c1447d88aa117450b444b8b3e1eea1f2c2dd05b643e2156c2ad0032126c39082dd05b6203c3fc86250e42126c2a788250f62270c22e844d231e26d44cf896d095e1f248a3876d0bae23b44d743ad875a28bc2298a08875b112c2228a1686a70b7416d8fef057e11f2156c49b0e420b7416d82ad21f212e2156c49b0e420b7416d82bf0fe222fc3d888b70ea50066156835300321c8c24d888c80330ab41a987230c0e006451a82a9057e0eb44f6888d092e4d5c504899f014e0f9c4ab43d1aa9e48ea1d6c72307a1006615683530e460eb44de801907a2280200cc2b30e460f9450d8019014e258c1f3c2932a921fe4400942d21a220ec45b84ba803312aca5592b5121600644ee43e5892e22321d6c2ad06a6087404b83e507ce545c1d688050de2031c5098925038e23dc14a942d0a324b1a402c2a905ae21049fd941f0de20ed44eb46a1807e473c91a87c287cf0acc04b872305ba0b6c1f386a1093243e425946a1875a12ec4f3886526be200caa4894e87cf0acc04b83e7075a279c9af894f05261a16aa4942d0a331fe486888b687cf126434243e5855a0d4c39183e507a226521f2c21d055a0d4c1f289af0bbe0ee440d43e5812e0aa49fd83ad1332100c37343d1893222321d6c2d705ba125c350835686a70d4c1564383a1a20eb21a9c9a706a6293431287f921a243341c183ada31a0e160e6892e870748ec520435386a6269c9af895b05260e0ca1685df14810e0e4d383530e460b5c16e82db070a1fe44078667043a0e0c20186e713e50e0e10e83fd0806419c789873f070641921c2d2c728f60a544ad950912010d4e4d382d1134e28341a98a4d05521c8c16b82dd05b61fe43fd90cd101e08fc471821d012e0fac32493fb11a90d4e16e82db05e7189426e87fa855b181c1798385055a29345128a51134e0ac452282d7075a29041e8821d012e0d4c50688e307ca256c1fc80b3015606544bc43e58526196445182cc86a7025c15884af014e256caa4866107f21ffc4bc80ab103a0d4a1e8c9a7075a290415883d107ca256c14982cd0ffe1ff440e87ab043a12bc16b82dd012e0f9c50680d7015602cc4bc83538da24804231835313a10f9616b82dd043a025c05388e887a30b7416d8833107a200c40292c6875b269c15482d705ba1b743b5881311c64a54506864907ca4d0441e42ad8c0e0bcc1c283ad055a298c53389b507a2285c24b868487a3204c52a84af136a0aa41e889830da2451c2eb85190156480423189d9077e206e41188ec8a33430c3da878f11d90f46059956307f2126404b935713f90ab61d6860705e60e1428c8497055a0aa41e88a1f1332237425786dd14264d5c04b82b107f202ac0598973228e175c0ca89532a921fe443e88ec832b12bc8a382c30da20aa475681e124160954107853d037e18d49a9819487a30eb428c849905e6181c1c282ad07a2265450288130fe627e2409c76b1f724a542d9806309fb17d427e43d1875a0f3c28c849505e6181c1c282ad05521c9c3958839095e1b74249836d05e20f444d783b91036263c231881287a30dbc154935701ee025c1b6872b079e0fe405580b3087611041fe831d005a0f440f487f312fd20e61798607070a0eb428c82ad13860aa416b82b126ae4d7c4b39549100220ec25d83b91082199c52f42ad892e29ac50d89bd095e0ab44c387c90da21dec27a8941055e4d7c4b1862ba7025522156c2ad288255241668963052a4d84485455ba1a2463a28cc60705e60e1428c8685137914661d68685138612dc42c887d2ac614644b689af0ed61f2228cc4af2ac625b48a385d711d90eb630382f3070a28ec51a899f05520ac43428499092e27b450486dd14564d7c2ad89568753200441d871e870b0e1446b8a24870b235c528862b141a269c14b84af0e5e0ac49af895b2a92137c3fc80b321a225e48c687c90da224bc27a877a85e7181c1798385075226f446b89a6875320e451a83ad075229621d6c4af05b20b6c3b69265009e250415885d701020eb486d80e887530ac452683b909760ea442c894110fa07fc2eb8518907320e45128847015602cc29c8979141a1cb443048478f02240408581c5125d20e624d86849043) (ReplayFast.packedGroup 6 0x4802494c45d1a99249e23286bd0eda1c542b8891e924b2f343398bc68a5712a414343218a560c82491c20507010bf617e802c924312bc3b49268834f12bc0d3491f88ca0f3c25786bd0a721db420b90ed086d246e04094d482ef1d9c356853d02ee180a48cc5b910fe1f0a48bc0b307f1244e05f80bd0049244614990c8890312048ba490f85124ce2486c1e104a9240e48180249217172431a913b033d242633b8634920f0e4498b83948403000c100490580d24a7c1b88352886b4a6c2f48a5320a10f5624083d5086915b62b4856d0059240e08488b0920319cc628401b80360f546f848ff88ba11546b448f9892e23e247ec311088123ee188843c8b834a543e185c10ef123e624c8d3091ef17e40ff48f586320d7a479c1bd2625005600a8009015123c60658f5e91db11545ab48e988aa3562472c4551aa5066600d808f0331238ea6894191add2376134878291af196437748d58bae4fe235ac139115509fe2fc827f24ca11fc98986bb0d6a235409693bc91ab0694aab48cd892e126469344858a8e1c0424248b785521da494a946b044a19a410286bb2aad0b863b482e08d67444c359448f88b2123a451c09d01ad223632c809d24c121b62f191da90cf196404e94a090370acc40d46a98c6e1aa241ac7851069218624d84b9108a496242acb670d3a2c92426c5550ddd211e158886c9083127ca4e483d81661e0241cc637010b1abc42688308033006404244cf8032133a2d5c0190b55193600c864c8f1300643c440078032001a41ac019106920ce00c925e90630064418478580321e12354c0190d51208e862909c8e7b127c32f873c87d70b9c1f548218ace04fc2a2452f85f611a429746ffa1aa1c8437f91aa903b0a5c15782c90ff61c842cf816d0dfe468240dc2af17c5201614d8fb28f9b1f3439c47cb8936289c2cd47bb8aaa18723c8c5550f2249da3bed43700491d4e2f18081231a436c27b45ef87620dac8c680810bde42ca398d4bb231d123e04e848e8de30acc863927a8dd309a412846b785660a54863909c8c1f126c30746a3a03221142d846738772177ca86465d87721e6a089c113042d190615d83b901021cc2307d259108a23422a7c2b1001d089e15f872321a2433411380828a83078412b91d289cb0afc14982cf0ff243343a990d1288a0e7c52144a589ca540223ec2850f05113e16b802c883b19f4a0f4401894a018c3a1427384661c5c2b5827300590fb635f9269090e0e14064868f0bea17c409693bd00590e160f492d886bb10042dd85b306a71b0435b802c85e707a410241578aaa03fc0ab42dd85861b243b342dba702228216bc3d326e107462f8827e8363018ca0f41a78da213d2053c5e3057606c2046c6e50e71006600c81a7011a291405381a7011a291400c81d105ad0b663bd876283a3069c0e88a51095e129c39483cf0926006422182d90da24a7c05589a70562137c149935f12b50b669af81a7134e25e405982b712b60a4c26f42d788a228920e8c2bf03a2069c0468a450032110c22c845108be283451289d1134e0b5c52692951f722144337895b052651eca1684df0ff202ac86692a10d2210f42ef8317025a290216bc1a7011a29144d3801908b2283422f89d1057e074416b865d052e239426f82fb019e3b3a0e8c1a703a24d7c4ad874d011a269c3bc947b0ff2433484e838483a3069c00c808d148a029e22c8a0c811b069c0538a0d011a293416e82db05e6269a046c1a7014e283400c8443095a0aa416c845708922744512935703a225d411285690d820c5c1ae808d087907460d382d9134e236c520876914a2031c2ef892f285a479414982950166256c48081d112f10b660d380a7141a0b5c16e82d905b6238c469841d144a0d4c5288769252a3ee41f686690ce643444078e2905ea1a3c9a1897886a7069c0538019083a2894471872306a510760d389f3083a1dbc3b48a410dd2294220ec0a711c6069c4f98a0d1f720fb443e841d14a2450416f804f058a23bc2eb892f1482020427b441d85ba0b6c391880e87db4a5432482d705ba20cc1f68383812e0872156c2a501c1029e0d382ad149a0b7439080a713e61f2c40187b9231e25e496b89a70eb6256a053c0a7034e0ab45268019088652ac48089a707060204497841d14a211f4512844f2252274220ec29d219207345204383834e029c9ab82a112b6269c15880e921a21df2053c1a7134e0ac40d3841d13e6029c4ad801908860e0c520954907c61fe451290d1219a4634497847d2476294223ec3cf094e1ca435e8539095e07fc21b8059092617ec2fe88208707069c053895b2a920e0c3fc441d834e0ab4526872110a90f962a0949c855b069c15487c50dbe29044d38a5105660ab435189f2855b069c4d382a90dbe294415987c5148219d431a89012826122c3fc41a787ca0ab400c841d07ca00640d3847c85cb14cc244857a834f069c1f2801905ca116c22a844d139628242a786f11425153e16b82d911b61dbc09988d3062e4162172c4551331069e1f28019034e115450f41a780320ab41f2841d034e0b92183c769009e3ee429d82de834f069c22a844d1411069e18381a7062e11f416fc2a90ed2013c11281330b120b7a0d3c3070886069c23e8769009e45042c4854e834f12bc3b585b30b764a5417884170a760bd48998641034d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225490d85a7106520c615891f503a62fba28fc29105da0bbc1f4893f07de12e443288030562147ca808bf1131e2c1228fc4b910ca200c0e986730a3d1f7e2ce949c8a3f54045f743ef927e12e443288030c4a2fd21f4c2ef05da0a441f489a9093254145e6835d26be2f1c4888b7e87d30bbc17683e907de1264a828bc926be117401c8b7e87df0bbc15882ed09722194401954907de15bc5c443ef85de0ac4176851f03a60fbc5e4898f15f90fbe28f81d326be0bbc1f482ed056212e442c90d101ce02b4a6f804d10b608fc40f94e72a1a1494391836b0fe218ec3ef893917aa11541f747dfa9ce12e442d872306d61fc431d82b110b2434407380ad29be013411f881f2a1a149422e898b052a2bfc47383ee8a3f4d7c17782b10972216486880e7015a537c026885b103e43341f494e72a1a0bb414887791f721654492852523ea01e42f2921b17da2f4c499869305d50fa617782ed052215bc5f942ef85da0a445d882ef175e2e8c4308afb130a0f3624c933485df0bb41488bb1057e2e8c24c84b910b2434407380ad0162216c11f881f263e45c429294dd123a147c177835d174a11549dd93b916f6192404e83e9078e0fba177c2ed05222ec415f8ba3093212e442c90d101ce02b4058885d0f56216c98f91710a4a537448e8411175a1174349889316f608fc40f84990e460dac03c85e507de1fc41e687df0f1220c404d82ef01b600a4427489385da0a445d18bb1057e126498f8bad0d26117425c885b103e08fc42c90d101ce02b405891710a4a537448e935f174a0fbe24c80790bca0bac90d85950f860874324809707dd147e5d88499266a2eaa176c29111260bb428f849b093224c40638d4e9263031c24c88f906ba0eac6a4489385220bb4157851f018e126447c8d4d13164d7c1498c2e8a3f267c176c291132212640638cc685d70bb4175883480770a6432c809d105e1bb437781fb01b649dc01d82eb05d2147c449429192620ac41488977127e12e442c886521a2200c07380ab265255244c08a4313432e743968b8a930318942578b9d0f92451c314877a92ef0a4449884af134a25dc35e898108ee535c1e7853908ca02ac21b831101024c324c0c2b10972216443290d11006039c99495490156290c640872d185925de498829112ee2682148c9a713020a445e489210ed245045c8827b01661b7ca8286128523269c4c08931056211744c584bb05220a54149885915fa2dfc8688551265208742648b909303269c49889810ed615443e486450a9e2c824c0c9a7126226044908769228209ec36f83ab18fa34ac05984970c25260649889a7075626024d3c9310562126425c885910ca434440193292a9226944d38921282e2de24d3c9a51262126425c885921a24ca425789a7228e1b442eb82b1093212e442c90d101ce02ac43e836b074e0c4421e844108860f0c407826f0ba9269e2b78b9a934b12644d0c931133f0204a6f49978ade2ca232bc2af0cad24c649894e9132e2e8c5d784b910c2216457d90d1231e2e3c3e481d3175e2eac3bd8fb3100a09ac5bd80e701561cb24ced4e909722164868899910b643548c7899b98ce496458f4999a31e316a4cbc93129d22642498c9311746126425c885921a2463c5c787c90ed62eac4908bad08ba12bc8a385d7132e2bec2d089ee932f126425c885910fa12bc868918f171e451c2eb836b074e0c444908bad08ba1f243b586d110ba1eac42d823f054e087404b84c916f6035c05592b7087a110423183c3111a2e924c9c769009d24c64988993132b07443b58fb90b760bc431184169327264c59887c7198124c62a889951242264c66189312319132616186d1095e451c39481e11d5a028c04f84c9021214f405f890c932b264c62d8cc10166463404085e30c261ed423b9238932712644c8c6d50971263e14a898a931b075412f48eb8f5623aa32bc5a90cad262e22e95589313220420f49878bc6260a4c2c1d317551d1615186810e89260e2d0861886bb11941ae954c92fb0a54450438d852e0e324b9c98112fa12944b949818ade35124bfc979175d25f62b78d4c92f32bec4308ba292ef126c24c89738ade352a4b8c67b2a350dc62538405080e08cc1b880f68cf74f4c33d802c86e30dc4a90411f8472087201ec11f007a0872244ceed091125be37c8711087925b68f0918492d71be4388843a92d3118c9004569a32a0c7c11d843c8a8b0c5c2b48544928b1eac42e84b48d834e840f389448a8b1b042a24489891215e2478c8f11f15259e0918f3092cb117422a8d2c92b310f421b91ed079e0f523aac4af0eaa11023a0c13b12b116e63a085b91be1192e394864a92c7126424b8d2c92c3117422a8ad692bb12bc8a3495b86ca0d7c28591ac92b31b4c12849578632017204ac0bd0129254e11987148f0f009c75c814d1ff5139e2738ffc87bb1e1c1ee84e7029a55ba1eed0031ffa0f747fc4951a08a3b0c0a89004929f40e40a78ffa929b44e421b43d982460f624a5c4d11fc1251e22a8d04928b05ec01283711281250e09c80bf248525060348024927f126c24c8bca927746543868537271a49020a4c7990e1a1bd429b814908790d161a883451d8d249e1198926857b0ef415e49378daa0b4a49ac4af24c913f60e884fd01f1240e05f80bd120524be29f853306c924b61e7843700b2) (ReplayFast.packedGroup 6 0x2434325c0bf023d18ee16091bc818314e4496801b018112161f4944a884b520c10e43119f721f0c3bc866f0cfe08144ae403b872e00ec49f849901e2216442d886521a24354401918f083e0c4421287df0db60714595874f12611096188893f00762164868918f083e0ef486680f101aa26743a7923b18d10c4649f803b10b243448c7841f077a219440183110db603544cb431181e200ec42c90d1231e035458f8c65127e107c42f8887077a16843dd82e983922a5a06ac1c501e100ee1cb9515072e217c443885b103e03c43a481c5127e00ec49086c5055212b424c841105de03541888ceb167e334c2d0921b05d2087465c84670392109433b897504b2121438d4425982a2cfc55887ed2aa50c4642d8859219a4344370822109325124a229279254202c405693351356333431d8b3881ab216c40f83cf08ca19d48c084050b2a0b9c90d403b872e03c442c82a9095a1c9c160849905de071401d81e10d620a3c0be837300ce1de425786d112ba175c0df8895084a2432033c4ad1f720dfc27e403b81e2216c11f885f110e21640348067038a0daca6d82ef10ba1e343d5887d0442126443084af0da225742eb8895074e11cc194803b13062cec5998b0b013a196444680d70dda0f1c434403b90ba1e343d5885b047e1f846738ccd167200ec607406785de03c442c806910ba1eac42f888710b6207c43e82a9095a1c9c1608499079e4d7c0e2836b10c212bc368895d0c96175c2fd85fd06e622541d38063043a002c033844308c60c443e1809729720a3c24492b70b2a009c0558245046a486c4a780d503920cc4552486199d633bc59f85a10f76051e0e48ab080d3433486882a90e4e0b043a681c5289249e49508779039202ac2eb86911f724a54455837f0a1e04e40a381b50b9e45fc2c5835900d203dc46e4749927e03c44a38941072e2164468885b103e1b1424c82ef0e9233a46788cd1095e07fc2eb889508ce32dc174921b0b42071459e474990c207144bb8b3f05420964756928d0e9207fa468c6c509321194a0182ef038a25dc67884af11a207fa4a0c93f128125de4308b39100a2c2a4a3c93f01e21dec3e4894119d633c41de879b038a2cfa4a0c0f1038a1264177933519d2218459c48dd894e03849af827d11b924fe0e680f08d971b2c0968286927b1c9c15482c103c20a3c0be8139023d00ee04e803b0162035a49dc3110886490249cc25922fd24d614b909492671dac49a4931a66a2cb2494c45508ba30da493c2b524f924960b682bb06d6178c938491f88b631d248ac45513f5243e897842d2485101e8a887ed080d160e22a858291df117422a8b5c91cf115422e8bd491a3175c44ac87d21a20dac1d38311086e10f41e180ab101e09d40734893898210da41cc53d271920c622d8455176920be22d894690430a5414b8b528d730ecc4c3414992760522306c1091281181e18d88208ad3128c303439789322342108c029072d05062b481408403084410045ab853e243a27dc44506ad13c622c882e8893112430642418482529a13fc76904fd137e3b688ee870b1ae41c243ed8ed60fb21f4c2c109e108a6160822886bb13ec2d543158562137a078c3e901e20d740e583b517660c548c680c721a233fc42c891f0ac633ca18ac31507d20d7407883b517660abc0e58cfb0ebe33f44ca80c719fd1d7e24d883086bb0d741f4831501e20ee441c8467112615c444a8bcb0ebe0a5c5e6948114ea2e4422a86c5178204a42728b7e912b0c5407883b91126463406390d10ff225f43af81d316a9224e5e3810b1a8d20e61588839179224fc4188bca90730ac48c690d10ff22164aa4856310724b1c14b935f185920e6a6b8d2f106234b2342c3b9217e351c28fc45d173d0d761f480f10d0a119c41c857106ba147a41cc3b9178e463406390d11a9221643b491410ac609ec36f8d2a8d0b03c41f48315056220e44ca81d3112622549af88e7018e2bf45bf82950d09239e3288bcc912b541406388f891270ac444980c7179220cc57e4893979a24a4427c081253920e615883b9217e2f1c22e918d01024a7486882ed0ff24d7caa48c288ebf15c423384af0d7a1db43af87150e3a1f2447785f10cf62632419c295002d20c614b80168d5f0abc1598bcc8b47115414991848b33339c4bd841e862b0c5407882ef0b320ec45d1918d21a221640638563198e32ec148c76d0522013a2ccd4e907622e8c66182bb0102117494e4315862a0fa466380c71745147e09988d3254513f615180f90e8d0fa61d880f0862b03c41f4876b0f92147c35e83150762316c65d845509fa198228fc76b0f920ec46618c5b1332117405987b30f56035c27e8813197513f63b5809d180e0fbe27e929487d303c4177c3b907623302176c499092e34aa148c8ef0be2249a078c41105220bb417783e9127e0ac425c885910b6219486890d51006463caa483ef2a1a539c292851f0dc203c45c5891516fe52749df81df8b32168c41c40f181e2290c5e540f18dc224fca73950d0a4a1c8c15884b910b2434407380ad10ca200caa4918f10b643542088831052e52749df85990b4618dc357889503be20cc07880829063500c370893f29ce543415884b910b2434407380ad29be01348c790cd10b6104449e8bd710622c1431dc5250e46207c1b580790bca1fc431d86af05d6)) (q (ReplayFast.packedGroup 6 0x35624c84c10562293c9af80d4857b077c122849900720af4266857309322dac14a82b10db6005c4008d7d10764b5c2b18d58899b00e412281df098312642b982bd16d6311415884c12a92200441d93310a99130614a849917c6206c32b9185002e35fc8c384551afa0ef46ac87c51af10af624c857309820af4622935f099a35622a6c1cd1af113060e2881a857b12ccaa441df8ac217bc0ef824500720af426084b30566504c5b28b252662156c42c44c189661264260829527e91306592888116d24eec42a953b10f10af60ef82450072153415e8801098220ec3bc92d70b250af60ef8245056600e447481e105420acc15e878f05821ac424c887911861a44256806707d21de433b82592895153624c854d0ff6200486a883b096e158c22e87e924b223749dd935f11c52376a7892d71af51536159854d11ba23a622a845d28261fa63f48b6691bb126446193bb039a2c045ef82950fbd230e24c82b328260accab08b688a9b12644be854d08aa54ec3f4d2d716ad1e3ea098b00857b12644be82bd16c917be0ef8245093200e42b981d326be54542c9c499096e4cc44724573889a1532260c4990ff22004866883b249a12dc998869108863f7c47282590fd1077e122803903be13042b0c49904f1130626084990ac219cc61f4561893215842b984550f8a30c22b9c499096e219440188df162625f40e68b828ac3226462044c1a8f612ce400883b072d077e12284990072077c22684b710ca200ca3d84b31202126415995608967091424c803903be113415981d312d9077e1d881de88f70a4c07f944f04ee07d20efc2b30932539c25c950d0a4a216c43290d5100651ec4aa8c43052e1d7c440873b03be1ce2212cce7182251e467643cd8bd62eba1c2c6770ac10bb605a80d8848b00e412282ed19ba113424c8ceb077a12cc42e87ab149e09ac7d98cf106e312b41548363a8660d762269470862328f462f42ed848a00e424c83cd05d90c2e14c80ff031a09dc21242ed84f2335a122c1cd00721264122827905d90c0e1c180d685db17bc5d34279857e293a06ac8e901a909165d880c119b9078e38e824f049a15cc2b2938c81e303045d840d5aac63262060c2bb149d0236499874f12ba4474188403b852e0acc53a950121ba1fec86690d5011a493201cc03908f600ec07880d5048a1d3c47b81ff104217ec0f182b10182535c13c40c18d7a12bc39484a708ca03020f1c8f70e9e029415894d7104209e2052c6bd03fe12bc1e784a708ca14e40f18409086e24b420280a509820c2c180871b046a0d8a122c0d501e200e423d803b127e09141768b55052a0d72176c0f1007611ec01c80d5127e0914176829502fe500c46e856316910bb601d847b01e2035449f8039048a0ac416687f9219a52043c74245856204540bf8303048a0bb447c89e91a610bb60bf8279092e0bb428b8b4884f30b348c2880108aa20ec4614245855212b439382c1079e119433a9181070a0dfc95f85cf04f216240e08139048a2414209430385620c0c6a78b551a92126c91043038eee174408a817f0d8a0ac416787f910024344866883b218649e42b180ab0bae22ac09c813b036a23ec86890c301560f3c2328209253e0dc4897859306060c2c4a948fba9ae230e1698d2a86bb0ac484a8c8284530d74aa141158d8a0b041508259045207849e9893912861ac401680bd041a502c08a8025042e05f410047eb8bbe47923c7d23b083d072e3e481a70ef505fe14a8293161d00e623d803b01e200e40e5817f08ba07143c7829505262c84587956326be125c5a4478f85620b344c587f921a2463c28cc3b9083d05fe0e2817e8397072c01d847b00720ac407881c702fe14644998b55052a005c84a84971906204c63b4519807611ec0bf82b1007611ec9748b21052a50b49fa8519131505fe5a8829502fd072e01d847b007203c40e681c5104205fc342856e82ff31fc034c2b1212900e623d803b01e21e3c0e2893f007201a414a817f095e257436885d70fd615bc0e582b1062a005c055849712d20ee469547eb852a42fc15886db230e1fe418a847712c621f405583a7079e23f20bfcd4d1a920ac44a3406996a22d3c5aa82b10cfe0ee45878293131500e6078878f127e0714154872708f600ec3a68779252a3ee428785cf02fe18ec01c829527ea01a43fc403996a22d3c587845d077200e23c7c47b007624fc342803b08f61dec3e4897288f703c401d847b1186316c4cc87b321a21fac42c85631976500c603828d0d220734660878f05a6331c3a794e891871b140e689810e9e331c3c7ccc105de48ec2ef93351186479423b95070f1e02ac1d3846511f526060e6898090d3154c81c447b80760354661893f08f62374177955a88f700ec66180d5166224fc6608845198a1174078822105de12ec42c885b10be217443e8069047e221c3d5878d198e257433f85d7180e261465d809d111a196427880d701b611ec1e386ef0dda0d2443483a6930b25742eb8cc122360c424c1d4e92ac6316a4c0c1c512f73314598865d1981253e14a909491bb216443290d11006266436d88dc928f0ee44c548458b3621141324941a2de48ea3b8c2bf0ee24a7246ed18f164123460e28b3a912b0f0c4074861a8b22c7a3efc2b3002d1d2630c85d712b919fe15482c50da22574756817d037e) (q (ReplayFast.packedGroup 6 0xde435f876d26260e121bcc3b106f217aca978c06857b34e465e8c2509360a5c15885f30bb6461469b8d2708b61afc3b6939919ea17c42fa82bc825b1b240de812d0e890f262fa833a877b33041328b3083c71db40f143b1aa5e33121c2d52f01822e8a1bcd52f19850d8e1b180b7007234ec66382b107c6293c617935f11f10d8e1b18379016e00e41c280b704f20ef424b83e307624f1c9af8c7687634f1c5fc4385997a191463c437986c60de41e683b1016e0ef41e48385012e113427643c9816e0dcc1f18c28877b0dcc66043b1879a02dc1d883c926be0ef413c43cd816e0d8c1bc80391a6a32f41e682b3016e00e41f38c2526be2334693845513a63f1c43c85e101561a4449c8bc287cf0aa405b803928f60a4c3fd88010de21f4c3f0883b1786158c0e28d27169607248c08ac50b2a0c2a1e6c039016e32f415983631a6a0de469b877908ba4a543248695178607145a5856f052a504ca1687fd0c223bc21c7c3b922c90de605b836300720e3c24d8d471a720dce05a87ea86c702dc1b9836311f200e41bc43cb856e1a7c8be43799a764d7c61783e3198d0dce1b98363092e125405b803906f21dbc4ba87c51846233451890d10ff251eca83437986c600e405b8379077a0ec49af83c9a74a0f8c61543bda74a258a1d8d3a519850de64668d3708ba0afc9af8c2507ce32f21b9c3630936535c23a8039016e34e422680b514620afc868917d0ff21a6c3538d4b19024b5c616947b19890d8e01c80b706c634ec258885921a254bc663436384f20de41b193bb06e602dc01c8d370fbe0a540e98b4a86c70dcc05b803907621f1446f817f06c60ef21d8c3b1089a12c443c88650d36200ca3d8c2a877b02dc01c8d2708aa53d21d8cc251a6e0a4c3ef4379816e00e41bc838f0ae634ea1cbc85921a254ba1c7c379016e00e41c78397016e00e413c82b31a720a5c84a8c7925ae36e46934397807202dc13c82b31a72309414b947b285a1fe440090d1107603a41cf84b8871f0e3c22688790d3629d46a5438f9a7200ec69b4379816e331c1b9c0b7007209e465e4363889a53d2188c68f0fca20e439642bd846611a41bc4273846611a438a41e383c20b0c35f939926ba096498985f10bea09cc23581e284ff03fc9cd424596d225f45f040b7816e12cc168421984ae4f3206ac00b0012047a05bc4990072035410c80b7282e091425682bd04fe0c4406a94170932166401c94cf096e216486883630b420ef442f8887016a4d0c2a88c650f76072440a4363a6862c7a188c0390932035405b8219282e12b4122827f299e0af424c84b710b24d7c1b182a31d5a078416184ad282e293c13a838f0d6205f403383110b420ef424c84b710be221c394837306d643fc1e183c50926333c3ab87bb07d22a9a188c499062233321c7c499149e09d425b8859062215321b1c499149e09d45998311878a0dac407427fa99e07443b584fd09a217d419d81cd0f1d091601c80d5043202dca0b94cf057a126459a831119b2335c25b83bd0b42217c44387bb155209141cb4219816e0af406a8729093200e4150838f089a12dc42d90d504fe0b0c0f083b104b21cb435f87e5001a015c8e880c3284e08641f4864906c652dc39a92592732167459c43b180720e3c2268499096e216c86a83b10ba20f2c1e4826b149d0f2e3bd844d24b233a42d090a726be11b21e4cb3d1f662ce213fc49904fd0ec624c83b1018207344bf438f966a183c66d40b789ba02dc24c844d096e0dc642e80d98f560dc205bc0b709ba0af406c427faac6266a06cc5d10932113425b885d0f56217c443885b21aa207c42c887d21a203543a6803905de0dac4bb8a4f016a4b14ab1899d167a26e4674827500fe01e42d090ff24364acc1e483cb006a1e14003889b0f26036437086bf00561aac20d85dd074d03662d0877b084a429c3dd847101b20ca48fe40b789ba035424c8039079a113425b885d0f56216486885bb07da09fc1c786570b2602dc2a645bb8ed60aa42568747222e16ec0e6864903a21dac22684b710b608fc42c90d10b26525c2a680630bea0cec062826326f6195a1e6c4dd057a126406a83b1133a03041e693990bf225e41b143cd893207341e644dd857a035401c8b350c1e336c1888039057a2cd466b85a11816183c66d933110b61f843e9830b1552217c44386b9072f07245d34311895a0aa43b581d1252a445c287849907620e5c188885911e64344224d18d174d02de05b88a2857b0af4224803926be53cc24c84dd038a1e3eab185508ac31c443878e9e88930af406a803909ba071424c844d096e21743d585930892158410e809726fa15460608b8e8893164c22684b710ba1eac42c90d1054a15441b184490a9a129c070809726fa195e8c68b8e89bb12641d88310857b035439482bd08de0af424c80390cae113425b885b10ba1eac1b8849926be15341b183c506d6137232bc499174e17be9af94f303bd15360608ba486c703045d742bd838a035401c82bd054a153424c844d096e21743d5859306e20d8c2b0459381822dea2b0c49901822ebc4028baa86c71afc24c844d096e21743d5876d01920d8a2a6c499089a12dc42e87ab06e20f32266c09706b90f360608b7b079a2eb215ecba70daa0e5a122c49903bf0204a6c40d583be091401c82bd01a9130614a82931639) (ReplayFast.packedGroup 6 0x425465045e1a1ea55222bdc57b0b1a0ac415485a10126504c3fd87d30be6078433b8259022a085c07e944f02da17822f9c58d0562504c3fd87e10fa61fe486880930af61b142d0829501ce02ac2f988910bf20c2c4538c4c8bf3229c57645f385b617864538bea8af7163415882a90b420a54049872728261fe43fd90d10fa615ec0f0867704b2501410b82c101fa513c0b68beb14622f6a2bdc58d0562504c3fd87e10fa61fe486690d1052a4c942bd85e11879163614a80930b1a024c3b48375248e0ac402785cfa5de173699285f28b1b1da41ba826e8a6b1da4137d2470d1d024e04982b104de2db44a78c9a84df024c1378645164d09be13782b1052a14d484a8c9c8a6b0ac4a0987f921a21ffc44385a107661eec0e485f886b30ac484a8bfa84df0ac429a8295212a09b616d8b96812709b41ba80930ef20d645b68d85188e1adc15181e117ca0b04137435981260d64245c5cd16e50d661ba809309161de413682b10b42504c3fc87ff21a2221c074872705523ee494a850f0b9e163431d81c918920d64549448b856214d414a941305b61fe42458bea8af715ec5ed426f8d62019a049c26d0562024c5b68c47052a0b349c487f91ada434433f918d17c9024e161826d05621844049826f0cfe2c52137c95d0bae1684a0987ff110e1802049c61f162a2d8c9c4826f01264d7c5ac461f85620a542d094130ff21ffc8688887264a30f46b783b3062a1eec0558add02620862308c2b10a6a0a542d0941327121ffc443859912ba175c300c3b30c31166616d8bda84db09b414982b1059a1fe486885990a9a1804307d18f083d18061588293059a1fe486887fb0fc21f4c2d081c9061617e68c78a9e8be7463c648459985620a4c16687f921a209b423e918f172d15368c78b2685032f6c6488b63018a4dd46f183e684db1534160829306ea07b415887270b321de416687fb0fc212b4154826d1f724a54337837f0c92143c14081d9286607e22f0cd731ada2d8c3a8944924f2168434880ab0bae0c2ca308adc8b3315342cc895d0da2171e14985c68bbb02ac2ecc1bb03921ba201ec2a9095a498c01e45c783da16ee0dd81c904d2094405583148b330ac414982cd0ff61f843e983e31ada2d8c2d0830b03922b722a6c2930562153416687f9219a0b6c5f28593a8a22faa2bdcd730de235b22a6c2b108fa2f9458185a10766504c1f187ff17b6221c3a445018a9a360227bc3170c05108e211917b269511f614982da87df111c5ac406b80d620d2177c76b07dd04b60e8876b05de0324367812c87130a5c37843598aaa1eec1cf861485131cfc9b7426d8ef20d620f2ccdf02eb1d4c5d44173818e2f92093c1e500590496144847c8117178c1d9836b0b3a128439082bb09ee3d94412882904da05cc0ba881f21aa1fc43dc87dd0712486ca0080eb035e00d428086390116049409388348227078415386cf037a03e408945738586521a2b7c2c322ae482c41c876686b33ee41ac92948aa31a94347454d8ea62f9a29ac7531605147e2ee85d90c9914263c4864c87973bb41e5857a88331bbc20c86ea89bb09f412a44718bc20dac1d9847089674bac4be44998eda49a2238c081209111be1d98924884b002c0c1441b8e46225499943ed875e42121f4c53926e90f9e15781db03df07bc4be41c383b6070a1e6c66328f50f2e15385c70a121d2a1a3d05d21120d1c76e43c9804e3b840a9909286bf0d9c29a835e876340a4788837b207d03661b180e5070a036405b803907921134a0b80b507960ec410e809707f10ec622683b119850f2e62d838309d90f26a0b8c791a6e1174ab1935f11990e1607280d9016e00e41508385089a260c15883c92ac613b424a94328793187c64043859a7231e465e8371856224d2072c0e501b20d8c05b8039018a0aa425683850ed20dc422680b51f46233c7c54385816e036401c8371089a02d41c28bf918560ec61e584752ac50e161f18c5b11b2330a1b8cc79184a32f4059826b85260c52072c0d9007202dc072844d04d60f8c4c1426b97f236b461640e59a7231e4612829b01660c5465e40d981b20d8c05b803904d6505c9af89650e520dc41c2846f01ca125ca8386e31691039605a84b7149e039442c8275056220fc65d83c5065e0e8487f4385877a43443fc885909620b44a834371997a34dc466889885df1dac0e884fd057b13441e4426b84d603641b180b700720af496b872d29ae02ac1b882ef149e0ac44bd4371997a349c22a810e857b09ac05b8039057a1134177897b2a5e1a14954426b816e03641b1803903c60af49af94d7149e09ac1588cc519861a8c65d42ef81b20d8c39480b708de0ef4868885909624d7ca6b42bd9a7232f428f8d3682ff0b0c3b3933d04a9036601c80b706c60af41c283b1016a113406c8371038a05fc25d40d9807202dc1b182bd070a0ec41de80d90f6505fe177817f06290ef6a978fe326490dc601c80b706c60af41c2837107630aa465e8c251a6a0ac41499549100220ec2b18d270dbe251c69b438586c60de63b581d11f724a54287862306750af605b8039057a0de41e68039016e0af41bc84b110b243441d884b110b6435442c90d1016e54bc1c281c507790de669c8cbd184a34d424d82b10c02552215ec363016e00e415e8379079b126ca7483e318590de6258885921a2)))) (q (q (ReplayFast.packedGroup 6 0x43441fd928882eb018c59b826f00c605d46068c6103b60a641549357012e1f1c5d4918f0e62198445b87b119c21f8437281f882eb018c6068063053209bc15493570f8e2ea445b8ce102ea25742fd85fd036205fc04b80ab017e0fc406b82710f521f840fc8659286e03dc66541b188be116465881b1199505fe368895d05861c9c0bf807c82eb22dc67082a926ae025c14c8cd5016a114406b87a90fa61f840fd817484df018c59b806304de31840598cbf181a1cbc172830319c244643a792471f724a54062955706fe47a47c5430398c2168446c8cd5095e0b141d9918f0e621ed43488887223d0b96031807684df018c606806300ee018c39782e519c2446413742e5997e16841728cd512ba175c1d98619197e168416b888485cb32fc22880b505ca1ea418142e58b420b5e3e987e1061605d60e48aaa81270e0c1f8407782ea32fa031c06300ee326c1728b6d09b2361203bc06305ca361416b82c1012634f425482a926ae025c03b935f03c215046ad86b10ef2360422c84fd252a0fe409d820f27e501de03182e51b0a0acc623954900c6024c69e82a926ae025c16b84a916da1fec3f087d3055201dc0e48ae685cb018c5b6829505ca01a464d42e58562018c0498d3d05ae22dc5b6829505921fe486893251ada058c4ae86d10b8e311a16bc06316da2f94157855f00c64dfc5f242818b2a48da082c2590209092e1318281187908be1de8d3284334e2461e41fd8546547429341bd859622841598bea81e70a8c162868101e5055e17d92aa820b19dc0f0815f090903ce33880d3040a455c26b813b01f1034e25482e309ae06f203bc47b28da49da031c0630916018c1548093169a0ac49ab809700ee2d8c25780d3164e153405990d107f21fe422180f316de505c35e830712b103ce22c954916b24d7c58a40d380c60aa40498b4d26ae025c03b8b631242257436886511606058c58a82930b7501de158932521a21fe42bf8b6f282e552458a40638126018c03b82b128261fe4868829501a6463c8648ca081a70aa415894130ff61f843e987f921a24d5c04b829501a603a407380ab016202b43e38157286e03cc3bc81150d8a041444881fb0a2e2bb20fdc30b01fe17ca079c0971f724a542ca864901e604140f0811f041e4942082c29521923132079c7e1052a17840fd925701e604140328007035b1e740374157852a038e8648bea81a70ac4a0987f921a24c9414a90c91ae501de03180930a2e350a031c2a901c64d5c04b807705620a5403188b70ed2505c94a80d30c9217840ed87c7172d018e071829500ee055c15882c90ff243440d6806302c70b14257857b05ae1d9a031c07701c60aa414a8157095a4d5c15882c90ff243440d687ff110e07f41c089230bae0b8c2fe85fb07a60864031880b283e165430a81c902c5086614a835905620b243fe87ab0ff61f843e984af012e0054898843b0882110c239835501ae0e4c059859508f6072454f41fd8b8a1f0c28a8392835b0a548c7826c82af0ac42e740e380ee0ac414a8093212a31ea03bc2a90a6a4d5c04b82c3052a0ac403b88b70ed2505c36f86bf12424ec47dc868f01a600543248669045e47442f081d904a901de15882a90a6a4d5c39381570db61fe4868807701c607840bf40e38da2257416180e282ff25740f481e7040a171439580efa2aa0e4a071d3b700fb0a3c0df825480ef0aa429a81570db61fe486882b126ae01dc9db819480ef055c4ae84af055214d49ab82c3095a024c393807d051e034c03b87c717cd034e3e38b8480ef076436d87fd0f561fec3f087f921a21b441588097052a01dc2f081f5015608d407f80e301ae034c22f86e504223c3a03ed3530b22124c8a6818300160f5203bc95d05861c9ca5b86db0ff61f8436884af012e01dc03e83cf25760eb4220407d97a202a4433800b03b207f203bc6db0ffe221c3fd87e10ff21f5c868895d0bae1b4425782b1052a05b48ed817f035a01f403b81d901de17840fa94910c920414392880b01ce165405685290a11055e15882a90a6a4d5c04b82c30db616343fc87fd21a21eac992815703c24d7c7569391013e11b4471817d004a035c09c80ab04960864486820b15ba0b9474f41579ade0aa436d87fd0f1a1ffc3e787f921a20ac42568c3d0bba039c05585d928c222ac56e812102ad17766b7869105c6135c0de872b1aa2238c8cd458d85620a5436d87f921a24c942cc4535852a024c15887c7178a14d436d87f927124344699895d0da219fc2ee80e685af17f42fd852b01f2171416b89228af70aa425686c70d9a0b8c49184d705bf171429540938af62db414a809305620b7c6c2858d2902326a2c6c0930af60ac416f8d85055212b45b6858d0cee54740f082590a82165410b8be501fa05b44be92eb289d16366c282b116da0a5462383e32a9250b418a8d6d0ff61ffc2eb80ab0d8a1f4c3f087cf0b1a51844558ae7294a04840aa80cb08f617ce42981fa8b1b0a54215c2db17c90b7e15483750ed2505c36f8fb9252a311c6ad837f05be192424e809d085635b22bdc57b0b1a2dcc2f98b270bf302cc3f545f38af616345b98093095a1a54581854112222c522a0c1e10cee09642a0944a8b1b0aa404983750ed2505c36f9295248e2c545ac8649009e0274158849d08562d8a2bdc58d0af6168414a88a728e6) (ReplayFast.packedGroup 6 0x1f9c3f087ab04da02a40598687051a140437280d68017003c0e9800b00ee32fc5d4806319bd01de0b985df0d2a50b41498b848017002c00782a700ee33945d48c0d197e1b7c49093b10576332c66a8649093a02d4040949707b603aa03bc1c30d7e1da4064800f00ee08720e1cbeb1b0a1d4c6a14077812e0a9c36f876905861afc49093b105c2005434780ad0c92474429e952f04aa1ec40ec87e109da5284a59400b8016006e03b8cde8017002c2808d3e8017003c10e80970afe02b425682b1003612bc3e4895d0da202a400583cf2576180c29d8755086e02ac22183f08153309c23e8bc48037313423e8bea8017246404b857f015a12b41588727095e1f244ae801b0c0602a4956800b0f8616e41e181c3170a2f44aa4849d0fee123a0e1c47d02cb1d4c62340ad97b635b43a98d3280c70afc238404d839e0e4c9f5915d26a1003e031800f0546013425485bf0dba4feca23951d015a2cdc5b98b5916de11649ab8097041e4e94a1283f9018e2d8c0558165160502b6031800f054601349fd8649095216fca8e9447038602b40e88ce11996318422c82b90d3a4f7ca26889e83a3070c031800f009a12a42df951d015a086c0e693d4815b018c026800f0b7e0744254951d015907460e8829503860acc031804d059a1fe48668315254202ac34884f284371adc0e141d1852a070c007804d0952018c2df951d288e11b415186e726ae4e44350809f072a50b41b7836d0bae0094295892f0c0d070e031800f0546013425485bf2a3a1b7467281c30a9e086a0e1c063009a003c15186dd19ca153c0e1416585464fec33886810b7e05943a084d70a5504960928819026a04b64588024809b003c03193bb009a018c007812d16e6031c0e68b02825b2dbc3b5812d05de214459383ef16c50136031804d2776003a026c04d03a23184670824b25d23392125c00f00c61dac177885119aa332c2118081039a2ea20e8c04d015b3384007935f199612b4031812d19ca0784151872703a233540568ba9058224f431d86b102fa192c12a86d30d95074615f869b07bd02b6031800f025a01ae0638ce4809b07442a7821b05620a5416682710ff21fec866881f21a21c8c14a800f25d25114a2492a124f2156463d804d015a1a64349935f190e12741b5839f00f201aa10dc00f00c607345f38beb172e1dac177885117b6111c5e841d18a9e070c1588295059a1fec40f87f9219a4344391800f26be018c18a944524f24a842ac80b1015a07342928be7178a2f4403c8693093a0dac1cf806b8bca0bac90d83870b4e01aa0e1c063001e04b40e68bea83330a8c9d5413389521dbc2df87430cd24ea413d946b03a206949f3802c812716fc3b581d10dba100413d85f50ec214cc319406789fe0e4a02fca89073e554a007c063039a003c031925d0b661f149dc82a9095a086c393805f058e03843218199051e1094054405fa77204cc92e85b30a1e1dbc0d284df0bea120c9ba81d504be3df47c2839f1e45003e00781cd00c5003e007821b00c62dbc5938b15166e0f3446c8b730496204c5ac845913f5003e03181cd00be086c6068b85269e003a02fc21b00be019c0498ce117ce070c64e405f80c6199c10d826305521dac0e886dd1f721994311805f102652f202fc2a9095a4ab4469805f0906105c236937506ce4ed47bf4271a9023272049c21b0df6024c23e8c608437018c0e6821b166e2ea40318379003a339210dc21b04e2018c15893b90c9249742ca87c50266236c15484ad05ca233c1818b150c562c0a181c29505921fec3fe87d30fc208fc3d588d306be087404b830308f630cc4158c1886072b1c5698ab908ae130a172c0630f8a4ee432482b102661b0c2b288db11a600f43b7871d08860b945818a7901023a22172c29505921fec3fe87e10f56087404b80d7015609448ca83610b5e306493a8ab885af0204544421b80c6199c138837900ce0ac4134821d06aa0b9458a8b6f0526086caa487f90ffa1e3416b42e586aa025c324829505ca0b24879830286ab00fc28a8403239a1a2c95680150c7e52fa181cc4924ea2ba2172c29505921ff43c687f929960b5e86690d10c925124950881901561a448ca8599087a110c43d840e80cf2fac0338b7284e3075403140678a9e3392031c06700c6337a137ca9303b62a7a0fdc45911ad07e633a817f88d215a2033c06700c62cda049cb97170a1bec5f340678126018c672806702fd05d62fc8ce480cf05d404981e10546018c67284ad03f20b0435881fb19aa04543bc929500ce13f49ab86d30276083c8ab41fba74a150467041f980c607e20bac063012633940ba817f8bf231820bac063012633940bf817483f31f1c5d4417f80c63034672817f0d8a1f1c5d485df05520a6491d91e5117e02ac3e987e111222aac18581fb0b42025c9ab8cbe82ff018c6068ce50ef23ee42ca87c724762ea416b88be82eb0dcc66a409380c62cdc0bf817500c6318405982b7282e33849af8ccb08b2024a0d8c4590cc105fe0ba806302fe16b467087c71752058c66a8451016a0b0c151935f27224d5c0e48ead1996025c04f8aab02fa0f14012855501ae04e43d387ad21a220fc44392c521de10841d28691073a455c30b820f0ee505fe03181750b5a338465f85a106d611bc1d98ba90cfe4d7c66a8ccb093a072455587bb1106)) (q (ReplayFast.packedGroup 6 0x15949cc804f015a050c10f8175158e2a7c56e82d706d60fb20bac7872ad205d40c181891e1205347414183875e2d320bace99066e3f02043c013039a07540e9800b010e13fc08c8f4f022e1fb4268800902ea0384005818306c216bc68d8d1919ee32c425083f68307002c893913306ce10b423185131d823d740658f8682eb1db438b86bd0d7e449c1b085af0159021e009808703aa073400581d3001e3aa48ca8e890386060c0f54087802607340ea81d300421db431985d7010e05d40d1ce891d52070c8ca818381fe05960d1802682932ea4671816d10e5003e53c800f158d03866258b15184e2e141c68c0c802726340ea80130c4e0522009c98d039a07540e9802102ca175c31485f10bea09a40ba81b10f920b0c30586bf0192004c08b87ed00120034070814509b905d658a84271709004e35f80870f920884394874d001621c48ca823b028a004c0c1823701ba05d41178b45038601841d78e8a845f03fc013822f00c23a1c1ce8e9a845f109c5dc4175865209cc1b2870b02ea009c117837d1df63be40658e80845f00ac7f386891fd906c65a6842717890676048817581fe2dc459b8b6309962d62048c091004d05964c681d502934e64134400f95d616a400740919d460df47818f0702a23a02043ca79084e2a22010c021001602440a481d304d207144a5825f0aa21c4438292df0e5206740cb859503a20b0c147823503b208dc35f8221033615840d885d70b12172c288836702ea104429c848102ca038416880970ff643540438c4b184e2524623408785a21ffc44387fb0fc20a4c0fa94a1044618540a781530a96155c75880871d55088e6ad85db1b0505d60ba82d10ff243441218223045d090e62582970431088e16887fb0ffe435444381f10c2a51e42ab8d1a83e30f8c6b641b183d606c4054c0a9197d07ae6258b85021630320d8c173004e402c1e481f1239606a6168842b0ff64354a3c82db17d105ce06f8293076610aa0a4c00b012200842e8862304d24e6412f40ad9a362d1460c8c6d177232c439083e68123073c0ea85d0804316540058173038a074c0e7819d0336252c0d481d10042141c2e585890b160244347804f02864dd40628f731ed20534748409183a607140e786f50e1a02449c68149232a02b405a841481231c3437a800b038a073c0e880912692138c0e981c5295202843c3860d01be06c416882b103d61fe49d090d10eba24b42e641b184a202ac0d882af272e0b4206fccbf0766337a048c70d0e021bd40e9800b038a073c0e884e70122038423f85730ece0aac06f91ed061e090a06fc49509024dd4a59811d1ee60f949d34091802a138c0e981c50e52037c11181eb27421d74249809122aa090e1ee810c84470b0c12884eb0d8100860058173038a074c0e7819b129606a42ca81d100423aa49c691950a72129c15695110fde16bc68d8c191a1a32c414d93888437346c5dc8d1719ee209c6584021801607140e981cf033606a40ce821b004205140a180150d7e038423f86a50ecd086e0cd8ea883a32bac5558ac715120abc43b41a98b2a1dec0078fdb1f9a41140a98ec282e7002c2e8819303aa188c0e6862d0c5e49ac0b99399009e050c06293751ee63e1477e8f691f024e9c0a78a7915562a2454f81870352088a0b9c00b0b2a075431181cd0c5a18bc935800f02e63aa49c6919509de3a240d181c301fe02045c241c381022c0a0d1c39d1f8105ce0058595001e49ac3948ea9004205140a18761002603749d6824280471c840d1400f95d62aac5498a8915d20abc872400b801e0a9c00585c909524c5431a81d302e61de433680230e0a070c007800b09520ab20e1c00f039e0a9c00585c9038a18d48a5819f02d6070c9538365232a3aa20b9c00f00164c543b4800f001612a4156800f001617240e7817304ce0a9c0e293150ed618d48a58643033e05ac0e181778b920a9c0cf817b050a4c543b581c5095248dc1e58ea9250205da0e1ca8927d62b9a0b9c00f001617240b986350952070c10782ac8387073c0e282ad02270b0c153914b033e05ec089856f2416165c257952c82e7003c0058173043a4c543b582a70b92071431a8393246e457428a86f3033e1a2c142863f040e1d9a0d8cb8504d62ea20bad435196105966658457196103ae168811c80eb50ac3ff400b801e0714005807501d619dc94a410d97a2356c3a98d2881d701d4075800f00161da498d810d0c8a05d466f410d98c22e5c64d8695194101d6005810d10a205cc075826703da003c0c284ad11a64a549ee8074821b003c0b2876b043a025c005935f01d606c415882d10ff2434408680e68363338463081b1199505ce0e7800e821b02cc00d40eb81d6003c00581e104b219dc3e182a70336085a075c0eb02e6002c42881ed001e061410e81cf0b82234c107914b00eb40a47888fcd006a04343df87a1076201d20b9c00f01d605960e9877881d7002c16181e1001e0a9c10e80d50d5a4e8404f8179004a065c031c4ad0f860a1c10786cf027e165a00dc173172d002e00781c5001e074c00d800f0016309c0e981651709002e031800b01d505ce64d875318f503ae10e809705264d3caa487fb0fc209b43438649252a1da416d8beb29022e5a031c06303a6003a03bc3cf125a51d422040638016087404b8293269e55243fc87fb0ffa) (q (ReplayFast.packedGroup 6 0xd9c37b84670081008600580e100260ac48f082cb0ff61f4c8f684ef00460df4010404981fe0572007c1d5039a3aa48ca81651d1100260e681d503a6003400580090c6212f4070808700260ac48f082cb0ff24334134800b0ae2012400d4009839a07540e9800d0012003c4c6404980c23a9c0ae400f8016021c11d843f063e4654090800f04d1008602480ac801f002c07080130442003a009cb3701fe01d2007c6e101c20ac48f082cb0ff21ffc86687cf02ba03fc0aa806100360d94388870b1fa63fdc7b880131fe9002600481cd03aa074c006802109fe046426884d30016021c007826880eb2cdc0a48cbe801f002c304871106ce006c030800f0121008600581d303aa073404380e10012182c00680a900421dd42b080750dc2002c07082b123c20b2c3fc87fb21a2433486a815d01fe037c00580ff02b6009c416884902c2050c6a04161913a49641de846081bf009c1a680de82bb2c0c84e8b7282b7002c07f80270782050e1be804880eb2cdc03a8cbe801307340ea81d3001618bc0c98143232a0514004815b06c214441349511061d056e00d888910c5050e00581d303aa49ac31781cd0151037e1a58ea0819309f47ab40ad8322063c5c240a990e2021e5758a7915562b1c1c68a88805700ac0e84049853203fc2d48ce300922fa203ac5a919c501264be92eb0315008675180ff16e22d3459b84a105361e5a007c00f068a0d1a007c33f06960d34765400d80160084007800d00921dec03a904b26ca0714054407582ce09a2024c00d001e00840058049039e07240b3815d0aee4d9403a86bf04a2086c89c8ebf20760cdc817407580164d940a18023015a0eec81d4049801a151c00780210016032405481c526ca12f47e494a520763cdc06f91e100920584ab48537037604e40ff9047224e021a024c049056207fc16485d700e902a6005800f0151008e6a08c27197e2f140118c7a8287337c5f28c471b06326c011c0b300450326007800d0042097c37e870f0d1e03240ad800f04be003438486fd0e1e49a424386470d1e14c43e48713001607142fd82050ada142c0a1821f064d056e29881d70c0605ec15282ad232e067a006c00f001a0714086c00b0151030e8218ebf02a24002054c0a903d6079414981a8814b312c2ce8c4681233b9476d402b95d62b1c2ce8ae6802718dc190400d801e00840059365001a0724009877b04d2412a009c00b001e4d940108013001a072479b802b037607fc8239123010f0e94817402ba6ca3afc81d8f0d208600ac80084ff02a2409c1bd8ac680573aa405280908027003c006802100260ca40e4825f0d7e0b140059365010e1c2c38891410ec21d8c064846b0376121c01584ff0fda1032015d365012200ac052caeb14f22b1c0868ae680573a8c03085752949004e007800b0286004c38887050042002c0079365001a072412f86bf00560884370874d06ce13fc061841103fe13140dd889b0122212c052815b18962c54613810d188d056e9b2822302b605865758a79021a2b1a0adc6e10ac23a8c23080ff0bb62dc2061c00f004200340e4836709fe0d94891809100164d940ad80c281232cdc65f8c0d155603fc04840c385a2090c3fc80c321a254bc56e415ba1d6129c180820522d622ac243805923a21022009c00d0392003c12f86bf00160b14010874d22821d840dd85fb0bfa004c0a1cd1b168a345c67b8cb1021b12842254013a6ca00ac12f822104e6004c385810d217221c484f90ad0d120ecc563410d89fe045ca60836081873a8c0ce817480271c541b393552a650036005800f26ca0084009800d0ef6412a006c013001e0084006800b26ca030a076cb3717521f1c66f40c3a08640ec1a78ebe801b002c006801b9a362d145dc8cf7071a32c2006c021001e002c9b281d7002603b435f8729001a12bc4ae84670e360d941b3801b062e0fcc2c78232801b0084007800b26ca075c00980ed05861afc061814308d2056c00691cd03d63d6c04e810c82b711a435f82c3049e079c0ad912306c1056e005915509de05cc0f540c382d2094412684ff03ce0d8402c80c282870d941b384ff224605a2076c00b015a0124233836506ce1e6427f816880934dd40628f828037081c00d4041801a094200dd2310d19004e00781d702c2056c0a5800b26ca0084009877b04c6427c7f890ad20363bcc110852300920d3c8dc80408027003c0eb825b0dc205840ad800b26ca0084394874d00261c1438886f901c200ac043821b102e0d9400d853b0eb2180c2c284d30b1e050c2088173004e4024848909b01da14b427c86a882e705cc0544143a6ea03149aa8fab1ede0c3c0f983f51ea9021e04383af076e34f2043cedf21220d44845401b8042003c0ad814b065202a40b990091dbe3d0c84c90bb1e2d004e00781d704b605840ad800b26ca008400985d7040e021c10d81430d7a00ac00d81b1075e402476f909104560cf41a88f9d20e610b48454143a6ea03147ce8fa5069e3a5a043c15b02c2096c009800b010e4dd40628fae810f1ca435e84af08ce205c38a83650a2a14ec016868d0b1e0fca009c04f26ea03147ce8f771f4a3c047b78fa9242a3a5a007c0210016074c0ea81cd0026021c31884bd0286003c0c1c0e11f9a22f40bac0ff1699050e043862703a6075425e863100260734010800b0ae2) (ReplayFast.packedGroup 6 0x3400380ec80270d3c108400f88d20bec0079192800f001c0058013162a07140f54013800e0ac40058c4b052e0b2c3fd90d50ff21f5c866800d188e00242cf92250e6e127c3248c332476006c10c8359189a2e143c084af0da21f244ae83cf283e02ac2ec896b0882243c21d40078016001c14982b105961fe48688013038a46345f440138526002c003800d1b06004c005800716e2002400682b105260b2c3fc87d7003a2fa40e48aeb0ff61f843e990d114920dd416283e30c8a14740738d71193e01e405586d112ba00640dd85d90b2a032412a853926ae023c077401d80162dc46c1801b810221b2009d0c91b11003e1b68393285e15a2003c00d000e073c0e4829305620b3c3fc90d10026006c40e800f01c5004e8c68b02801f0a4c15882cf0ff6435492287f921a2527c40e8bd117ce039c05585390041001e003800f052607140de87f9219a003400d829305b6164a007c00d03ae001c1588293059e1fe43fd87e1001e004c8668d85294a360432a8fad03ee326c13481d905821e0a007c00705620a4c16787fb21aa4914006800f0027002400382b106ea0a4c39082cf0ff615643fc90d101ce03a401880130fc21f4c2cf801d0dfd00c68648aec802743245b9400f801212ac1588293059e1fe48668d85294a356c0d9927903e20f3c2328407073e009a003c2b1002600240c2800f0e420a4c006837500160b3c3fc87fb0fc200c43bd94ab054a025c1348ec31e763c44014804500ca01cc2ac879d000e077404181f50bc205ac07e85030066054c0cf88a9048e4112018c293059e1fec86a92450ff2434400481c505260f8c2cc802b231a2f42015d4a9120614e2009c009001a003c1ba800b0562004c3bd87c903e20a4c16787fd0f1a1fe486887fb0e4203a42ac80e7005629e45b78b630caa155420c402b8fc21f4c2cf949f0dfe2ba400ec16f0031004e0068293059e1fec86a9245003a002414982cf0ff6435492287f921a2004c5ac80e701560f8c29c8b6280270a4c39082cf0ff6156486a92450fc21f4c3fc90d106ea1e042cf80ab0dfe03a40b7801915a614e4009401988f6063c01880190359007614982cf0ff243446ad80e7015614e40f8400f801e0714158829304da0a4c84a401b852610aa007c2b105260b2c3fc90d10a9a0ac400680090016003c3bd8261298a3f34a5280ff293e2ba2007c2b1113a1e0405580b307d2321a006c00b03a60734006800f181a31348f18b85104606f2007c00f001a33940e98b37039a00745d4400f801a07340ea81d3001e29e4544801d15d9003e00581d323c200340e681bd0ff243340078d89213a2fa2007c00d039a002c0e991e1037a1fe4866815d0216003415881cd0016074c8f081bd0ff61fe4866800906ea24ac5f592a124f21494007859500ce433493c81cd03aa017c0d9400fa1aa1f843e986ff08f602b439b817102de00c426787a500dd003600681cd001607aa006c1d5001a2aac0e68a8900162bac39081d314f2003c00d862912ba004a00dcaab0f92004e1f18adc801f2aac157826f03dd00360e6800903aa074c005800d166e2ea467180ff02da1c8415d801300ce006c3b6863104d2003a011d1df0319006e00481d300ce07345d480811e5d004e14c85950c4618bc2de85b50fa20cec8e4400d8016074c0e68009001a019c00d8b7117d225f43fe878d246e004c3b686290056361c16e82c312ba1d9c6b886910d9e518c0208d5e80270024006800b0036074c5b880ff246e07540338fcd00261264134401b8012074c006806700361db431886290056257401183e316c5008e4ae82c30012074c033800b01fe003c01182af12fa22743fe878d246e0e4c3b382dd23ae1a44367823d00823574a4286eb1f76054475240418726456c18288ae805718c43b681cd03aa074c13081a2803700340e681d3003600ac0858b0280570b0c00481d300ce03fc7e692370ec61d9411e862710e1008e0e6802187c62f6a00dc00d0016074c8f081cd002603fc16d8b02802700240ea81d300ce1382006c00b03a647840e680090b2a188c31785bd0b6a0cec9a782cb0ff61f4c0068b7104fe2fa2006c00b03a647840e680090b7a18bc31185b506764d3c16587f921a21654872800d00261532006c62f039a00345f34013853603fc0b684b3031900360e6862327322e5c0e68623009e1a5c5ed4009801200340058041001a002c0048013004207140e4936514f22bac5558ac715da0a6400d4021801a002c00480130056073c005936500422d346a08cbf10422f1435781bd02da1bfc3fd402180164d94010802280270024006800b002601066258c27181a313414b84a1014a10c2009c009002600340058041038a4d945b88b4d16e62cdc14d801a8083002408640239b12360c671869517d1008614d84a10e7622b445c90cd100606f45d48cdf24f63392009c009001a002c0c293650ba2052c3bb904b04be004c7f880ff1896309c6068c4d23c6006e25084308027052c3f684bd1ece42b477980cb02a23ebc11d901a801307340ea81d30016021c0e981d5002612f431686310012073400581828027002400681d303aa073400580e1010e004c15891e105961fe4866804921a2003c27f926b022e1fb421f80c312a21dd400d80210a99006e005808712a2008c00d80611d723af41a08eb48047))))) (q (q (q (ReplayFast.packedGroup 6 0x83c109817b0212018c0bb8aa90c8a2a72028d35f054200e49ab805102320eac15080c7231a43443fc885901ca23fc264841f08ba22046c540e18576045a028c2a100724d5c04f939126be0aec39380730b9218d448584af099203840e785ab0d0219c41078213050a0424189945b02ee0c74028896127060172092cd770ebe35d208cc2bb26be045ea7b94db109d0436070935f05760eac9bf80ff8ff22164a0988ef06ae2d6a070d35f29b603b436a80e081db4dfc42c871e81cb0d5c2c38d6481c333342d88ce6818717c433d40ad830203e2052c0ed00bd021e99a8bb080770f1405a8455092e0ee425a832510b2216c13a90d1107e1fc407092c4805700ec5bd82b101ca021c01588db1716126c5278b83014a110c22d845516fa2e0417d941f270a19e4952866b0b6a00b2052c03b01ca236c5c582b10936293c5c18297212a2de40488a751719024625784988057021c01d80e516f60ac40158b832a5e293c868849b092e1fe45c58b810db619d431a8af6805700ec5c3808716f603940158b8d012212945c540918076145c3398af7092e18d433a8b80805700ec07282b101222e2c24d82972442425457b8b79005636e45c0409180760aa436f89211702160c5bc408780762dec07282b117121d7c5c582a9010e1b742df93fb171a4e945c193570dce4a9c17f82fb0a2a1a2c8e6863f09e5021e01d8b7b17121fcc5c3403b8076021c06c803305424e449af80ff014a0ac4061844308aa02444188bd9021a2f5c362857104b21c6c32485d326ae22b404f8819041202b48ca40c383a60364019935f009a12dc07f80a5159a219440180c2814b00cc026860b06ea1b8448e8baf176202945d28721057e09e411084550ac64c84902929d10b6149486a83a30bca074c87f8afb299a0f1c5168229011103fe06c935f006602a40e980a501fe1154086c2b1172624d45eb40ff856203fc24d8b05129e2e7207fc2b12ac6223c5ce40a5975e2e3c24d82b72ac6293c22d8455014902a63b687c903c502965d38ba1083a2e92043c0d9007602949af8087009a03fc22a80a9174903fe9af804d096e219440180ff0c4a12dc42c90cd175648ec5d840ff85a22eba061c6db1609021e1509357013e4d7c2559391121225d4a8e80c3092e115404340c3974a2f4c5ec851715fd021e4849563096e21644328803010e078412c8289015a2ec436d8b06815b0afc09240a581b24e44150803b13ca4d5c9af809f009a02b40488455174a2f5c05282b1052e132484a8b92815b558c25b885910b6434486a80ad01861cb475687e50156015c86181091756099457d40c3aac62b345c740ad975e1dfc4d0408782322e3a026c49b092e2f5a01dc0d9010e00ec9af88e7009a2e7c5f8404d85621d7c0268bd6807700ec04381d305461b7415893fb0b7e12a49ab92a7072a080c107928f06de0db4061811f0a560b1c0ea8567027e3aa45458a6f00a220ca043c03b01fe2eb422e8087175e166c42d823f175e2eb4150935726be025c5d2810d0ca6170c1f58392810f03fc15185bf27f6511c3248ba506ae4d5c373885b012e0b9c465403b815a0e14056877b0076021c9b0829f26ae025c47382b1025a1d7c08b8bef17ae05245fa412d911e2fc208bc2b10afe1d7c1fc8be101661f245ce408780764d845d680ad175e00ec5d28653039e04b201dc0ad26be1dec473810d0562045c01d8bf314ea2fc201dc03b0ebe0a540438bd6822f0ac408b8bd50ebe2f5a08bc2b1092e0d5cab18a4f10ca200c08c87c9048a2f7c5ee8845160102b606c80ad022e01ca096c8e7175a2eac5d28a8306ae155445241178b92073c31a887505464d5c04f913b041e080c08981771506191454040ad8952045c0fe85b705461de43a380f900be4d5c1078155013e4e440968563015904b642c886521a2433440190c32a5e463c0558119025a1a4436992a117c504b69058251050a04fc096415597562e945d88149892e4cd2090c4970ba9045e9af82a326ae045c0a180ad092e0ac42b18a4f10ca05244018120815b02b45ea414990b221948688803231e430c08c80ab0329050e1dc8baa822f0a8c9ab88e70976216443290d11006045c15890c301564c948c78119032a048636d8b0082331b6c57c411790ba1eac42c90d1012e239c8c78b8f022e0d745d3411790ba1eac04b93e3032904365d68ba5175e533435140ff816e2e8a076c76b10a103a61dc85e313dd038e12c86bf0add03861d0832e81bf0ee466640cb871e335a064c5951175030e24893fe80bf0a8c02f40ad8fe62f4a054cbd30ce62f62053c4970ce502965e98bd70cba2bfa048c44d08aa2f3a043c497002d01d622d8d1280e712a42e481fc80cf05e4458405f8d0621449fd877880772c1424d8b0500762c1a026c4971131012633e941a80671dbc2548974806311545ad4023a72a1e0a010c0fb0081007615d91c6803750dc2094019a8120632006c8ad0fae029a004c6a509a24412003c0070032073c55581c517520024606800b19c6003466f801d0b2a006a00ec0190012001c0e28ba9001a337c152804c80370a6c2f1808127d6463413b87b10f6a1f843ec8887035e18540a79483295500660038c0d166e003466f800b19c600640e48aab0fc6338407f859f05360024a628027076e32c40078ccb0cbe51f413b80228033) (ReplayFast.packedGroup 6 0x5f4012813924a21f9400280ab0eee1a440af810312a2479c0888af4807302b4ab18c6700723232039d35f0062004c0f68033022a022c24d8073083e463cab190d108aa1fe44408ccc80e707b4019801300624d7c08a808b093601cc32e8b1f052e0ee44064073893601ca045c08b19d2329441e8b76811702b40398c67191a022c59540ad892e53dc5af883d191901ce05983b90c2501be232915880630364254801302c207b401982a30cee202c2db810513ca4d7c0528097006100e615884970ac6293c4328733164900de15880b3212a0fe414a844d11d900c601b82b10072107c059909507f20a5401840398c8a00e46478517164500e624b856310ca200c36d8930806f00dc20f8583199900de01b8c5d029231a201bc0b3231e434442c856319a603548f2401381b24d7c01b81ed006650dc1ba801305424e449ab82390272072401c84731a0e16048478ee700de0d3c8514039865200e423694d100df3c747a58ee7042202b4105888a8073244c4ab4013806e07b4019801308da53440e482672081004e0f68033286e0a849ab8239272200dc1ba8039058a3ca425785fb0bfa1d8c36381c90376099c056896100de11cc2c08f1d1e96423c7738013214501be257831904a605544ad403983da00cca1b82a126ae08e401c84431a0e23bc47f94db06320afc104851701fd00e60f68033039200e202ec4bf00dd00e601b8267007211cc8204039806e07b4019943705424d5c11c826727220c6402e81b9036a06ec09f813d269a080436b843d02b2046412984d7007101761338957015a02ac0ae84971f8e043c15b8a96806f4d7c01b81ed0066058ca68403783da00cc0e4877b00ba07b40198779058a059423692830546058403980d327224d5c31d811b041e05f41458139121a01640b58037016d01760f6803303920594062877903da00cc3bd8267043a50dc08f82a3095205849c8936d02d6135c02e8137027a049a02ec4d7286e047c162805d02ce070407c937682d70b1410281b72699059e25485fd0a7e0c6c8b586a127ed03ce1968f6d01e505960f6803302c71de40b1877a82c3134426982de82bb2a6c56b92e915b5056e1c982f506c105560aa93ca82b34f5c0aac35b0a0e0e4a0a0c1390ef904fe02b82412262509a01cc0390db2158c42c90cd2ac6107c91d8aa2826f0a24a138287027a08e209ac1e10c76000e0018216825307b40e68032823321c49248871037604647478ed9074a3bd208cc11921063d341d290b08233054c7978fd3074a3fca08bc8f11d85044e3f281bb0ae503ce74a8f2504223bfa06ac5df19a502de2868f40815b25448b388a880e712a40f080f3289500e656c8ad50cba29da019c073007200cc01540a585424d5a019c033014a0abc99290d10ff20b42019c0d900660a8c9fd868308220352039c039005602b403980a5089a0364a55809709d902969af94f7018101ce05680390056113420880d906ea242443a85c90c6a52ac039846d039e080c1078213022605dc06280a4815b00e401580ad016d043665b83bf19d102de9af82bb264a434442c87f9018213ec24d94f712fa2d7a056d35f00560aec056803901824c9424b90d10f6e1fe446280b728262d6c93d8b60816f333493d8cd2815b00e4208941700560aec15181d702964d7ca6880b71d5a095c05692cf0b2e02ac3488d0b1f8d02b612b81e10546056409a8137042e08540568238816f036420880c506ea4d7ca68846d014b0aec06080b5264a11d477f8e951f363c943d9821110860cdc210405186ea02da01cc0d9007200ac02880a5021a042c019918d21a21fe40e98244821b00cc66d849b0bdd029602880390056029415d935f11c6213c070c49b092e355a052c0a501ab0a8c9fd84a90b7e11b41ca92a706de0db408f852b0636159c1b240cb82da499a02fc7db124d014601c80512806017c019802b0196038408580d481c3038422a891a81c3126c24b80d5818e35aa065d40300660aec3b68049009e110c23385d7111e246c23b849707c20ed4684405f80720144015805f2806032c01994f708aa077a02fc033280653dc15d80490886213a028c02b0ca200ac02881190576017c0658497109e114c0638cee8197031c6694051807200ac9af82ef01c101269e9876d0d7a137c02785f10cf600b42b587148073014401580390092335c06c80cb1aee0a5c24d935f11ca1752065c2af054619dc254890913ca202c3a38b651af205b414a897d0e461fe43fd822701061f4c64981d904b20662024c0d90072014401583ab01aa0a8c33b89e5101633742ca80ca807300e401580510092043408b9403025104b624d812c825304a45cf891b025b125c6b241298216049622a8d64822f500c15093d3005619dc4f2880b0b8a16dc0168117024a125c48d4125818e359a08bc443105e0c5c2b68364821b0aeca018ccd0213125c22a884e809300ac1d5804881cb11545cf408b852a36e2024c03900560144024860501ca4d7c04540e5854619dc40585c527a616dc0168353280603b4221953f0ada151438d825d028101264f2808b095e1af429c841d079e1194024892d086e44c489f8128811753dc49b40638102022a028c02b0576043402880d900c603941d5812481cb335c06ac64119b5018e10e809f01aa4d7c15080730b9218d448581cf0b56)) (q (ReplayFast.packedGroup 6 0x1c7c04b845d10b6217411f87ab27c603a2082c19f033103a6257802101b212a422e81ed0e520b0c368895d296e455408283c3267e22342ca80e91749041621d8441257613dc23940db85524d5c04b816b0c6a071448c92ad0c0625740cc80ed083d00be22e80510e9a332466b83b90cb2158c0b8885b10ba036c11f878d09e222340fd86ed005e0f1c2a485530d664c02069c1ed00420aa406c9357002a025c22e8411032602d4116846d23a23dfc15d826903922e9204cc2c50e521b4403e895c8083464c1b780788063034c09c88ab05e60412010c0310042148414d8099026a0ac406c85210536126c25583e50b2a223c2218395091a12bc0348315015610ec36686d10d8e01046454135895e126c06c8729199e45341b78135175a072c632918f2ac61ec4221845b21aa1f3465a41358936046c03c8cb4813300c4010852105360264a8a849b01b212c42c3844325e64b1c3fd90d50f9a355204cc49b19b203045d68161038a339c32e8b3a80631f2c010c02119da0a4c1f18069258e35ec65487f9039604da010c09900620a4c06c813503960ac4aa4898b100220ec01081b38ac601a46464021a86e12bc03c818909ea1b343638020826b0ac4aa487f921a20a4c09a8017231a013209ac2b12a921fe48688293131603642578729229a0dbc03c809b876a46345de40998062026414983e30562262c1dc81cd1aed0266018847d00ff0f8c5f0403188ba00c4257807f175e0b140e581b30d2213d416c407f81b20aec03f94f7109d01fe2578729229a0dbc8c690d110b212ec1da8cb700f350c423182fb11ea03da018ccdb13721174018816119d20ee4852885910be217486888870f561e34962835d00f201fc04c809b0f1206f40e48aae806302d422e80d9175e0aec1f8809729562cf401881348383001432e8b18837b21342aa851f0c3506e622682ec83671cc463341b18c9249da0d1c4a9007a4d5c4ac80970886233c0b48ea903462a0a0d6c1a9084e2e3c48a8ba483532c7c48a8b32834b014466d8cbd03a62cd43908ba7057611243d890d52922076c62f849901f648dc66485950e79056e3e38b0a81e705bc1549357012e4c540198411023a03cc0d1819881e70aa49ab816f002a47447dc85b7252a143c0d28669262a00f41ba84ad0e4e0b0c34794b724960bd4118915504a2056c12d88cf1d3e03ca0d1c661033f107c3e38b1e833319845c741618322058424d80c1039a00aa0b0c161031e06440028c132a5e43443fc81cd03a600ac4be8b1a82c306440cc8005033a058460a419d889a126c1cb84b68333064400280d90332305460993a511b630420ccc191000a113406c819911b6315c05a952f04f247943d990d108ea210c42c842107364c8a0ccc00503324e240e984c0833303640c8800504f2125c9d28c55186e06562df86e70f86100c10e4191889a036420881ed0062126c14d8191096e216c86a873b0b2a48dc0ca876d03aa126412f80c5016a3e2a0cac031093617ac1f180c1039a2eb20c8c031093606440e680f1889a12dc43288030eb603c20c8c03102c3126c13c403181b200c40c78191039a074c1f18baf167a0aec060918d08f253dc3d880fb02c106460e68031031e0364255844d07c62ebc67682bb018202d4992822d08ea1ecc8688097108621641568421214a2cf41cd84268063073401880d911b6064401880d911b60f8c0638bae8327158c24b865905ee525a018c03102e606461f18cf082e70f8c9d28cec806303642df86e70f8608741738649080600c40b983e319a505ce1f193a5199d03ee3b6939909321afc0b985f1246e08cc87580fa831f05ac06c418d877233aa0c0c3b90301062e5d7893719d106261da83b91a3d060e1da83b9177506061da8cb2823f047c631417d926e3332087c10f181d05e65d8893719d505de158938682eb11dc1f04031888a00c201cc4670071032e15a80ca82b30ac40ac417389b60af2019c1ed006505c624b894482c7058c666416f85521b7a0b1c16319d105ae15486dc82cf0aa47dc85b70491059615882952826203409f87f882c7201c27d4135826a33a20b0d49103b6319a0aec12d075601320acc2bf05762ec2039ccd100e62cca0aac3b916b505265d8811b197104fe86890cd119104de868918d17e104d63e38bae825346345d5412781da2eb208fd33518d1046e15d8081076a537208cc9370055043e99a8c14820b0b0c12a41039666555455340ff99b6099466b40f99176335a06acb3910c22cfa001c003280902de14e886e815b1db4932408b8cba32ca039c65d199900e69e986bd03fe4e4c102403781aa3332018c49709f60f141914005800a07b40e2803280274814990946f1f8d001609480d9014a027c04b935f27220a84018801303da00cc0398039093600dc045841f0582078412c86b1041a04d410b817d004a04e492887e5000a02ac3bb869102be040c4a891e702222bca045d35f014a025c0398039093600dc04f9391054200c400981ed0066022c16081e104b21ac41068135042e05f4012813924a21f9400280ab0eee1a440af810312a2479c0888a7f0f022ac2045c49b011612c42b18c848117216442d90d121aa0994592952f163d00de01b811d2ac500e603980a5013e4d7c9c882a10062004ca78803903da00cc16081e104b21ac41068135042e) (q (ReplayFast.packedGroup 6 0x4600f8c0f00420044609865d038a2c2a008c01f181e008400f80d9077222dc608955b10b243448c78bf710be221c0178c0b095e036410e83b9011a023c00880bd01dd00be10e80970772024a010c03301b2007c0158021005e011c0188c510936030461f800101ca30d2018c0310041011e00f802b004200cc01782af075631443af8c4e805f00cc010801f005600bc018854f162d00c600f83ab005500be01080d9095200cc00f802b148e0eac627845d055a0204a6a84970de630d2010c01f0056008406c8033181e00bc609849b023100be523815a8043007c0158033181e304422e80ec803f036400f8021005e06440e681d300b600c4000852f0562223c22d8bb70a9e2d0a018c05b003e0364010802f026607340c884ab008e00c202dc02101b200bc09981cd0322007c149805b000203ec0348c9680b70ac4aa4880110760a4c0108031012206ca017c01f005e1cbc06c802100b600040308073038a003c03a845b173d01d65a1865d1a1d01ce24d80d905260ac4aa4888f0ff6110c22d90d50e7219242b4938701022eda030c02f033a007a02dc02f003e06740178521003e126c06c84ab052600849638801107612e406980478d7a00ee24d829305620c541f2888f01561654221929f072900be06c801f0526008401d816f000200bc6bb92c707560ee4400807f1076071425d800f00e900ee00f8293004200bc01d804700b611dc24b80e1025a07fc03492c7062a0ee42eb8c8d0ff22004055887d10760e9c49d84ba80b70ac49639185100217dc092404785625524400883b0ac635940ae82d280630384018403b803e03642558375052600840f68769055222dc112946b222e291c01e821d09b61aec04b80150076125c02d84af1242264c183838b2262492c29e89590556110c23388cf0bfe1a8444b90290b5e3e2c02382d480b72f3c1d58d52807707b406c80210ed20aa411286bb09b651ac45b801f052600c42578921060e0e2c4ac82ab08864612018c293056255248c287f908aa43448c68bce805f0f8c00fc02101b2007c01780018d7a12bc39483cf229a119421b836d06de24b400080f70a76403c9ab402f803e008401788f70eda024402781d30bae06b2017c031007601cc290802f29ee03640f68b3d03160ee40e49555155d00ee01894f7007614840be81c5174900ee01894f7038a062a018c021003e1af425780d903da1da4154892113261d3c1838225148e14f429881a2803f008400f816f006200840c881cd034900c6018801f0076016c66b865d1669016e14d849b01b20084258885b10ba43543d587390c92016c03b826503922ab41ae81b9012e01842058cb280ef036401081c914e60d740dc809700c2102c597405b893612c442d90d510b2434402d82650251016e0608afa807700c401d8cd70c8207145d3403b89360364258885d0f5612ac26682ac8063008400f816f01b207b466d844d02c233a407683b9175e072455781c52aaa2cf200fc021023a007ca7b84b710b643540189245199203040b08ba5038a01ca018ccd119b600ec0b08162803f03643b482a9003e22dc07980de805f01cc2908ce88043036401780210e520aa49ab816b00f21cac02d82930de600c45ba83e300d20c542a78d75083e02ac5f682c312ba1b4403e81e9124500c6017802101b201e402d829305522734395872900d20c5405580a108860eac01884af229a01dc900403188861cac5ef92f3192a00c40ab40a180b60a4c1d492c680b700bc01080d900f20aa43959357012e05ac67383b900b62cec3e38bad286e03dc050809319b1028625783cf12461b1c337892d0c8e110c3308c6481271134475835c80f30364010816b005e01e414980931ac6125c6dc409380f20a4c017802103da036404983e300d24b1c18a8801015620ec2b18d55011e322a049c2b12a92200441d856307562f5203cc02f004207b406c82a926ae025c0b594db199e339c04c8915024e00ec42e8c6519b21eac9f1808e80ef0db417840118b2a17142db86190bae004202dc6f301b100be06d8293005e008415480d926ae028404b872b0866024c22e83e30eb60ac40bb83150cc21ff44c580ab0f56016ca1b80250062146202dc1ed00420aa406c93570de600f405080970e5610cc049872903ae03a4257914d06da0dbc178802500f224b403b83fd063a016c016857902d243ac13140e981020ee45ee40db8042036401782a926ae028404b872b0866024c254845d03da198406d80e9058a50dc0128105095e0e0449182e30cde507c87581810912098c20f886918b1041606c8cd718be0ee401884bb01560cca074c0a1012e0aa439584330e52037c25783cf229a0db41b782f1004a24b41fe87c3252a18d4082895d122643ac17a875481bf335c0768ba681b711741ae80b50f4e1eac868883f10ba4b1425890a508ea0e74210402f805e0a4c0f680d900420aa49ab809702d611741f1875b05620c5433087f91316005c05590d1092e034c06d808f0a31036e24b918d07722f4a069c3b91aa500be01082a901b24d5c04b845d02d607b404c885d0f56035c055866101a600bc06d80e9011e31740d4841f0cb21e4417440998ac6037c25d408f85524d5c04c808f03d2455449185c5072503a604b845d0cc20364010816b055204140748ccd02521ebc2b140e988ba) (ReplayFast.packedGroup 6 0x100c09e8016803700046bc895f1af9004e0078293258e1fe486680690026007c0008363001e0a4c96387f9219a004c9268691285a175c400883b0ac60044a1b831501560f8c25582c10d6a22ac00d81b50046110c104929f225e0ce41ca8391004a144404a864f01ba44f2011c293258e200441d87f9027e12ea00dd4511aa5004e009800f05264b1c400883b0ac61fec3f087d3062a02ac03483e300020d8c2558011191e3564362889115b6071401d8b611ad60c2c10e8595012e06c43e14013801e0a4c96387f9219a01a4009801b003f514420f401b801e0a4c009942d0bae0044002831501560ac496388011076158c00087790ff24334926869106c61c8c16081c528c209a4a62903f1f9a008c788818702a9004e000800f05264b1c400883b0ac6359c4af8d68801f00440e6801305361f2c290872f00020d8c015801b08b6007c017800f01162cba017c1c50021007e00985210536333401784e88037004c29087cb053600ac24d872f00020d8c00884b70112216442d90d1219a435439c8649005e05fc0c0801f0036071406a879b0c1d006e00087770956071401883cf08ca50ec00d86c50e2a101412d80bf061210f2018c0ff1669007e009849b04f2007a017c0130a420044666859f038a2cca015c01119ce333c01880890b3e2342009c011039a00bc009802b003e00d467485f918cd00d60008363003e0014154821d012e00d40208037230216540c0801f057e00f422d88bb196500f600f84bb0cc22164949841e806f000410e877904c600c494a83fd208100d6000836318be150c33088c108b619d40bf8cae805f004c00f8001006a2454059802e806b000462e8497023d004e015801f00020d8c0088013006a071401b8ce9001e32dc086845b07a100dea1b82a908661cac10e8675230203dc2ca85b702be43ac0168037057e03e201bc46512260c74920403580a200041b180110ef200c40198ce919da336c020810d1282556a019d437044206840b392951f72087428d813b0c92100c1fe80f70086005a018c00106c6117422d94cf008232d200bd0671e3a20247a58065006a01740974013802200140008363038a004c22a8ccd03920ee40814013802200040e2801f002600dca9a8098802700041b1801f057e00140088497002604c40188b39155a1dc400b4031a66a007a015c01f00223f3c01581c5274a09e4632849700663172015c02b003e004401881c5006700041b188110066003c08640338cea05fc0c0403180560f5c00f8fcf089a1044002805100020d8c00881a10ef205cc94a8fb9262a059c154803d0c92146c09d943726ae03dc1ff840300863c747f2880920ce00d428282f88057007c000802b016a00be01b91e48057007c24b8278803f007c010c1cd0021007e00f80010319007e002800106c600440e28147167e005e0a59554802b065400a401181b2005c0108011005e128c01580310082007c3ad842f0075007e1e7802b0f960a6c24d8bad1742119422d8089096e165400f88588063005c0108011005e126c15f8a4f005601cc5d3402f89360afc527802b0a421f2c14d80d9179e2f542558ba5007601a43628b928023005c0108011005603640178031008200cc149875b0ff22004a1690d1107600fc0ca8bbd0136157201fc00100a6116c0c184ba80670364017803100822ebc5d081950306116c1e88baa806300ac06c800117c22e9c0ca829300aa50b2017c02b02c20f8c0a1881080230afc015803301b200bc0088497009a2f3c00a8ba512222f4a008c2bf005e00cc06c803100222f5c00a933517a500460178031005600cc06c80010ac6168c42c8011010e434400a8128806300ac5e785a3174d00be0158a4f07c6125c5d240218002005c015802117ea14845ec849b01b205645d880f1111e2f8c22d8041177d008600b8001005603645d883e30eb62f8c400883b0ac62f640ca8041030615745df4017818e005a00fd2372665005e00b8021003e058424d803301b200040178031188a010408d8c2080630aec14d92f0805f03640008cdd00820522010c0c7004100562df86e70552236c10e93fb002a00fc956887f01ea03342794021857600cc06c8001002e058400f8021032a18ac62b402199e233742df86e7043a04ac186915a803f0aec0198001003e11f40848c3a803f0aec000810919a5005e0198001002e000467585e302f20ee40ba401788fa0eac629401180562ebc2908ba48003001400081cd003e00ac00b80110002058400f802103a6478c0858c4300d202446004021802e0abc000816101b2007c010849b052e1d7c0348c4117fe12ac257895d0f921b44310808102360e4c1ca94d5183a0bfc246836f0886244c21d4021802e0044000801f0a9e074c58d4017802200040b0801f1826302c24d81df08ba11546088291181100460c78001800a007c01080d9002200bc628829709360ac45278017187e313c00089e91869008600f802f004207148f18011056227341dc898b0062290c00f91e301b2310c000880d092e30e2018c1c118a900be06c8021003e00bc00881c5162e0a5445b8c4f05624e2418a8069131630fc055841f076a12bc368808f12d2306a017c02101b2071445b8011003e0ac40178b19052a1b6c32283b9101a1fe43ff8bff092e43444438c37264a0234620402f8fe6)))) (q (q (ReplayFast.packedGroup 6 0x9c0f082c310ae4e840cb92f70021009e7718f1b00523d1c032818506ea01c43d187c1000e07b40e781c5242240fc05c80270f16041a022c1c503a6073c082805d1d1e3bdc0e281d32462000400381cf030a01640228f2f01723cea022cf3f066e011401481ed01a21ef490b40d1829a054c7998f4d24220c447eb40b9800e073c5ca80a480bb074c0e2807700b201741ce8ed880ef07140e981cf020901761ce81c503a6000402c82072462001c0e7939126be12ac02e921101a205ec42b405d9e2a00a41ba818500ca01c43cf879503a60714803805d0336492c43883772105017678a923107260e5491f836d0652180c90c853102a2420a02cd2e70a76180c2c784ab0729014e003829f0016074c0e781c5030a42847908f511dea0414032802906ea019c9ab807104721e741ce9087232a016480e8fb100ba02e4035810b00c10006003829f0016074c0e781c5000218143bb81251ea23bd4029810526ae017480e919509a901760a6904d04163fca029c06b00ee0184029838900b90416005806301e7041400580f302410416158829705921fe43fd90d121aa04144a4810b00a1018e03580930136006c0318042825304a421a85e90669005e14b8016825310d4094834306563b52094cecb066e4152093c2b10576010a031c063013103ce079875301ed04963bb80010c0a428202fc05f0039048600580f4823f0964003411b8c1603ec2e883b7213d012e0058088808b01140258f3e82333c7c39a41178222113a087c04302460382086c2b1087104268c680f6820b46340234103a31a010a000c00128cd001e00080068017000400540ff80024dd207dc00126c903e60008b0281ef00045f440f58002360a079c0011a8103c60008d3e81df00046a840ed80022e5a074c00118f503960008c6c81c3000463040df8002327a06ec0011a05036e0008d2881b3000464340d58002332a069c00117a103360008d5c819300046af40c18002358205ec00116c502d60008d0c8163000466a40a7800235b2050c0011ae1026e00089a28133000465f4095800232c2049c00119bd023e0008ce0811b0004625408b80022c9a044c00116e1021e0008b4c80ff000459b407d80022d6203cc00116dd01de0008a8880eb000453c407380022a7a035c001155501860008aea80bb0004576405b80022b4a02ac001158d014e0008ae680a300045e2404d80022f6a023c00117c9010e0008ba8808300045f3403f8002356a01ec0011b0100ee0008d1a806f0004672403580023612019c0011b1100c60008bea805f00045b9402b80023472012c0011a31008e0008bb8804300045a2401f8d9a4eca00dc00119c5005e1dd886a802b00048fa8b72802700045cb854f164d004691b8762801f00040358ba8800b127c9104001802200041b18005001e004c00a8017089a117422d801b0042008c24d8025038e059400f402580020d8c002800f002a005c226845b0022004c22e801b0042008c24d82b3005e007c9108c3f0082306a011cc430082307a010c1c5032a007c01080410a2e306a010cc1703f2310200fcb1300822c3200dcc450082308200bc0210026007c00b800f000a008c00d849b0a2e3142011c02f003e005c009800f000a2c5c2528b1a803f0014000800f0026005c5cf8c56802f00041b18017002a06540088005001e004c00f82952902008c28b8bfc804700041b19437043a03dc04b82a90e560654028803302721de48c085b702be50b446a83f8803f00041b1821d012e0714028801f122e2c2200fc195038a2c5c15982a9000200cc3bc80c92301005e00a801100020d8c0ca81c50026003c0028051163a1b6c32287f91806434401990c32a5e1de4055802318890056009800f000a0004008801508aa30ec00b8025266a30d40e381651621005e0078005002a11540008363187624a400988db003e005a012c497093630e200ac011039a00440e28013001e001400a80170036125c00fc5171869006e009829529e9005e00881c50026003c0028b11014e2c5a00ac0010982048461d4013801e001400083630036005c00780050026304c24d8011002a12da00dc00f000a004c60980111812158c00ac85b21aa07145858265039a303a009c00f000a00041b18013092e302400a8017889a116c605804118090056002800f00020d8c0098497181206546078011182a005433a817f180a0efc1e8401580020d8c0ca80510ef200cc01b4013800a003c0008363182a09e46058015021d003e00881cd001e0a4c96387f9219a0c54055806900020d8c0088013002e009400d8023003d006e009800106c6003c14992c70ff2433400b924d0d2250b42eb8011286e0c540558069000a1de400d801e804b003c14992c70ff2433400b8069003e00041b1800f05264b1c3fc90cd002e4934348942d0bae004c0089437062a02ac1f186b501ee087427294511aed006ea3086b504d203dc08b40178026003c14992c7100220ec18a80ab00d20f8c00083630022005c00d80410046329c48f871e8047119402086c52482480489788ab261648da00dc00106c635e41dc82d30976126c221845b1afe345433a8568802f00041b180130022003c14982b1286e4b1c400883b062a02c403483e300a206843bc801b0082549444784bb0312059c10e92951f72146c07b864907fa) (ReplayFast.packedGroup 6 0x106a00ac02b093e001c0009391014a011c04f8033002a01fc021859f03921cec03588ad287e4344866808f231e48ec070803702821f9200ac49f0562005414084388067011c019873b0b3e042c03f4015893e0ac496394e124421fe403c80f9219a191400a8113011500ce45c8803115a43440d09153020500ae005802b0392019c06480d302160352015c00100ce01f400580c9006600d42cf805b005603342aa80d50562504c3ff88870c3a18541cf851c8067019c000807d0016032414e81cd01aa034c15892f101a900b602388bf118e43544019259059601fa015c02b000e00049af80090016032406a80c1008e0acc16587f921a243348c792a12892036434880ab04b245fc08580d28057001c005800126be0324023802a804b049c03f80f90116009405e402b81aa4e240774029a7120132012c0bb272e2282011c3c5016100863eb8081019500760f080248027011c15890f7002d00460e4801e8013001c257800904ba0964008876d015a00f402785d703a6011c00980e100d6010c03f80b300bd004e09382c90ff243448c780128023002412c825d0022500c01a82b10016007c14b82cd003a488400087f921a2463c045401d852e127c18a80b301b1005e01a894901f6210406d4011801200d412c80e101660adc12e806b2806035400880a5012e0fc48c7844308ae1ed401087d9002e0b14021810f0bc602040d7401780124f4c25786bd0e5245043b391ef0e1e16441b3943905f90046005801b006a12bc35e809900221d9c2eb8001008e0e62008c00b0012097416280628013005c008801d0012029407940178022007401a800900164f4c25786bd007207fc00080210046175c10293af002e007e0198060802f005c00f80a5010d007e00b801f014a036a00fc49f076e02da008c01d006a002c25786bd0036004401c81ff0002008401185d700fe011c1db80d50b3e127c86b401d80121db4027914100da4e72008c0430012002c15d82a1014a026403181cf0016006c390807f008e49640b688ad10e64e3c04140098012119c02480350072002c02b802901c202cc0218127010200743da87d910da014a004c00903fe06ec0048001095e007c0ff80590eda0b143f281c9036e002c015801104023aa40358073107a01d2015c03500420edc02e402388ca0194037400980b21db401584af0d7a1ca4a0184ab008a00249e9890706da008c18e802d12e2044401d4023a45a1c34381951b00f6008a004c02b0146500c02c876d001612bc35e8767246248fc1c9800100110116255872904720dbc483402b80b21db435e802b00de1fd40108035076e002c00085d101f6417c84883491dbd00ae02c876d006a00841db84af0d7a1c3403287f5005644e40224065a4020f3c4a6405980b2450413d8283251a013c9e986bd00ca1c5c8e7806880db137c061406990c60082032c02100161c1c29880af29f6492c016858f0be200d42be91c527fa046a02cc04f0042002c35e80490e3a1c6401a8531239e19ec19385892272000424090c1023500ee00081d68057016494c8eb5066e407a012c2592a71008e1b0812900430254005803b052e0194158806d00d200ac005803b052e00840d392f10045008601080dd079e01a4015806d0da212bc4ae87c900161dec29c8465017e224a010c06d00d200ac158800b0076127c0128091006a4884010402585625384012402180020082036c0e500160dc401d406980d201b4005803b018e008c14b948101ca1b1418a80ab1272001a036c00b0076009400382b329c24d7c06e406980d2002c01d4069852e01969c480b48033040432d85a50031011e14b829d00fd00f600580df003600f401fc0f70002153c044403d80d20a540e2804a806b024c01a803d0ff100d60908035131100f601a855b083d00d6003809300ca00f40908297006a4e240534035801600fc02b8035022a031c0234065801601b202bc2a103c20b0c75687c90da225742cb877b049e14f4032859100ae051433d8117042d00fe090811f007e00f2036c0f5007f024c15894e1007e019e9af800680cb06fc2cb4033803603d415882d10c8a14743fc87fb0ffa037c04090d1219a1f4c3f087ab01ee54bc073923b014202ac01986d1039624e429c808d01920274415803b038a119c0448481253e11ec2ca839501f501762e880fb20750166810902b06623ae2029c00100fd01167be8eb9019e40da008c57d25ca142c1c940018022175c00581d300021dec02c81c5004e01142f18081108e024a022c5e3083d009e0138042800300442eb8001000e0a7c00581d3039e0714082935726be025c0228053008603dc020842901a5014e2f180810a3a024a022c311009e049c07f80e70f6643443d587f901d6035a008c007053e002c0e981cf038a00443bd804500b2014c78c8f45207a3b84036870f020a4234849837526ae0d4410583c904210166000800703a6073c0e288570ae6065c91b810480a7073c0228011000e0a7c0e981c5020a019c005877b26ae08e4029919500ae01741ce8f9900b240c202ecf391e4e01664b780fe80a700a4021806b01c202044b340458016074c008877b0002001c0e781c50eb2038c014804300d60384081808107b100a616887f921a2002c8c6802781ee0dc407640118002001c14f81d3038a014c918804500ee)) (q (ReplayFast.packedGroup 4 0x25c93c92a10bce17b4948863d01090016007802b07ae002c0008015000a0aec009801f28261fec86a80170c8a037a00fc00b01f6006c14e80e1093e1cec2ad88ac80270054002800f03aa00f4009809901c201ac92c80211159004e01e829d02da0aec1c688a100aa03a43fc81230fae002604081aa800b0054007802b000a073401e80430562014424f84c6800b0054015800b006a00240e480f700860ac40024009801600ac000800f01f61744009801b003a127c00a829d0e7622b486680e1006a0f5c059801f0012516401b401f823a03147c18faf0e223e8200ec06b006a0f5c047877b0ca6155485c94432159004e000800f001600ac00f83d70016004a00ac00f00560f5c005800100fe012c00a80f9039a004a00ac00100fe0ac4025800f010e00ac0d094e100f200b400a8009213a00ba00ac04b00fe0a5c012400d806a127c14e800d0e75003e000800b001e022400d8295258e1fe486881090023002c0e68010801f003c3dc8015006a00740e68102801f00740008015006a011c0e6802b093e1c8445c90190e76023c2ca84ab072a040c00783690f62002401187f0803b0004003802b002a00d40ea81cd0216011c24f800b00860a8425582b1021a00a416894e10b2a1fe40208393246e0e540049151004e0da4018801d08ce) (q (ReplayFast.packedGroup 3 0x2400180050562043447085a901e100160e6800f0056127c0048003000a001c0548159052a04342d492f100a10026001800f005600040258087093e002401a81cd021603e2004c04b0b3a0432001c00100fe002c00d8001001e002c00480fb0056127c14e873b116a1f542e88007000a0784006804303920b04150801d0d6209641068002801b0004007800b001203ec006802a8013001c002800f0056002c00081d5039a006c04c807f00d6010c390849f008e16a492c816d115a22cc4398019219a1f5c41b80fd05420aec0418013011e194c22c8119029e0022009c09b03c2088437082590152085c10a80370c92) (ReplayFast.packedGroup 1 0x80110006002c01f80018016000c015800f0002001407d849f02190016007802b093e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35814 : (runProg 6 (evenMask 217) (s35814,get4 s35814 0) p35814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h39 h64 h72 h76 h78 h80 h88 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7583 u28 28),(R u1 Z3 1)⟩,⟨Z1341,Z4615,Z1341,Z1341⟩,⟨Z2180,Z5596,Z2180,Z2180⟩,⟨Z2835,Z6412,Z2835,Z2835⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3823,Z7785,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1488 93),Z5328,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z5678,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,(R (R Z6717 u68 68) u70 70),Z2990,Z2990⟩⟩,⟨⟨Z896,(R Z4351 u112 112),Z896,Z896⟩,⟨Z1752,Z5425,Z1752,Z1752⟩,⟨(R u49 Z2530 49),Z5768,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3089,(R Z6927 u70 70),Z3089,Z3089⟩⟩,⟨⟨(R u93 Z1088 93),Z4500,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,Z5514,Z1943,Z1943⟩,⟨Z2679,(R Z5863 u112 112),Z2679,Z2679⟩,⟨Z3319,(R Z7347 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R (R Z7689 u28 28) u104 104),(R u65 Z31 65)⟩,⟨Z1360,Z4672,Z1360,Z1360⟩,⟨(R Z2211 u47 47),Z5616,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2868,(R Z6520 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z492 78),Z3860,(R (R Z7814 u64 64) u104 104),(R u78 Z492 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5361,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2337 45),(R Z5701 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3011,(R Z6800 u68 68),Z3011,Z3011⟩⟩,⟨⟨Z936,(R Z4380 u96 96),Z936,Z936⟩,⟨(R Z1813 u103 103),Z5445,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),Z5785,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7033 u64 64) u70 70),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1148,(R Z4532 u96 96),Z1148,Z1148⟩,⟨(R u39 Z1990 39),(R Z5532 u96 96),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2750,(R Z6008 u68 68),Z2750,Z2750⟩,⟨Z3375,Z7378,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R (R Z7717 u28 28) u64 64),(R u65 Z71 65)⟩,⟨Z1400,(R Z4695 u112 112),Z1400,Z1400⟩,⟨Z2241,Z5640,Z2241,Z2241⟩,⟨(R u113 Z2927 113),(R Z6572 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3883,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1590 93),Z5381,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),(R Z5721 u96 96),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3033,(R (R Z6836 u28 28) u68 68),Z3033,Z3033⟩⟩,⟨⟨Z983,Z4415,Z983,Z983⟩,⟨Z1830,Z5464,Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R Z5809 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3198,(R (R Z7145 u71 71) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z1200 u71 71),(R Z4550 u96 96),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R Z2056 u8 8),Z5552,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2775,(R Z6120 u71 71),Z2775,Z2775⟩,⟨Z3495,(R Z7513 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3762,(R (R Z7747 u64 64) u104 104),(R u12 Z161 12)⟩,⟨(R Z1461 u96 96),Z4720,(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨Z2263,(R (R Z5658 u96 96) u112 112),Z2263,Z2263⟩,⟨Z2967,Z6648,Z2967,Z2967⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4304,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5405,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z5744 u96 96) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3052,(R (R Z6859 u68 68) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u88 Z1026 88),Z4459,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5493,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2652,(R Z5846 u112 112),Z2652,Z2652⟩,⟨Z3259,(R Z7257 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u93 Z1281 93),Z4587,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,Z5575,Z2152,Z2152⟩,⟨Z2796,(R Z6232 u64 64),Z2796,Z2796⟩,⟨Z3564,(R (R Z7545 u64 64) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7607 u104 104),(R u65 Z19 65)⟩,⟨Z1346,Z4651,Z1346,Z1346⟩,⟨Z2185,(R Z5601 u96 96),Z2185,Z2185⟩,⟨(R Z2839 u103 103),Z6428,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R Z7797 u104 104),(R u1 Z415 1)⟩,⟨(R u93 Z1493 93),(R Z5335 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z5689,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2995,(R (R (R Z6737 u28 28) u68 68) u71 71),Z2995,Z2995⟩⟩,⟨⟨Z906,Z4362,Z906,Z906⟩,⟨Z1760,Z5431,Z1760,Z1760⟩,⟨(R u113 Z2550 113),Z5772,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3093,(R (R Z6960 u28 28) u70 70),Z3093,Z3093⟩⟩,⟨⟨Z1114,Z4508,Z1114,Z1114⟩,⟨Z1948,Z5518,Z1948,Z1948⟩,⟨(R u113 Z2708 113),(R Z5868 u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3327,(R Z7351 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R (R Z7696 u28 28) u64 64),(R u1 Z36 1)⟩,⟨Z1378,Z4678,Z1378,Z1378⟩,⟨Z2222,Z5621,Z2222,Z2222⟩,⟨(R u88 Z2875 88),Z6535,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z509 u76 76),Z3866,(R Z7829 u64 64),(R Z509 u76 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5367 u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2363 109),Z5705,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3020,(R (R Z6807 u28 28) u68 68),Z3020,Z3020⟩⟩,⟨⟨Z957,Z4398,Z957,Z957⟩,⟨Z1818,Z5451,Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R Z5797 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7084 u28 28) u71 71),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1167,(R (R Z4536 u96 96) u112 112),Z1167,Z1167⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z5537 u96 96) u112 112),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2754,(R Z6024 u68 68),Z2754,Z2754⟩,⟨Z3433,Z7388,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R Z7725 u28 28),(R u1 Z91 1)⟩,⟨Z1406,(R Z4701 u112 112),Z1406,Z1406⟩,⟨(R u12 Z2246 12),(R Z5644 u112 112),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2946,Z6588,Z2946,Z2946⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z3930 u96 96),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5386,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2499 49),(R Z5732 u96 96),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3038,(R Z6841 u68 68),Z3038,Z3038⟩⟩,⟨⟨Z988,(R Z4428 u96 96),Z988,Z988⟩,⟨Z1834,Z5474,Z1834,Z1834⟩,⟨Z2633,Z5813,Z2633,Z2633⟩,⟨Z3208,(R Z7154 u71 71),Z3208,Z3208⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4556,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u45 Z2095 45),Z5556,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2780,(R (R Z6140 u71 71) u104 104),Z2780,Z2780⟩,⟨Z3503,(R Z7517 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u71 71) u77 77),Z3767,(R Z7758 u64 64),(R (R (R Z244 u70 70) u71 71) u77 77)⟩,⟨(R (R Z1465 u76 76) u96 96),Z4728,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨Z2282,(R Z5662 u96 96),Z2282,Z2282⟩,⟨Z2973,Z6668,Z2973,Z2973⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4320,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1723,(R Z5409 u112 112),Z1723,Z1723⟩,⟨(R u113 Z2518 113),(R Z5748 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3066,(R Z6869 u68 68),Z3066,Z3066⟩⟩,⟨⟨(R Z1039 u68 68),Z4468,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨Z2662,Z5851,Z2662,Z2662⟩,⟨Z3291,(R Z7309 u28 28),Z3291,Z3291⟩⟩,⟨⟨(R u93 Z1293 93),Z4596,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R Z5579 u112 112),Z2159,Z2159⟩,⟨(R u39 Z2803 39),(R Z6292 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩,⟨Z3574,(R Z7556 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7615,(R u65 Z23 65)⟩,⟨Z1350,Z4658,Z1350,Z1350⟩,⟨Z2189,(R Z5605 u96 96),Z2189,Z2189⟩,⟨Z2846,Z6444,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z441 65),Z3848,(R Z7803 u104 104),(R u65 Z441 65)⟩,⟨Z1500,Z5343,Z1500,Z1500⟩,⟨(R u109 Z2325 109),(R Z5693 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,(R (R Z6768 u28 28) u68 68),Z2999,Z2999⟩⟩,⟨⟨Z924,Z4367,Z924,Z924⟩,⟨Z1765,Z5436,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z5776,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3097,(R (R (R Z6991 u28 28) u64 64) u70 70),Z3097,Z3097⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4516 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5523,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2720 113),(R Z5968 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3339,Z7356,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R Z7701 u28 28),(R u1 Z40 1)⟩,⟨Z1386,Z4684,Z1386,Z1386⟩,⟨Z2230,Z5632,Z2230,Z2230⟩,⟨(R u88 Z2884 88),Z6548,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3875,(R Z7839 u64 64),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5372 u96 96),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R Z5712 u96 96) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3024,(R Z6816 u68 68),Z3024,Z3024⟩⟩,⟨⟨Z967,(R Z4404 u112 112),Z967,Z967⟩,⟨Z1822,(R Z5455 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z5801,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3175,(R Z7103 u71 71),Z3175,Z3175⟩⟩,⟨⟨(R Z1172 u24 24),(R Z4540 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2032 39),(R Z5541 u96 96),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2759,(R (R Z6060 u28 28) u70 70),Z2759,Z2759⟩,⟨Z3462,(R Z7394 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R Z7733 u104 104),(R u1 Z102 1)⟩,⟨Z1410,(R Z4707 u112 112),Z1410,Z1410⟩,⟨(R u12 Z2252 12),Z5648,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2953,(R Z6604 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z580 12),(R Z4272 u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5397,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R Z5736 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3044,(R (R Z6848 u68 68) u104 104),Z3044,Z3044⟩⟩,⟨⟨Z999,Z4436,Z999,Z999⟩,⟨Z1838,Z5478,Z1838,Z1838⟩,⟨Z2644,(R Z5838 u112 112),Z2644,Z2644⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7169 u64 64) u71 71),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u88 Z1240 88),(R Z4571 u112 112),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z2115 109),(R Z5567 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2784,(R Z6164 u71 71),Z2784,Z2784⟩,⟨Z3527,(R Z7531 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3793,(R Z7770 u104 104),(R Z270 u8 8)⟩,⟨(R u29 Z1473 29),Z5314,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5669,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2979,Z6684,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4331,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1733,Z5413,Z1733,Z1733⟩,⟨Z2522,(R Z5752 u96 96),Z2522,Z2522⟩,⟨Z3080,(R Z6876 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u29 Z1051 29),Z4476,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1917 109),(R Z5501 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2671,(R Z5855 u112 112),Z2671,Z2671⟩,⟨(R Z3311 u112 112),(R Z7319 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z1325,(R Z4602 u112 112),Z1325,Z1325⟩,⟨Z2165,Z5584,Z2165,Z2165⟩,⟨Z2815,(R Z6372 u104 104),Z2815,Z2815⟩,⟨Z3591,(R Z7560 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,Z7625,(R u65 Z27 65)⟩,⟨Z1356,Z4664,Z1356,Z1356⟩,⟨Z2199,(R Z5612 u112 112),Z2199,Z2199⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6504 u28 28) u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z462 12),Z3855,(R Z7808 u104 104),(R u12 Z462 12)⟩,⟨(R u29 Z1505 29),Z5353,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z5697,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3004,(R (R Z6795 u28 28) u68 68),Z3004,Z3004⟩⟩,⟨⟨Z931,Z4374,Z931,Z931⟩,⟨Z1800,Z5440,Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R Z5780 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3101,(R (R Z7012 u70 70) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u88 Z1132 88),(R Z4527 u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5528,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2742,(R Z5992 u68 68),Z2742,Z2742⟩,⟨Z3357,Z7366,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R (R Z7706 u28 28) u104 104),(R u1 Z44 1)⟩,⟨Z1392,Z4690,Z1392,Z1392⟩,⟨Z2237,Z5636,Z2237,Z2237⟩,⟨(R u49 Z2901 49),Z6564,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3879,(R Z7847 u64 64),(R u15 Z524 15)⟩,⟨(R u29 Z1566 29),(R Z5377 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z5716 u96 96),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3029,(R (R (R Z6831 u28 28) u68 68) u104 104),Z3029,Z3029⟩⟩,⟨⟨Z979,Z4409,Z979,Z979⟩,⟨Z1826,(R Z5460 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2612 113),Z5805,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3181 u64 64),(R (R Z7124 u28 28) u71 71),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u88 Z1179 88),(R Z4545 u96 96),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u39 Z2038 39),(R Z5546 u112 112),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2769,(R Z6084 u70 70),Z2769,Z2769⟩,⟨Z3467,Z7496,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7740 u64 64),(R u65 Z129 65)⟩,⟨Z1443,Z4715,Z1443,Z1443⟩,⟨(R u12 Z2258 12),(R Z5653 u96 96),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2962,(R Z6620 u104 104),Z2962,Z2962⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4280,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5401,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5740 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3048,(R (R Z6855 u64 64) u68 68),Z3048,Z3048⟩⟩,⟨⟨(R u88 Z1016 88),Z4448,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1852,(R Z5489 u112 112),Z1852,Z1852⟩,⟨Z2648,Z5842,Z2648,Z2648⟩,⟨Z3245,(R (R Z7240 u28 28) u104 104),Z3245,Z3245⟩⟩,⟨⟨Z1254,Z4579,Z1254,Z1254⟩,⟨Z2145,Z5571,Z2145,Z2145⟩,⟨(R u39 Z2790 39),Z6212,(R u39 Z2790 39),(R u39 Z2790 39)⟩,⟨Z3540,(R Z7541 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z3800,Z7776,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5322 u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2300 45),Z5674,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2986,(R Z6699 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4346,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z5419,Z1737,Z1737⟩,⟨(R u49 Z2526 49),Z5757,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3085,(R Z6903 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4495 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,Z5509,Z1936,Z1936⟩,⟨Z2675,Z5859,Z2675,Z2675⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7343 u28 28),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R Z1330 u28 28),Z4607,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2176,Z5589,Z2176,Z2176⟩,⟨Z2822,Z6392,Z2822,Z2822⟩,⟨Z3614,(R Z7578 u28 28),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z7585 u28 28),(R u1 Z6 1)⟩,⟨Z1343,Z4616,Z1343,Z1343⟩,⟨Z2182,Z5597,Z2182,Z2182⟩,⟨(R Z2836 u103 103),Z6416,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z406,Z3826,(R Z7786 u64 64),Z406⟩,⟨(R u93 Z1489 93),(R Z5329 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z5679,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,(R (R (R Z6720 u28 28) u68 68) u70 70),Z2991,Z2991⟩⟩,⟨⟨Z897,(R Z4352 u112 112),Z897,Z897⟩,⟨Z1753,(R Z5426 u112 112),Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R Z5769 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3090,(R Z6946 u70 70),Z3090,Z3090⟩⟩,⟨⟨Z1091,Z4503,Z1091,Z1091⟩,⟨Z1944,Z5515,Z1944,Z1944⟩,⟨Z2680,(R Z5864 u112 112),Z2680,Z2680⟩,⟨Z3320,(R Z7348 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R Z7690 u28 28),(R u65 Z32 65)⟩,⟨Z1374,(R Z4674 u112 112),Z1374,Z1374⟩,⟨(R Z2212 u47 47),Z5618,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u88 Z2870 88),(R Z6524 u28 28),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u78 Z502 78),Z3861,(R Z7822 u64 64),(R u78 Z502 78)⟩,⟨(R u93 Z1533 93),Z5362,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),Z5702,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3012,(R Z6801 u68 68),Z3012,Z3012⟩⟩,⟨⟨Z941,Z4386,Z941,Z941⟩,⟨(R Z1814 u103 103),Z5447,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),Z5787,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7057 u28 28) u71 71),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1160,(R (R Z4533 u96 96) u112 112),Z1160,Z1160⟩,⟨(R u39 Z1993 39),(R Z5533 u96 96),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2751,(R Z6012 u68 68),Z2751,Z2751⟩,⟨Z3378,(R Z7382 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7718 u28 28),Z88⟩,⟨Z1401,(R Z4696 u112 112),Z1401,Z1401⟩,⟨Z2242,Z5641,Z2242,Z2242⟩,⟨(R u113 Z2928 113),Z6576,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3884,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1592 93),Z5383,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2494 49),(R Z5722 u96 96),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3034,(R (R (R Z6838 u28 28) u64 64) u68 68),Z3034,Z3034⟩⟩,⟨⟨Z984,Z4416,Z984,Z984⟩,⟨Z1831,Z5467,Z1831,Z1831⟩,⟨(R u113 Z2617 113),(R Z5810 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3205,(R (R Z7147 u71 71) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u88 Z1228 88),(R Z4551 u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2083,Z5553,Z2083,Z2083⟩,⟨Z2776,(R (R Z6128 u28 28) u71 71),Z2776,Z2776⟩,⟨Z3498,(R (R Z7514 u28 28) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3763,Z7748,(R Z164 u8 8)⟩,⟨(R (R Z1462 u76 76) u96 96),Z4723,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨Z2270,(R Z5659 u96 96),Z2270,Z2270⟩,⟨Z2969,(R Z6652 u64 64),Z2969,Z2969⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4306,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5406,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z5745 u96 96) u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3054,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3054,Z3054⟩⟩,⟨⟨(R u88 Z1028 88),Z4463,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1868 u68 68),(R Z5494 u112 112),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2653,Z5847,Z2653,Z2653⟩,⟨Z3260,Z7284,Z3260,Z3260⟩⟩,⟨⟨(R u93 Z1286 93),Z4588,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5576,Z2156,Z2156⟩,⟨(R u39 Z2797 39),(R Z6251 u28 28),(R u39 Z2797 39),(R u39 Z2797 39)⟩,⟨Z3566,Z7546,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7609 u104 104),(R u65 Z20 65)⟩,⟨Z1347,Z4652,Z1347,Z1347⟩,⟨Z2186,(R Z5602 u96 96),Z2186,Z2186⟩,⟨Z2840,Z6432,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z421 1),Z3842,(R Z7798 u104 104),(R u1 Z421 1)⟩,⟨(R u93 Z1495 93),Z5337,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z5690,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2996,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2996,Z2996⟩⟩,⟨⟨Z907,Z4363,Z907,Z907⟩,⟨Z1761,(R Z5432 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2551 113),Z5773,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3094,(R (R Z6985 u28 28) u70 70),Z3094,Z3094⟩⟩,⟨⟨(R Z1116 u24 24),Z4510,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1956,Z5519,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z5869,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3331,(R (R Z7352 u28 28) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R (R Z7697 u28 28) u104 104),(R u1 Z37 1)⟩,⟨Z1380,Z4679,Z1380,Z1380⟩,⟨Z2223,Z5622,Z2223,Z2223⟩,⟨Z2877,Z6536,Z2877,Z2877⟩⟩,⟨⟨Z512,Z3868,Z7835,Z512⟩,⟨Z1553,(R (R Z5368 u96 96) u112 112),Z1553,Z1553⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5708 u96 96),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3021,(R Z6808 u68 68),Z3021,Z3021⟩⟩,⟨⟨Z959,(R Z4401 u112 112),Z959,Z959⟩,⟨Z1819,Z5452,Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z5798,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7087 u71 71) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1169 u24 24),(R Z4537 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z5538 u96 96),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2755,(R (R Z6028 u64 64) u68 68),Z2755,Z2755⟩,⟨Z3434,Z7389,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,(R (R Z7726 u28 28) u64 64),(R u1 Z92 1)⟩,⟨Z1407,(R Z4702 u112 112),Z1407,Z1407⟩,⟨Z2248,(R Z5645 u112 112),Z2248,Z2248⟩,⟨Z2947,Z6592,Z2947,Z2947⟩⟩,⟨⟨(R u12 Z567 12),Z4254,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5387,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2500 49),(R (R Z5733 u96 96) u112 112),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3041,(R Z6842 u68 68),Z3041,Z3041⟩⟩,⟨⟨Z989,Z4431,Z989,Z989⟩,⟨Z1835,Z5475,Z1835,Z1835⟩,⟨Z2635,Z5814,Z2635,Z2635⟩,⟨Z3209,(R (R Z7157 u64 64) u71 71),Z3209,Z3209⟩⟩,⟨⟨(R u88 Z1234 88),Z4563,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u45 Z2096 45),Z5557,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2781,(R Z6148 u71 71),Z2781,Z2781⟩,⟨Z3505,(R Z7519 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z266,Z3771,Z7761,Z266⟩,⟨(R u29 Z1468 29),Z4731,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2290 u76 76) u112 112),Z5666,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z2975,(R Z6672 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4322,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1729,(R Z5410 u112 112),Z1729,Z1729⟩,⟨(R u113 Z2519 113),(R Z5749 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6871 u68 68),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1042,(R Z4470 u96 96),Z1042,Z1042⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5498,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2665,Z5852,Z2665,Z2665⟩,⟨Z3292,Z7311,Z3292,Z3292⟩⟩,⟨⟨Z1304,Z4598,Z1304,Z1304⟩,⟨Z2160,(R Z5580 u112 112),Z2160,Z2160⟩,⟨(R u39 Z2804 39),Z6352,(R u39 Z2804 39),(R u39 Z2804 39)⟩,⟨Z3575,Z7557,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7617 u64 64),(R u65 Z24 65)⟩,⟨Z1353,Z4659,Z1353,Z1353⟩,⟨Z2193,(R Z5606 u96 96),Z2193,Z2193⟩,⟨Z2852,(R Z6448 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z446 65),Z3850,(R Z7804 u104 104),(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),(R Z5347 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5694,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3000,(R Z6770 u68 68),Z3000,Z3000⟩⟩,⟨⟨Z927,Z4368,Z927,Z927⟩,⟨(R u39 Z1770 39),Z5437,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2555 113),Z5777,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3098,(R Z6994 u70 70),Z3098,Z3098⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4518 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5525,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2731,(R Z5976 u68 68),Z2731,Z2731⟩,⟨Z3351,(R Z7362 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R Z7702 u28 28),(R u1 Z41 1)⟩,⟨Z1388,Z4686,Z1388,Z1388⟩,⟨Z2233,(R Z5633 u112 112),Z2233,Z2233⟩,⟨(R Z2887 u104 104),Z6552,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3876,Z7844,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1557 29),Z5373,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z5713 u96 96),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3025,(R (R Z6817 u64 64) u68 68),Z3025,Z3025⟩⟩,⟨⟨Z969,Z4405,Z969,Z969⟩,⟨Z1823,(R Z5457 u96 96),Z1823,Z1823⟩,⟨(R u113 Z2603 113),(R Z5802 u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3176,(R (R Z7106 u64 64) u71 71),Z3176,Z3176⟩⟩,⟨⟨(R Z1173 u24 24),(R Z4542 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2033 39),Z5542,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2762,(R Z6064 u70 70),Z2762,Z2762⟩,⟨Z3463,(R Z7490 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,Z7734,(R u1 Z103 1)⟩,⟨Z1411,(R Z4708 u112 112),Z1411,Z1411⟩,⟨Z2254,Z5649,Z2254,Z2254⟩,⟨Z2958,(R Z6608 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4274,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5398 u112 112),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R Z5737 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3045,(R Z6849 u68 68),Z3045,Z3045⟩⟩,⟨⟨Z1005,Z4443,Z1005,Z1005⟩,⟨Z1839,Z5479,Z1839,Z1839⟩,⟨Z2645,Z5839,Z2645,Z2645⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7180 u104 104),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z4572 u112 112),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2121 109),Z5568,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,(R (R Z6168 u64 64) u71 71),Z2785,Z2785⟩,⟨Z3528,(R Z7538 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z3794,(R Z7771 u104 104),(R (R Z271 u8 8) u14 14)⟩,⟨(R u29 Z1474 29),(R Z5316 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2294 u76 76) u112 112),Z5670,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z2983,(R Z6688 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4332,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,Z5414,Z1734,Z1734⟩,⟨(R u49 Z2523 49),Z5754,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3082,(R (R Z6877 u64 64) u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u29 Z1056 29),Z4487,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1920 u103 103),(R Z5502 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2672,(R Z5856 u112 112),Z2672,Z2672⟩,⟨(R Z3312 u96 96),(R Z7321 u28 28),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z1327,(R Z4603 u112 112),Z1327,Z1327⟩,⟨Z2170,Z5585,Z2170,Z2170⟩,⟨Z2817,Z6380,Z2817,Z2817⟩,⟨Z3594,(R Z7563 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R Z7626 u64 64),(R u65 Z28 65)⟩,⟨Z1357,Z4667,Z1357,Z1357⟩,⟨Z2203,Z5613,Z2203,Z2203⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6508 u28 28),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z473 12),Z3856,(R Z7809 u104 104),(R u12 Z473 12)⟩,⟨(R u29 Z1507 29),Z5356,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z5698 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3005,(R Z6797 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z932,Z4375,Z932,Z932⟩,⟨Z1801,Z5441,Z1801,Z1801⟩,⟨Z2575,(R Z5781 u112 112),Z2575,Z2575⟩,⟨Z3102,(R (R (R Z7015 u64 64) u70 70) u104 104),Z3102,Z3102⟩⟩,⟨⟨(R u88 Z1134 88),(R Z4528 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u39 Z1983 39),Z5529,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2743,(R Z5996 u68 68),Z2743,Z2743⟩,⟨Z3359,(R Z7370 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R (R Z7707 u28 28) u104 104),(R u1 Z45 1)⟩,⟨Z1394,Z4691,Z1394,Z1394⟩,⟨Z2238,Z5637,Z2238,Z2238⟩,⟨(R u49 Z2907 49),(R Z6567 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3880,(R Z7848 u64 64),(R u15 Z531 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5378,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z5718 u96 96),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3030,(R (R Z6832 u28 28) u68 68),Z3030,Z3030⟩⟩,⟨⟨Z980,Z4410,Z980,Z980⟩,⟨Z1827,(R Z5461 u96 96),Z1827,Z1827⟩,⟨(R u113 Z2613 113),Z5806,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3182 u64 64),(R (R (R Z7127 u28 28) u64 64) u71 71),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u88 Z1181 88),(R Z4546 u96 96),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2042,Z5547,Z2042,Z2042⟩,⟨Z2771,(R Z6088 u70 70),Z2771,Z2771⟩,⟨Z3488,Z7498,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7741 u104 104),(R u65 Z130 65)⟩,⟨Z1448,Z4716,Z1448,Z1448⟩,⟨(R u12 Z2260 12),(R Z5654 u96 96),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2963,(R Z6624 u104 104),Z2963,Z2963⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4296 u112 112),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5402,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5741 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3049,(R (R Z6856 u68 68) u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u88 Z1020 88),(R Z4451 u112 112),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1858,Z5490,Z1858,Z1858⟩,⟨Z2649,(R Z5843 u112 112),Z2649,Z2649⟩,⟨Z3246,(R Z7243 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u29 Z1255 29),Z4582,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2147,(R Z5572 u112 112),Z2147,Z2147⟩,⟨Z2791,Z6216,Z2791,Z2791⟩,⟨Z3542,(R Z7542 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3811,Z7778,(R u39 Z316 39)⟩,⟨(R u93 Z1484 93),Z5323,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),(R Z5675 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,(R Z6700 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4347,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,(R Z5420 u96 96),Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z5758,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3086,(R Z6918 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4496 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R Z5510 u96 96),Z1937,Z1937⟩,⟨Z2676,Z5860,Z2676,Z2676⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7344 u28 28),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R Z1333 u28 28),Z4608,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2177,(R Z5593 u112 112),Z2177,Z2177⟩,⟨Z2828,Z6396,Z2828,Z2828⟩,⟨Z3615,(R (R Z7580 u28 28) u104 104),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R (R Z7587 u28 28) u64 64),(R u1 Z11 1)⟩,⟨Z1344,Z4619,Z1344,Z1344⟩,⟨Z2183,(R Z5598 u96 96),Z2183,Z2183⟩,⟨(R Z2837 u103 103),(R Z6420 u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z3827,Z7789,(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),Z5331,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z5687,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,(R (R Z6726 u68 68) u70 70),Z2993,Z2993⟩⟩,⟨⟨Z900,Z4354,Z900,Z900⟩,⟨Z1755,Z5429,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z5770,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3091,(R (R Z6951 u70 70) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z1095,Z4506,Z1095,Z1095⟩,⟨Z1945,(R Z5516 u112 112),Z1945,Z1945⟩,⟨Z2681,(R Z5865 u112 112),Z2681,Z2681⟩,⟨Z3325,(R Z7349 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R Z7691 u28 28),(R u65 Z34 65)⟩,⟨Z1375,(R Z4675 u112 112),Z1375,Z1375⟩,⟨Z2219,Z5619,Z2219,Z2219⟩,⟨Z2871,(R Z6528 u28 28),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z503 78),Z3863,Z7825,(R u78 Z503 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5363 u96 96),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2361 109),Z5703,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3015,(R Z6803 u68 68),Z3015,Z3015⟩⟩,⟨⟨Z942,Z4395,Z942,Z942⟩,⟨Z1815,Z5448,Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z5788,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7061 u71 71),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1161,(R (R Z4534 u96 96) u112 112),Z1161,Z1161⟩,⟨(R u39 Z1996 39),(R Z5535 u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2752,(R Z6016 u68 68),Z2752,Z2752⟩,⟨Z3380,Z7383,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R (R Z7722 u28 28) u64 64),(R u1 Z89 1)⟩,⟨Z1403,(R Z4699 u112 112),Z1403,Z1403⟩,⟨Z2243,Z5642,Z2243,Z2243⟩,⟨(R u113 Z2933 113),Z6580,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3885,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1594 93),Z5384,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),(R Z5723 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3035,(R Z6839 u68 68),Z3035,Z3035⟩⟩,⟨⟨Z985,Z4418,Z985,Z985⟩,⟨Z1832,(R Z5468 u112 112),Z1832,Z1832⟩,⟨Z2626,Z5811,Z2626,Z2626⟩,⟨Z3206,(R (R Z7148 u71 71) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z4552 u96 96),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u45 Z2084 45),(R Z5554 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2777,(R Z6132 u71 71),Z2777,Z2777⟩,⟨Z3500,(R Z7515 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3764,Z7749,(R u1 Z195 1)⟩,⟨(R Z1463 u76 76),Z4726,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2271,(R Z5660 u96 96),Z2271,Z2271⟩,⟨Z2970,Z6656,Z2970,Z2970⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4310,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5407,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z5746 u96 96) u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3055,(R Z6863 u68 68),Z3055,Z3055⟩⟩,⟨⟨Z1030,Z4464,Z1030,Z1030⟩,⟨(R (R Z1869 u68 68) u104 104),Z5495,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2659,Z5848,Z2659,Z2659⟩,⟨Z3261,Z7285,Z3261,Z3261⟩⟩,⟨⟨(R u93 Z1287 93),Z4593,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R Z5577 u112 112),Z2157,Z2157⟩,⟨(R u39 Z2801 39),(R Z6252 u28 28),(R u39 Z2801 39),(R u39 Z2801 39)⟩,⟨Z3570,(R Z7551 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R (R Z7611 u64 64) u104 104),(R u65 Z21 65)⟩,⟨Z1348,(R Z4655 u112 112),Z1348,Z1348⟩,⟨Z2187,(R (R Z5603 u96 96) u112 112),Z2187,Z2187⟩,⟨Z2841,Z6436,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),Z3845,(R Z7799 u104 104),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),Z5338,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z5691,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2997,(R (R Z6743 u68 68) u71 71),Z2997,Z2997⟩⟩,⟨⟨Z908,Z4364,Z908,Z908⟩,⟨Z1762,Z5433,Z1762,Z1762⟩,⟨(R u113 Z2552 113),(R Z5774 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3095,(R (R Z6987 u28 28) u70 70),Z3095,Z3095⟩⟩,⟨⟨(R Z1117 u24 24),Z4512,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1967,Z5520,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R (R Z5956 u68 68) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3333,Z7353,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3692,(R Z7699 u28 28),(R u1 Z38 1)⟩,⟨(R Z1381 u28 28),Z4680,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2224,Z5623,Z2224,Z2224⟩,⟨(R u88 Z2879 88),(R Z6540 u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3873,(R Z7836 u64 64),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1554 29),(R Z5369 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5710 u96 96),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3022,(R Z6811 u68 68),Z3022,Z3022⟩⟩,⟨⟨Z960,(R Z4402 u112 112),Z960,Z960⟩,⟨Z1820,Z5453,Z1820,Z1820⟩,⟨(R u49 Z2590 49),Z5799,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7090 u71 71),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4538 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z5539 u96 96),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2756,(R Z6036 u70 70),Z2756,Z2756⟩,⟨Z3436,Z7390,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R (R Z7729 u28 28) u64 64),(R u1 Z99 1)⟩,⟨Z1408,(R Z4703 u112 112),Z1408,Z1408⟩,⟨(R u12 Z2249 12),(R Z5646 u112 112),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2950,Z6596,Z2950,Z2950⟩⟩,⟨⟨(R u12 Z569 12),Z4258,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5388,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2502 49),(R Z5734 u96 96),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3042,(R Z6843 u68 68),Z3042,Z3042⟩⟩,⟨⟨Z992,Z4432,Z992,Z992⟩,⟨Z1836,(R Z5476 u112 112),Z1836,Z1836⟩,⟨Z2640,Z5815,Z2640,Z2640⟩,⟨Z3211,(R (R Z7162 u64 64) u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4564,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2107,Z5558,Z2107,Z2107⟩,⟨Z2782,(R Z6156 u71 71),Z2782,Z2782⟩,⟨Z3506,(R (R Z7521 u28 28) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z3773,(R Z7762 u64 64),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1470 29),Z4732,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5667 u112 112),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z2976,Z6676,Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4326 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,(R Z5411 u112 112),Z1730,Z1730⟩,⟨(R u113 Z2520 113),(R Z5750 u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6873 u64 64) u68 68),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4471 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z5499 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2668,(R Z5853 u112 112),Z2668,Z2668⟩,⟨Z3295,(R Z7312 u104 104),Z3295,Z3295⟩⟩,⟨⟨Z1307,Z4599,Z1307,Z1307⟩,⟨Z2161,Z5581,Z2161,Z2161⟩,⟨Z2805,(R Z6360 u28 28),Z2805,Z2805⟩,⟨Z3578,Z7558,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,Z7618,(R u65 Z25 65)⟩,⟨Z1354,Z4660,Z1354,Z1354⟩,⟨Z2197,(R Z5607 u96 96),Z2197,Z2197⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6496 u28 28),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z455 u77 77),Z3852,(R Z7805 u104 104),(R Z455 u77 77)⟩,⟨(R u29 Z1502 29),Z5350,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z5695,Z2329,Z2329⟩,⟨Z3002,(R Z6772 u68 68),Z3002,Z3002⟩⟩,⟨⟨Z929,Z4369,Z929,Z929⟩,⟨Z1789,(R Z5438 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z5778,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3099,(R (R Z7008 u64 64) u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u88 Z1122 88),(R Z4519 u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5526,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2734,(R Z5980 u68 68),Z2734,Z2734⟩,⟨Z3352,Z7364,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R (R Z7704 u28 28) u64 64),(R u1 Z42 1)⟩,⟨Z1389,Z4687,Z1389,Z1389⟩,⟨Z2235,Z5634,Z2235,Z2235⟩,⟨Z2893,Z6556,Z2893,Z2893⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3877,(R Z7845 u64 64),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1564 29),Z5375,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5714 u96 96),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3026,(R (R Z6829 u28 28) u68 68),Z3026,Z3026⟩⟩,⟨⟨Z970,Z4406,Z970,Z970⟩,⟨Z1824,(R Z5458 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z5803,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3179 u64 64),(R (R Z7122 u28 28) u71 71),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u88 Z1175 88),(R Z4543 u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u39 Z2035 39),Z5544,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2763,(R (R Z6072 u70 70) u104 104),Z2763,Z2763⟩,⟨Z3464,(R Z7493 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,Z7735,(R u1 Z104 1)⟩,⟨Z1412,Z4711,Z1412,Z1412⟩,⟨(R u12 Z2255 12),Z5650,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2959,(R Z6612 u104 104),Z2959,Z2959⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4276,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1659,Z5399,Z1659,Z1659⟩,⟨(R u113 Z2508 113),(R (R Z5738 u96 96) u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3046,(R Z6850 u68 68),Z3046,Z3046⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4445,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1846,Z5480,Z1846,Z1846⟩,⟨Z2646,Z5840,Z2646,Z2646⟩,⟨Z3242,Z7183,Z3242,Z3242⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4574,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u109 Z2122 109),Z5569,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,(R Z6192 u28 28),Z2786,Z2786⟩,⟨Z3531,(R Z7539 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),Z3797,(R Z7774 u104 104),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1476 29),Z5317,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),Z5671,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2984,Z6692,Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4336,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z5417,Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z5755,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3083,(R (R Z6880 u64 64) u68 68),Z3083,Z3083⟩⟩,⟨⟨(R u29 Z1057 29),Z4492,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1924,Z5503,Z1924,Z1924⟩,⟨Z2673,Z5857,Z2673,Z2673⟩,⟨(R (R Z3313 u96 96) u112 112),Z7323,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R Z1328 u28 28),(R Z4604 u112 112),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2171,Z5586,Z2171,Z2171⟩,⟨Z2818,Z6384,Z2818,Z2818⟩,⟨Z3595,(R Z7565 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7629 u64 64),(R u65 Z29 65)⟩,⟨Z1358,Z4668,Z1358,Z1358⟩,⟨Z2204,Z5614,Z2204,Z2204⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6512 u28 28),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z475 12),Z3857,(R Z7810 u104 104),(R u12 Z475 12)⟩,⟨(R u29 Z1509 29),Z5357,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R Z5699 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3006,(R (R Z6798 u68 68) u104 104),Z3006,Z3006⟩⟩,⟨⟨Z933,(R Z4377 u96 96),Z933,Z933⟩,⟨Z1811,Z5442,Z1811,Z1811⟩,⟨(R u49 Z2576 49),(R Z5782 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3103,(R (R Z7021 u64 64) u70 70),Z3103,Z3103⟩⟩,⟨⟨(R u88 Z1136 88),(R Z4530 u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u39 Z1984 39),Z5530,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2748,(R (R Z6000 u68 68) u104 104),Z2748,Z2748⟩,⟨Z3372,(R Z7372 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R (R Z7708 u28 28) u104 104),(R u65 Z69 65)⟩,⟨Z1395,Z4692,Z1395,Z1395⟩,⟨Z2239,(R Z5638 u112 112),Z2239,Z2239⟩,⟨(R u49 Z2908 49),(R Z6568 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z554,Z3881,Z554,Z554⟩,⟨(R u29 Z1568 29),Z5379,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R Z5719 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3031,(R (R Z6833 u28 28) u68 68),Z3031,Z3031⟩⟩,⟨⟨Z981,Z4413,Z981,Z981⟩,⟨Z1828,(R Z5462 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R Z5807 u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3183,(R Z7138 u71 71),Z3183,Z3183⟩⟩,⟨⟨(R u88 Z1183 88),(R Z4547 u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2044,Z5549,Z2044,Z2044⟩,⟨Z2772,(R Z6092 u70 70),Z2772,Z2772⟩,⟨Z3489,(R Z7500 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3760,(R Z7742 u104 104),(R (R Z139 u68 68) u71 71)⟩,⟨Z1454,Z4718,Z1454,Z1454⟩,⟨(R u12 Z2261 12),(R Z5656 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2964,(R (R Z6628 u64 64) u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4298,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5403 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5742 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3050,(R (R Z6857 u68 68) u104 104),Z3050,Z3050⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4452 u112 112),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1865 u104 104),Z5491,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2650,(R Z5844 u112 112),Z2650,Z2650⟩,⟨Z3247,(R Z7245 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u29 Z1260 29),Z4583,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2150,Z5573,Z2150,Z2150⟩,⟨(R u39 Z2793 39),Z6224,(R u39 Z2793 39),(R u39 Z2793 39)⟩,⟨Z3543,(R Z7543 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u15 Z317 15),Z3813,(R Z7781 u64 64),(R u15 Z317 15)⟩,⟨(R u93 Z1485 93),Z5324,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5676,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z2988,(R Z6708 u64 64),Z2988,Z2988⟩⟩,⟨⟨Z883,Z4348,Z883,Z883⟩,⟨Z1750,Z5422,Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z5759,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3087,(R (R Z6921 u28 28) u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u93 Z1082 93),Z4498,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,Z5511,Z1940,Z1940⟩,⟨Z2677,Z5861,Z2677,Z2677⟩,⟨Z3317,(R (R Z7345 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z1335,Z4611,Z1335,Z1335⟩,⟨Z2178,Z5594,Z2178,Z2178⟩,⟨Z2831,(R Z6400 u64 64),Z2831,Z2831⟩,⟨Z3616,(R Z7581 u28 28),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7604 u64 64),(R u1 Z18 1)⟩,⟨Z1345,Z4620,Z1345,Z1345⟩,⟨Z2184,(R Z5599 u96 96),Z2184,Z2184⟩,⟨(R Z2838 u103 103),Z6424,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R Z7793 u64 64),(R u1 Z414 1)⟩,⟨(R u93 Z1492 93),Z5333,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),(R Z5688 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2994,(R (R Z6734 u68 68) u71 71),Z2994,Z2994⟩⟩,⟨⟨Z904,Z4356,Z904,Z904⟩,⟨Z1759,Z5430,Z1759,Z1759⟩,⟨(R u113 Z2549 113),Z5771,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3092,(R Z6953 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z1101,Z4507,Z1101,Z1101⟩,⟨Z1946,Z5517,Z1946,Z1946⟩,⟨(R u49 Z2682 49),(R Z5866 u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3326,(R Z7350 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7692 u28 28),Z35⟩,⟨Z1376,(R Z4676 u112 112),Z1376,Z1376⟩,⟨Z2221,(R Z5620 u112 112),Z2221,Z2221⟩,⟨(R u88 Z2873 88),(R (R Z6532 u28 28) u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u78 Z504 78),Z3864,(R Z7826 u64 64),(R u78 Z504 78)⟩,⟨(R u93 Z1535 93),(R Z5366 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5704,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3018,(R (R Z6805 u64 64) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z943,Z4396,Z943,Z943⟩,⟨(R Z1817 u103 103),(R Z5449 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z5796,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7064 u71 71),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1165,(R (R Z4535 u96 96) u112 112),Z1165,Z1165⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z5536 u96 96),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2753,(R Z6020 u68 68),Z2753,Z2753⟩,⟨Z3432,(R Z7387 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R Z7723 u28 28),(R u1 Z90 1)⟩,⟨Z1404,(R Z4700 u112 112),Z1404,Z1404⟩,⟨Z2245,(R Z5643 u112 112),Z2245,Z2245⟩,⟨Z2942,Z6584,Z2942,Z2942⟩⟩,⟨⟨(R Z562 u76 76),Z3886,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5385 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2497 49),(R Z5724 u96 96),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3037,(R (R Z6840 u68 68) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z986,Z4420,Z986,Z986⟩,⟨Z1833,Z5472,Z1833,Z1833⟩,⟨Z2628,Z5812,Z2628,Z2628⟩,⟨Z3207,(R (R (R Z7151 u64 64) u71 71) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u88 Z1231 88),Z4553,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u45 Z2089 45),Z5555,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2778,(R Z6136 u71 71),Z2778,Z2778⟩,⟨Z3501,(R Z7516 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3765,(R Z7753 u64 64),(R u65 Z239 65)⟩,⟨(R (R Z1464 u76 76) u96 96),Z4727,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z2276,(R Z5661 u96 96),Z2276,Z2276⟩,⟨Z2972,Z6660,Z2972,Z2972⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4313,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1712,(R Z5408 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R Z5747 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3060,(R (R Z6868 u64 64) u68 68),Z3060,Z3060⟩⟩,⟨⟨(R u88 Z1033 88),Z4467,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5496,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2660,Z5849,Z2660,Z2660⟩,⟨Z3263,(R Z7286 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1292 93),Z4595,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R Z5578 u112 112),Z2158,Z2158⟩,⟨Z2802,Z6268,Z2802,Z2802⟩,⟨Z3572,Z7552,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7612,(R u65 Z22 65)⟩,⟨Z1349,(R Z4656 u112 112),Z1349,Z1349⟩,⟨Z2188,(R Z5604 u96 96),Z2188,Z2188⟩,⟨Z2843,Z6440,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R (R Z7802 u64 64) u104 104),(R u65 Z440 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5342,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2323 109),Z5692,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2998,(R (R (R Z6747 u64 64) u68 68) u71 71),Z2998,Z2998⟩⟩,⟨⟨Z920,Z4366,Z920,Z920⟩,⟨Z1763,Z5434,Z1763,Z1763⟩,⟨(R u113 Z2553 113),Z5775,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3096,(R (R Z6990 u28 28) u70 70),Z3096,Z3096⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4515 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1971 u104 104),(R Z5521 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z5960 u68 68) u71 71),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3335,(R Z7354 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,(R Z7700 u28 28),(R u1 Z39 1)⟩,⟨(R Z1383 u28 28),Z4683,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2225,Z5624,Z2225,Z2225⟩,⟨(R u88 Z2881 88),Z6544,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u12 Z516 12),Z3874,Z7838,(R u12 Z516 12)⟩,⟨(R u29 Z1555 29),(R Z5371 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R Z5711 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3023,(R Z6813 u68 68),Z3023,Z3023⟩⟩,⟨⟨Z962,(R Z4403 u112 112),Z962,Z962⟩,⟨Z1821,(R Z5454 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z5800,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3158,(R (R Z7094 u64 64) u71 71),Z3158,Z3158⟩⟩,⟨⟨(R Z1171 u24 24),(R Z4539 u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z2031 39),(R Z5540 u96 96),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2757,(R Z6052 u70 70),Z2757,Z2757⟩,⟨Z3460,(R Z7391 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R (R Z7731 u28 28) u64 64),(R u1 Z100 1)⟩,⟨Z1409,(R Z4704 u112 112),Z1409,Z1409⟩,⟨(R u12 Z2251 12),Z5647,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2952,(R Z6600 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z574 12),(R Z4270 u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5389,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R Z5735 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3043,(R (R Z6847 u64 64) u68 68),Z3043,Z3043⟩⟩,⟨⟨Z993,Z4435,Z993,Z993⟩,⟨Z1837,Z5477,Z1837,Z1837⟩,⟨Z2642,Z5816,Z2642,Z2642⟩,⟨Z3229,(R Z7165 u71 71),Z3229,Z3229⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4568,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u109 Z2110 109),Z5566,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2783,(R Z6160 u71 71),Z2783,Z2783⟩,⟨Z3512,(R Z7523 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z3774,(R Z7769 u104 104),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1472 29),Z5313,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2292 u76 76),Z5668,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2978,Z6680,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4328 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,Z5412,Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R Z5751 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6874 u68 68),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4472 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1906 109),(R Z5500 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2669,(R Z5854 u112 112),Z2669,Z2669⟩,⟨Z3301,Z7315,Z3301,Z3301⟩⟩,⟨⟨Z1316,Z4600,Z1316,Z1316⟩,⟨Z2162,Z5582,Z2162,Z2162⟩,⟨(R u39 Z2807 39),Z6368,(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3589,Z7559,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R Z7622 u64 64),(R u65 Z26 65)⟩,⟨Z1355,Z4663,Z1355,Z1355⟩,⟨Z2198,Z5611,Z2198,Z2198⟩,⟨(R Z2863 u24 24),(R Z6500 u28 28),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z459,Z3854,(R (R Z7807 u64 64) u104 104),Z459⟩,⟨(R u29 Z1504 29),(R Z5352 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z5696,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3003,(R Z6774 u68 68),Z3003,Z3003⟩⟩,⟨⟨Z930,Z4372,Z930,Z930⟩,⟨Z1799,Z5439,Z1799,Z1799⟩,⟨(R u113 Z2557 113),(R Z5779 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3100,(R (R Z7011 u70 70) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u88 Z1125 88),(R Z4520 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1975 u70 70),(R Z5527 u112 112),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2737,(R (R Z5988 u28 28) u68 68),Z2737,Z2737⟩,⟨Z3353,Z7365,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R (R Z7705 u28 28) u104 104),(R u1 Z43 1)⟩,⟨Z1391,Z4688,Z1391,Z1391⟩,⟨Z2236,Z5635,Z2236,Z2236⟩,⟨(R u49 Z2895 49),Z6560,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3878,Z7846,(R u12 Z522 12)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5376,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z5715 u96 96),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3028,(R (R Z6830 u28 28) u68 68),Z3028,Z3028⟩⟩,⟨⟨Z971,Z4408,Z971,Z971⟩,⟨Z1825,(R (R Z5459 u96 96) u112 112),Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z5804,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3180 u64 64),(R (R Z7123 u28 28) u71 71),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 Z1178 88),(R Z4544 u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u39 Z2036 39),Z5545,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2768,(R Z6080 u70 70),Z2768,Z2768⟩,⟨Z3465,Z7494,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z7739,(R u65 Z128 65)⟩,⟨Z1441,Z4714,Z1441,Z1441⟩,⟨(R u12 Z2257 12),Z5652,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2961,(R Z6616 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4278,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5400,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R Z5739 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3047,(R Z6853 u68 68),Z3047,Z3047⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4447,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1847,Z5488,Z1847,Z1847⟩,⟨Z2647,Z5841,Z2647,Z2647⟩,⟨Z3243,(R Z7207 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R (R u88 Z1249 88) u96 96),Z4575,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨Z2136,Z5570,Z2136,Z2136⟩,⟨Z2787,(R Z6204 u104 104),Z2787,Z2787⟩,⟨Z3536,(R Z7540 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),Z3799,(R (R Z7775 u64 64) u104 104),(R u15 Z314 15)⟩,⟨(R u29 Z1477 29),Z5320,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z5673,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2985,Z6696,Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4343,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z5418,Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R Z5756 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3084,(R (R (R Z6900 u64 64) u70 70) u71 71),Z3084,Z3084⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4494 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,Z5504,Z1930,Z1930⟩,⟨Z2674,Z5858,Z2674,Z2674⟩,⟨(R (R Z3314 u96 96) u112 112),Z7327,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R Z1329 u28 28),Z4606,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2174,(R Z5587 u96 96),Z2174,Z2174⟩,⟨Z2820,Z6388,Z2820,Z2820⟩,⟨Z3613,(R Z7566 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R Z7688 u28 28),(R u65 Z30 65)⟩,⟨Z1359,Z4671,Z1359,Z1359⟩,⟨Z2209,Z5615,Z2209,Z2209⟩,⟨Z2867,(R Z6516 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z491 78),Z3858,(R (R Z7811 u64 64) u104 104),(R u78 Z491 78)⟩,⟨(R u93 Z1531 93),(R Z5358 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),(R Z5700 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3009,(R Z6799 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z934,(R Z4378 u96 96),Z934,Z934⟩,⟨(R Z1812 u103 103),(R Z5443 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2577 49),Z5784,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3105,(R Z7029 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z1146 u70 70),(R Z4531 u96 96),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u39 Z1987 39),Z5531,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2749,(R Z6004 u68 68),Z2749,Z2749⟩,⟨Z3373,(R (R Z7376 u64 64) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u65 Z70 65)⟩,⟨Z1396,(R Z4694 u112 112),Z1396,Z1396⟩,⟨Z2240,Z5639,Z2240,Z2240⟩,⟨(R u113 Z2921 113),(R Z6571 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z558,Z3882,Z558,Z558⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5380,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2492 49),(R (R Z5720 u96 96) u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3032,(R (R Z6834 u28 28) u68 68),Z3032,Z3032⟩⟩,⟨⟨Z982,Z4414,Z982,Z982⟩,⟨Z1829,(R Z5463 u96 96),Z1829,Z1829⟩,⟨(R u113 Z2615 113),(R Z5808 u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3195,(R (R Z7144 u64 64) u71 71),Z3195,Z3195⟩⟩,⟨⟨Z1187,(R Z4548 u96 96),Z1187,Z1187⟩,⟨Z2047,Z5550,Z2047,Z2047⟩,⟨Z2774,(R (R Z6100 u64 64) u70 70),Z2774,Z2774⟩,⟨Z3491,(R Z7512 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3761,(R Z7743 u104 104),(R u12 Z155 12)⟩,⟨(R (R Z1460 u76 76) u96 96),Z4719,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u12 Z2262 12),(R Z5657 u96 96),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2965,Z6632,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4300,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5404,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z5743 u96 96) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3051,(R (R Z6858 u68 68) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z1024,Z4456,Z1024,Z1024⟩,⟨(R (R Z1866 u68 68) u104 104),Z5492,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2651,(R Z5845 u112 112),Z2651,Z2651⟩,⟨Z3258,(R (R Z7247 u28 28) u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1278,Z4584,Z1278,Z1278⟩,⟨Z2151,Z5574,Z2151,Z2151⟩,⟨(R u39 Z2795 39),Z6228,(R u39 Z2795 39),(R u39 Z2795 39)⟩,⟨Z3555,(R Z7544 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),Z3816,Z7784,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u93 Z1486 93),Z5326,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z5677,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,(R Z6712 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z894,(R Z4350 u112 112),Z894,Z894⟩,⟨Z1751,Z5424,Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z5760,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3088,(R Z6925 u70 70),Z3088,Z3088⟩⟩,⟨⟨(R u93 Z1083 93),Z4499,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1941,Z5512,Z1941,Z1941⟩,⟨Z2678,Z5862,Z2678,Z2678⟩,⟨Z3318,(R Z7346 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z1336,Z4612,Z1336,Z1336⟩,⟨Z2179,Z5595,Z2179,Z2179⟩,⟨(R Z2834 u103 103),(R Z6408 u28 28),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3617,(R Z7582 u28 28),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35814 ok35814)
