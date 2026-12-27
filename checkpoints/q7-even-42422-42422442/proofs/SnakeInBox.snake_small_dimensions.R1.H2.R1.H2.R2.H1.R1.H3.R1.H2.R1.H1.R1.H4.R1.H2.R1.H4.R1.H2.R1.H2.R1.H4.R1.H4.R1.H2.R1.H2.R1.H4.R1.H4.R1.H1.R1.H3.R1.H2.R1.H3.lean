import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s23654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98962489499700) (lf 57349) (lf 57349)) (node (lf 61026049777679) (lf 1117004865827766348) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 7674728314962298044424) (lf 16309199059) (lf 16309199059)) (lf 140204444672231)) (node (node (lf 1188989886728839174) (lf 95663954444316) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 7010591510958326464662) (lf 1130485979371716622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 8707755005684329529380) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054)) (node (node (lf 10182981059645083369476) (lf 1135024762163740712) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8523341855) (lf 828753601303609382) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 9003074065242245660740) (lf 16443547813) (lf 16443547813)) (lf 3227943)) (node (node (lf 1026919682161262724) (lf 9150539922645040398388) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028745) (lf 1062958374113345606) (lf 7047028745) (lf 7047028745)) (lf 140203773485231) (lf 3195253))) (node (node (node (lf 7158066364012550996100) (lf 117660831105088) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715618958) (lf 1144050653250650208) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269653364884) (lf 882802293383659532) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2039929)) (node (node (lf 11610988683) (lf 117654187327516) (lf 11610988683) (lf 11610988683)) (node (lf 11511308765289750364200) (lf 138000521658388) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8523604055) (lf 8560118003799113007142) (lf 8523604055) (lf 8523604055)) (lf 3162371)) (node (node (lf 14429642899) (lf 963864884029161516) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115943860034904130) (lf 1107976778201088038) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15638257831) (lf 3211577)) (node (node (lf 8486322024707295297670) (lf 9371846809433940754486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 1099005862830047336) (lf 15772262603) (lf 15772262603)) (lf 1990771) (lf 3506557))) (node (node (node (lf 11074117765) (lf 109964249792584) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 1130504670667014152) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108003719927611542) (lf 7674584207470803320854) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 136905775554745)) (node (node (lf 1171597) (lf 138546787385374) (lf 1171597) (lf 1171597)) (node (lf 1564843) (lf 1130538756333289492) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 1098979475960266808) (lf 1892581) (lf 1892581)) (lf 3260681)) (node (node (lf 1269787) (lf 810743596881182766) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 134152231018612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1117020816129425608) (lf 3293509)) (node (node (lf 7181033515) (lf 963882476215304256) (lf 7181033515) (lf 7181033515)) (node (lf 130306960629957) (lf 7231754255613330292744) (lf 130306960629957) (lf 130306960629957)) (lf 112434528969722038816768052) (lf 6442999838))) (node (node (node (lf 4765048839) (lf 136350381572192) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424645268) (lf 698136016963354636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 1044931881579905060) (lf 778333) (lf 778333)) (lf 8389566573)) (node (node (lf 14027202697) (lf 109955995140136) (lf 14027202697) (lf 14027202697)) (node (lf 8389107765) (lf 1130538756467507222) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 8781532985775163473976) (lf 7047258181) (lf 7047258181)) (lf 3326231)) (node (node (lf 417827) (lf 1135002771931267118) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 891820488761327684) (lf 57729259987013) (lf 57729259987013)) (lf 139104127639725) (lf 3391835)) (node (node (lf 103915728511141) (lf 1135043453861691456) (lf 103915728511141) (lf 103915728511141)) (node (lf 999913480043151502) (lf 8707610875103090622472) (lf 999913480043151502) (lf 999913480043151502)) (lf 9298276040563618513108) (lf 94562496806956)))) (node (node (node (node (lf 548871) (lf 963870381587324982) (lf 548871) (lf 548871)) (node (lf 91277957943849737030778894) (lf 9150548947436481200212) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309182611) (lf 7674737322161552801800) (lf 16309182611) (lf 16309182611)) (lf 136905775440055)) (node (node (lf 13490004101) (lf 963870381587218460) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651826838) (lf 882790748645785614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 8781587017975575740452) (lf 8389369941) (lf 8389369941)) (lf 1040505)) (node (node (lf 12147925125) (lf 1135043453861691432) (lf 12147925125) (lf 12147925125)) (node (lf 139650796011694) (lf 891803996086911014) (lf 139650796011694) (lf 139650796011694)) (node (lf 7986815079) (lf 9003074066341757288518) (lf 7986815079) (lf 7986815079)) (lf 3375405)) (node (node (lf 30239724199943) (lf 9150548929844295155764) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107132035271) (lf 1130537660177088582) (lf 128107132035271) (lf 128107132035271)) (lf 17114718383) (lf 3211639))) (node (node (node (lf 2483101701) (lf 13087014976) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 1130480481410842632) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 8707745985290935238668) (lf 1761367) (lf 1761367)) (lf 991351)) (node (node (lf 13758734477) (lf 94564442800158) (lf 13758734477) (lf 13758734477)) (node (lf 136901614297269) (lf 1130511268542185492) (lf 136901614297269) (lf 136901614297269)) (node (lf 17114587351) (lf 8781532975879558823974) (lf 17114587351) (lf 17114587351)) (lf 3227907)) (node (node (lf 963870385950048390) (lf 1144008871808335916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115943859833552900) (lf 107763951951940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577781959) (lf 3391803)) (node (node (lf 31338833174537) (lf 9371909859828724056118) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 1071986464089030764) (lf 1679437) (lf 1679437)) (lf 16577880275) (lf 3506559))) (node (node (node (lf 13221798021) (lf 1144026468625399884) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 1130512367248523272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167561) (lf 1062946279149895702) (lf 5839167561) (lf 5839167561)) (lf 1121531563521933496)) (node (node (lf 11879440521) (lf 94564442800168) (lf 11879440521) (lf 11879440521)) (node (lf 1466523) (lf 138000521674774) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 1071964475265761348) (lf 1876131) (lf 1876131)) (lf 3195149)) (node (node (lf 1269899) (lf 918829986595995694) (lf 1269899) (lf 1269899)) (node (lf 12027736542807803314182) (lf 882806692436803640) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449976939) (lf 3227975)) (node (node (lf 11745452171) (lf 1144026463994478656) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 6789140484234552836104) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905641320629) (lf 4496818216))) (node (node (node (lf 10134610055) (lf 138551552344160) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508519) (lf 96767426265100) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 1107982276363206692) (lf 1810643) (lf 1810643)) (lf 1139548161054703804)) (node (node (lf 1543675923) (lf 139646432968744) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 882795697320525860) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 8707800052675719594040) (lf 7315693605) (lf 7315693605)) (lf 3473693)) (node (node (lf 1466531) (lf 9297978767246163886132) (lf 1466531) (lf 1466531)) (node (lf 7047028807) (lf 1130531062973005892) (lf 7047028807) (lf 7047028807)) (lf 130307497500845) (lf 3162467)) (node (node (lf 130304007577741) (lf 7896161336625625464904) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770662473870) (lf 936845488643768328) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2023543) (lf 94568939520044)))) (node (node (node (node (lf 1335429) (lf 1116992771199623222) (lf 1335429) (lf 1335429)) (node (lf 97318524477583) (lf 1135023662652194900) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704818709) (lf 8560226073697495678984) (lf 5704818709) (lf 5704818709)) (lf 140204310323415)) (node (node (lf 7453250302387237781643) (lf 117653516058652) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772813353) (lf 1071941932995690510) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369885) (lf 828759099599945766) (lf 8389369885) (lf 8389369885)) (lf 1024121)) (node (node (lf 954862087049461892) (lf 783720899605282860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 614467) (lf 1044926383417786406) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 9076861061328427384936) (lf 7449927751) (lf 7449927751)) (lf 3408175)) (node (node (lf 88859811120682653817520134) (lf 1144013269855109172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 1130533262801600592) (lf 128106595131529) (lf 128106595131529)) (lf 7449976913) (lf 3342711))) (node (node (node (lf 2483200005) (lf 138549404860480) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 698140414741495816) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 9076861011850404134926) (lf 65426780905495) (lf 65426780905495)) (lf 8121147449)) (node (node (lf 1215988393071165446) (lf 100062001020958) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 499755) (lf 1130531059751780372) (lf 499755) (lf 499755)) (node (lf 942181) (lf 9002947947960004640806) (lf 942181) (lf 942181)) (lf 3318163)) (node (node (lf 1237129) (lf 7896161321232462676012) (lf 1237129) (lf 1237129)) (node (lf 117111478853765) (lf 114361021718608) (lf 117111478853765) (lf 117111478853765)) (lf 8121032745) (lf 3350935)) (node (node (lf 57728185999397) (lf 9372080996614564446262) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132727140365) (lf 1108015258624950299) (lf 51132727140365) (lf 51132727140365)) (lf 2007157) (lf 4496818204))) (node (node (node (lf 1543577607) (lf 116554675683395) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025317) (lf 1062934733338279944) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120885321) (lf 792724804888477732) (lf 8120885321) (lf 8120885321)) (lf 136905574121656)) (node (node (lf 1155209) (lf 98962489376808) (lf 1155209) (lf 1155209)) (node (lf 2056347) (lf 1044920335768289302) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 1098987172541661254) (lf 1892515) (lf 1892515)) (lf 3260687)) (node (node (lf 34636696838159) (lf 1116988373153087534) (lf 34636696838159) (lf 34636696838159)) (node (lf 13490512007) (lf 1044936279022436408) (lf 13490512007) (lf 13490512007)) (lf 16040943787) (lf 3162443)) (node (node (lf 59926403915789) (lf 1144030862041055296) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 8560027915313891016712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104933028053) (lf 112163272884264))) (node (node (node (lf 13355901063) (lf 1144052856904466556) (lf 13355901063) (lf 13355901063)) (node (lf 93694038668630720082395158) (lf 1130517865075179532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 8707691955289546227748) (lf 1827027) (lf 1827027)) (lf 2089087)) (node (node (lf 14161207443) (lf 109957605818408) (lf 14161207443) (lf 14161207443)) (node (lf 4362592303) (lf 1130517866685792292) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 9003083065844430651448) (lf 15906709733) (lf 15906709733)) (lf 3440927)) (node (node (lf 88255274378863047984037892) (lf 1116991671687970868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 1130534361507938372) (lf 57729796874309) (lf 57729796874309)) (lf 1067481769849749676) (lf 3211625)) (node (node (lf 8707709976289488486564) (lf 9371900862525073948744) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 7231952413996934955016) (lf 6510223433) (lf 6510223433)) (lf 113039213253971786519593014) (lf 95662008434734)))) (node (node (node (node (lf 1204363) (lf 116559171977280) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 1144031961552781398) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510330671253) (lf 9076861008551869251592) (lf 121510330671253) (lf 121510330671253)) (lf 9372063017957968363734)) (node (node (lf 42333143932933) (lf 139646432968732) (lf 42333143932933) (lf 42333143932933)) (node (lf 66524279136297) (lf 1130485979774369812) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553297895628) (lf 1062946280223637542) (lf 138553297895628) (lf 138553297895628)) (lf 8389402689)) (node (node (lf 47830836371463) (lf 819749696624312364) (lf 47830836371463) (lf 47830836371463)) (node (lf 1663171) (lf 1071947981182058534) (lf 1663171) (lf 1663171)) (lf 6912794663) (lf 3424565)) (node (node (lf 819750800901554310) (lf 1116992771199598646) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476249747592) (lf 1062977065811017832) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 893033) (lf 3375485))) (node (node (node (lf 10000343173) (lf 139646432993344) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 1130494775062216712) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 792724803814735892) (lf 135804116066455) (lf 135804116066455)) (lf 991337)) (node (node (lf 1171591) (lf 139646432968734) (lf 1171591) (lf 1171591)) (node (lf 1548459) (lf 1130534358286712852) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 936849889374634040) (lf 843843) (lf 843843)) (lf 3514795)) (node (node (lf 1515669) (lf 1135001672419639340) (lf 1515669) (lf 1515669)) (node (lf 8412670172896167502018) (lf 129754184507500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136904835899593) (lf 3547567)) (node (node (lf 1400875) (lf 1117002666804314176) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1099009161364930670) (lf 112713566560397) (lf 112713566560397)) (lf 68727329300533) (lf 6442999836))) (node (node (node (lf 2617368583) (lf 117658683703382) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759972) (lf 1098963530357309448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054145634376) (lf 828759099465728036) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 2089211)) (node (node (lf 1712269) (lf 918834384642424872) (lf 1712269) (lf 1712269)) (node (lf 4362575901) (lf 1130534358420930582) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 1108015262517346412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326229)) (node (node (lf 1335331) (lf 918829987938271278) (lf 1335331) (lf 1335331)) (node (lf 14430036103) (lf 1071957876786708536) (lf 14430036103) (lf 14430036103)) (lf 8389501005) (lf 3211609)) (node (node (lf 11068532865973856059404) (lf 1144031961552699456) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040681671) (lf 792724803009429512) (lf 16040681671) (lf 16040681671)) (lf 136905641074869) (lf 10939531304))) (node (node (node (lf 1188972292462395396) (lf 6442778652) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 101717107859607) (lf 1130533258238197772) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 8707745998485074772004) (lf 1728715) (lf 1728715)) (lf 1148555360443678942)) (node (node (lf 46731190509587) (lf 1135019264605519912) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228309023) (lf 1107975678689460260) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 9002902928456405270596) (lf 16443613413) (lf 16443613413)) (lf 3260709)) (node (node (lf 125905692565637) (lf 900818887963639860) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 1130538759554515012) (lf 57729259970569) (lf 57729259970569)) (lf 1957999) (lf 3244399)) (node (node (lf 8707709976289488437388) (lf 9372062992111659581512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712329) (lf 8707691939896383438856) (lf 1712329) (lf 1712329)) (lf 113039213249465437307715638) (lf 98966985769012))))) (node (node (node (node (node (lf 90117) (lf 100066497396790) (lf 90117) (lf 90117)) (node (lf 11142112669538808283150) (lf 1135019264605683788) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14295916691) (lf 8560172030501967134728) (lf 14295916691) (lf 14295916691)) (lf 140204444672215)) (node (node (lf 1188989886728839172) (lf 98960341893148) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 9076653869361651925158) (lf 747682759824424974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956932425629850) (lf 9002902910864219226148) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1040509)) (node (node (lf 12147925139) (lf 136347495694376) (lf 12147925139) (lf 12147925139)) (node (lf 12819292335) (lf 1130504672680280102) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 9076861041537218084932) (lf 15369543845) (lf 15369543845)) (lf 3309863)) (node (node (lf 1368103) (lf 9298113875234985246772) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 1130533262130511942) (lf 114912455614661) (lf 114912455614661)) (lf 16040943791) (lf 3277173))) (node (node (node (lf 1089541) (lf 6442975267) (lf 1089541) (lf 1089541)) (node (lf 8781505959233624260750) (lf 1144052852273938528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 1098975075497836556) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121147509)) (node (node (lf 13758472331) (lf 136347495694364) (lf 13758472331) (lf 13758472331)) (node (lf 11511308769138242404392) (lf 828747553519894548) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6376054815) (lf 9076626837863919976486) (lf 6376054815) (lf 6376054815)) (lf 3187075)) (node (node (lf 12282159239) (lf 94564442964012) (lf 12282159239) (lf 12282159239)) (node (lf 97926090784102505085681668) (lf 1130538757541249062) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577847527) (lf 3277113)) (node (node (lf 31338833174565) (lf 918834385984782390) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980235) (lf 1130537662458789992) (lf 13758980235) (lf 13758980235)) (lf 7986913395) (lf 3359103))) (node (node (node (lf 13221601413) (lf 112161125564492) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 882790748243132424) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 792724803948953622) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905775456441)) (node (node (lf 11879440525) (lf 139646433230878) (lf 11879440525) (lf 11879440525)) (node (lf 1564827) (lf 747682760361295894) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 891820490170613828) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 237595) (lf 819750793988456494) (lf 237595) (lf 237595)) (node (lf 1630279) (lf 138005085290612) (lf 1630279) (lf 1630279)) (lf 136355080093896) (lf 3342661)) (node (node (lf 11745468587) (lf 112156629106752) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 792714907404632072) (lf 121509793800333) (lf 121509793800333)) (lf 112434676557187076642734132) (lf 94568939094056))) (node (node (node (lf 10134560903) (lf 136347495694403) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 698139315498287116) (lf 1499191) (lf 1499191)) (node (lf 1007711) (lf 1062946280089419812) (lf 1007711) (lf 1007711)) (lf 114852565098911132447113276)) (node (node (lf 1712305) (lf 6442975272) (lf 1712305) (lf 1712305)) (node (lf 4094009373) (lf 747687708499165220) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 9002893914660080746552) (lf 7047258149) (lf 7047258149)) (lf 3375389)) (node (node (lf 1351843) (lf 1144009971320225838) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 1130512371275055172) (lf 40136939708425) (lf 40136939708425)) (lf 130307900154029) (lf 3539291)) (node (node (lf 97318390243469) (lf 1144050653250650176) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074081079438) (lf 9002758780282980319240) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 9298276040563618513076) (lf 918828892922937388)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877534855512118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524510375) (lf 9298122900026426048596) (lf 97318524510375) (lf 97318524510375)) (node (lf 8929188018558074372242) (lf 8560181037701221892104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905775308983)) (node (node (lf 1646729) (lf 100062001020956) (lf 1646729) (lf 1646729)) (node (lf 9076653868811560468630) (lf 1044920335231418382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 9002947946860493013028) (lf 6241820701) (lf 6241820701)) (lf 1040481)) (node (node (lf 14295408773) (lf 1144050653250650152) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047702584) (lf 1130512369261789222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 9076861042636729712710) (lf 7047274567) (lf 7047274567)) (lf 3391789)) (node (node (lf 56628540203047) (lf 9298122882434240004148) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147913) (lf 1130538759688732742) (lf 128106595147913) (lf 128106595147913)) (lf 1144045712696983726) (lf 3252619))) (node (node (node (lf 4630585349) (lf 136350381572160) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 698136016694919176) (lf 12282405043) (lf 12282405043)) (node (lf 7986667591) (lf 8707800028486463782924) (lf 7986667591) (lf 7986667591)) (lf 8121147449)) (node (node (lf 112711552835717) (lf 95661806960670) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622839) (lf 1130512368053829652) (lf 16711622839) (lf 16711622839)) (node (lf 2089183) (lf 9002893904764476096550) (lf 2089183) (lf 2089183)) (lf 3260675)) (node (node (lf 1237141) (lf 900814489917128748) (lf 1237141) (lf 1237141)) (node (lf 117111747322053) (lf 138001864065092) (lf 117111747322053) (lf 117111747322053)) (lf 16577781927) (lf 3473723)) (node (node (lf 57728185999399) (lf 1116992771199860790) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388921869) (lf 1130534364192292972) (lf 44535388921869) (lf 44535388921869)) (lf 16577880243) (lf 10939293736))) (node (node (node (lf 7231862348606289805445) (lf 963886874261880867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973740197) (lf 1130517864806744072) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120885333) (lf 1098975076168925206) (lf 8120885333) (lf 8120885333)) (lf 136905708437688)) (node (node (lf 1450127) (lf 900818886352863272) (lf 1450127) (lf 1450127)) (node (lf 2056371) (lf 1130504671606538262) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 1098986073030033476) (lf 1925351) (lf 1925351)) (lf 3162383)) (node (node (lf 33537050976269) (lf 954858784151830574) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 1130511270958104632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449960523) (lf 3260743)) (node (node (lf 15772016811) (lf 116554675683392) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 7231862342004387381256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664576213) (lf 109962102112296))) (node (node (node (lf 11208351879) (lf 139646433230883) (lf 11208351879) (lf 11208351879)) (node (lf 65424767508503) (lf 138000521592844) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 7231952429390097743908) (lf 1810635) (lf 1810635)) (lf 1139548161054572732)) (node (node (lf 5570207763) (lf 918844280247222312) (lf 5570207763) (lf 5570207763)) (node (lf 16980091061) (lf 891802896575283236) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 9002947957855609290808) (lf 7852564549) (lf 7852564549)) (lf 3490077)) (node (node (lf 1351717) (lf 900818886352961588) (lf 1351717) (lf 1351717)) (node (lf 4899528713) (lf 1062957274601717828) (lf 4899528713) (lf 4899528713)) (lf 139104127393965) (lf 3195235)) (node (node (lf 130304812884133) (lf 954873078608461896) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 1044931879700856840) (lf 1712209) (lf 1712209)) (lf 66528440148023) (lf 94564442988588)))) (node (node (node (node (lf 1597573) (lf 109955995164736) (lf 1597573) (lf 1597573)) (node (lf 131403519221927) (lf 1144030862041153620) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852433429) (lf 8707800026287440527368) (lf 7852433429) (lf 7852433429)) (lf 140204310323383)) (node (node (lf 1155085) (lf 6442975260) (lf 1155085) (lf 1155085)) (node (lf 66524279136309) (lf 1130534357884059662) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832804045) (lf 882802295128490022) (lf 14832804045) (lf 14832804045)) (lf 8389599297)) (node (node (lf 1237015) (lf 7527082324569524437036) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 1130531060959739942) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 9076870070726705397868) (lf 7449927719) (lf 7449927719)) (lf 3457327)) (node (node (lf 88859811120685952352403462) (lf 9372080995515052818484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035209) (lf 1130534362313244752) (lf 128107132035209) (lf 128107132035209)) (lf 909417) (lf 3449251))) (node (node (node (lf 4630683653) (lf 138546787147840) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 1130485978969063432) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038389123694614) (lf 792723704303091732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121131113)) (node (node (lf 1215997189164187654) (lf 6442975262) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 94905178124558540946620442) (lf 1062934734143586324) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 827459) (lf 9076861025044543668262) (lf 827459) (lf 827459)) (lf 3326211)) (node (node (lf 1515671) (lf 954857685445673004) (lf 1515671) (lf 1515671)) (node (lf 125908377247941) (lf 138002669371472) (lf 125908377247941) (lf 125908377247941)) (lf 7047028777) (lf 3375425)) (node (node (lf 57727112224777) (lf 918844280247222336) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 1108015261108060268) (lf 59928820162573) (lf 59928820162573)) (lf 68727329415221) (lf 13086752796))) (node (node (node (lf 2617319431) (lf 1135023667417153620) (lf 2617319431) (lf 2617319431)) (node (lf 134702591025301) (lf 1130533257969762312) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510256201) (lf 6789149506826970382372) (lf 6510256201) (lf 6510256201)) (lf 1024123)) (node (node (lf 11879424137) (lf 1144013269854748712) (lf 11879424137) (lf 11879424137)) (node (lf 9224227824150015983770) (lf 1130531059885998102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 1098992670099800144) (lf 1990891) (lf 1990891)) (lf 3178773)) (node (node (lf 10551816850382935736334) (lf 1135002771931004974) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 127008023060679) (lf 1130531062167699512) (lf 127008023060679) (lf 127008023060679)) (lf 9224444023324234301610) (lf 3244369)) (node (node (lf 11068316684945203691532) (lf 117654187327552) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027415751) (lf 8707601867903835865096) (lf 14027415751) (lf 14027415751)) (lf 139104933028021) (lf 116553870016547))) (node (node (node (lf 13356032135) (lf 4295213084) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 1044920335097200652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 9002839860469435924516) (lf 1827019) (lf 1827019)) (lf 8523800687)) (node (node (lf 7748434236364146507923) (lf 1117002666804314152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592287) (lf 1044925283906158628) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 7674737355146901635140) (lf 16443580645) (lf 16443580645)) (lf 3473695)) (node (node (lf 88255274414891845003001860) (lf 1135006070465888308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 1098986071620747332) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413930401964) (lf 3260777)) (node (node (lf 8707655931444491223180) (lf 1117002666804510792) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513262256791060552) (lf 7305739390291907379208) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 113039213253971786519461942) (lf 95668451147822)))) (node (node (node (node (lf 1597579) (lf 116553870237760) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 9298276023513268551766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704470204565) (lf 9003083039456151584776) (lf 134704470204565) (lf 134704470204565)) (lf 9372063017957968363702)) (node (node (lf 42334217805837) (lf 109957605818396) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953542185) (lf 747682760227078164) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 1071953479478394918) (lf 1826911) (lf 1826911)) (lf 991329)) (node (node (lf 47832447049751) (lf 9297978762848117375020) (lf 47832447049751) (lf 47832447049751)) (node (lf 1728707) (lf 1130534359494672422) (lf 1728707) (lf 1728707)) (lf 16040927463) (lf 3359031)) (node (node (lf 1035927981531652258) (lf 1135007169977516086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044949476249731208) (lf 1130533264412213352) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7315726417) (lf 3391869))) (node (node (node (lf 11074084997) (lf 139651063988288) (lf 11074084997) (lf 11074084997)) (node (lf 29140480991253) (lf 96767426232328) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 828759098391986196) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 991289)) (node (node (lf 1433743) (lf 112156629106718) (lf 1433743) (lf 1433743)) (node (lf 1548443) (lf 1098963531162615828) (lf 1548443) (lf 1548443)) (node (lf 843811) (lf 1044936280431722552) (lf 843811) (lf 843811)) (lf 3178761)) (node (node (lf 12416360585) (lf 1144008871808598060) (lf 12416360585) (lf 12416360585)) (node (lf 7822338331541218279556) (lf 138004548419692) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1117020816129425608) (lf 3178821)) (node (node (lf 3154485291) (lf 1135017065582231616) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 1130537662861443182) (lf 130306155323589) (lf 130306155323589)) (lf 68727329169461) (lf 13086752798))) (node (node (node (lf 4764852231) (lf 117654187327555) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759956) (lf 1130537656016338952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549304248285167688) (lf 882802294994272292) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 2056435)) (node (node (lf 14027202701) (lf 100062001020968) (lf 14027202701) (lf 14027202701)) (node (lf 8389140541) (lf 1098963531296833558) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 7305793459875714990136) (lf 1876069) (lf 1876069)) (lf 3162391)) (node (node (lf 303139) (lf 954858784957300782) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 1130534360702631992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389500973) (lf 3277145)) (node (node (lf 11068532865973856010252) (lf 136347495694400) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040845511) (lf 6789149491433807593480) (lf 16040845511) (lf 16040845511)) (lf 139104664461525) (lf 136350381572136))) (node (node (node (lf 1188989884648439812) (lf 963864884028997660) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135802102669479) (lf 1098963530625744908) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 8781532974780047196196) (lf 2056403) (lf 2056403)) (lf 1148555360443678910)) (node (node (lf 29139004465157) (lf 963886874261880872) (lf 29139004465157) (lf 29139004465157)) (node (lf 8523341879) (lf 96768164585510) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 8560226106682844512324) (lf 15906676933) (lf 15906676933)) (lf 3309861)) (node (node (lf 810742502000967812) (lf 7822338320538517733428) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047094345) (lf 1130517868967493702) (lf 7047094345) (lf 7047094345)) (lf 8523735087) (lf 3285391)) (node (node (lf 1433647) (lf 954875277631717452) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 8781478916191355863048) (lf 14027432137) (lf 14027432137)) (lf 140204444672243) (lf 98960543318068))))) (node (node (node (node (node (lf 155653) (lf 107214598045750) (lf 155653) (lf 155653)) (node (lf 11142328850567594852390) (lf 1144026463994642508) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309215443) (lf 8707745983091911983112) (lf 16309215443) (lf 16309215443)) (lf 140204444672183)) (node (node (lf 1122439) (lf 98962489376796) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651925142) (lf 96767426281486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 8560226089090658467876) (lf 1810525) (lf 1810525)) (lf 8523849825)) (node (node (lf 14295408787) (lf 138546787385384) (lf 14295408787) (lf 14295408787)) (node (lf 17114325175) (lf 882796796832153638) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 9003083072441500418116) (lf 1892455) (lf 1892455)) (lf 3326247)) (node (node (lf 30239724216359) (lf 9371900851529957670964) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 1071965573368102982) (lf 128106595147973) (lf 128106595147973)) (lf 17114718439) (lf 3309941))) (node (node (node (lf 872488965) (lf 10939531328) (lf 872488965) (lf 872488965)) (node (lf 11879702701) (lf 129752774959212) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 7231952416195958210572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147509)) (node (node (lf 11610988677) (lf 138546787385372) (lf 11610988677) (lf 11610988677)) (node (lf 11511308769138242388008) (lf 1130504671472320532) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8523603999) (lf 7674728331454972461094) (lf 8523603999) (lf 8523603999)) (lf 3195139)) (node (node (lf 14429642887) (lf 1116987273641459756) (lf 14429642887) (lf 14429642887)) (node (lf 97926681079912863791333380) (lf 101166882185272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911047) (lf 3309881)) (node (node (lf 22542605918217) (lf 963870382258569270) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925323) (lf 1108013062084804712) (lf 1925323) (lf 1925323)) (lf 16577896691) (lf 3383707))) (node (node (node (lf 11074183301) (lf 112156629106755) (lf 11074183301) (lf 11074183301)) (node (lf 93089501971846011145191444) (lf 1130511267736879112) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 7674593214670058078230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641238713)) (node (node (lf 14026924173) (lf 900814488306286632) (lf 14026924173) (lf 14026924173)) (node (lf 2056383) (lf 1130494776001740822) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 936856486444400708) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 253979) (lf 7896026214343152943150) (lf 253979) (lf 253979)) (node (lf 12027736550504451858498) (lf 135251742646390) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 136355080077512) (lf 3162439)) (node (node (lf 11611234443) (lf 1117004865827602496) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 6125057697579801018376) (lf 130305886822541) (lf 130305886822541)) (lf 139104933028083) (lf 100066497314856))) (node (node (node (lf 11208302727) (lf 138549404860512) (lf 11208302727) (lf 11208302727)) (node (lf 31339772796967) (lf 738675560435449868) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608356753915930) (lf 1071953479344177188) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664527069)) (node (node (lf 936845489046913160) (lf 136347495432232) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 8389107757) (lf 96768030367780) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 8707755016679445807160) (lf 7852630117) (lf 7852630117)) (lf 3391773)) (node (node (lf 1368227) (lf 7822239241346715402292) (lf 1368227) (lf 1368227)) (node (lf 5436416071) (lf 1130517868833275972) (lf 5436416071) (lf 5436416071)) (lf 139104127590605) (lf 3318163)) (node (node (lf 130304007577765) (lf 1144052852273938496) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065159822) (lf 828759097586679816) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9150688575524852891828) (lf 918841537910636588)))) (node (node (node (node (lf 1106053) (lf 100066497658934) (lf 1106053) (lf 1106053)) (node (lf 131403519221931) (lf 9371909876321398472788) (lf 131403519221931) (lf 131403519221931)) (node (lf 1744981) (lf 8707754990291166740488) (lf 1744981) (lf 1744981)) (lf 140204310421719)) (node (node (lf 1006739467) (lf 109955995140124) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 1062934733740933134) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 9076734923155465437220) (lf 8389369933) (lf 8389369933)) (lf 1040449)) (node (node (lf 14295670933) (lf 1144052852273938472) (lf 14295670933) (lf 14295670933)) (node (lf 565315) (lf 936839992360697894) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 9003083073541012045894) (lf 7047274535) (lf 7047274535)) (lf 3457325)) (node (node (lf 88858040197222780681601030) (lf 1116991671688233012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035269) (lf 1130531063778312272) (lf 128107132035269) (lf 128107132035269)) (lf 7449976937) (lf 3277175))) (node (node (node (lf 2483134469) (lf 136347495456832) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 698139315229851656) (lf 12148170899) (lf 12148170899)) (node (lf 5839052823) (lf 9076861010750892507148) (lf 5839052823) (lf 5839052823)) (lf 8121147497)) (node (node (lf 918828891447050372) (lf 95663954444318) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16711622837) (lf 1130517865612050452) (lf 16711622837) (lf 16711622837)) (node (lf 794705) (lf 9002902911963730853926) (lf 794705) (lf 794705)) (lf 3285391)) (node (node (lf 10134659209) (lf 7822338316140471222316) (lf 10134659209) (lf 10134659209)) (node (lf 125907840344261) (lf 108863463579718) (lf 125907840344261) (lf 125907840344261)) (lf 15503777959) (lf 3506491)) (node (node (lf 57727112241161) (lf 1135007169977778230) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 1099008061853302892) (lf 59928820162629) (lf 59928820162629)) (lf 16309182643) (lf 10939072540))) (node (node (node (lf 1105927) (lf 963886881576763476) (lf 1105927) (lf 1105927)) (node (lf 103916265447589) (lf 1044920334828765192) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272585) (lf 8707745990788493377558) (lf 6510272585) (lf 6510272585)) (lf 1121531563521933496)) (node (node (lf 1712271) (lf 954862082686615592) (lf 1712271) (lf 1712271)) (node (lf 1400987) (lf 882790749182656534) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 936857585956028486) (lf 1990887) (lf 1990887)) (lf 3211535)) (node (node (lf 10478164998020038606868) (lf 963865983540789294) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14430052551) (lf 1130512370469748792) (lf 14430052551) (lf 14430052551)) (lf 16040960235) (lf 3293511)) (node (node (lf 8633859947400709554314) (lf 1117009263874179136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 7305649318299359805448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576181) (lf 109964249595944))) (node (node (node (lf 13355835527) (lf 139648916504672) (lf 13355835527) (lf 13355835527)) (node (lf 30239992635415) (lf 828747552983023628) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056413) (lf 7674674287159932289060) (lf 2056413) (lf 2056413)) (lf 1139548160517701820)) (node (node (lf 10134659219) (lf 954873077803057192) (lf 10134659219) (lf 10134659219)) (node (lf 16980091053) (lf 1130512369127571492) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 9076843020541638803512) (lf 7852564517) (lf 7852564517)) (lf 3359007)) (node (node (lf 29140078370853) (lf 954862082686713908) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 1130533261996294212) (lf 57729259986953) (lf 57729259986953)) (lf 1135037413930598604) (lf 3309923)) (node (node (lf 130303739076749) (lf 9150539933640156676168) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 1062946278210371592) (lf 5436448841) (lf 5436448841)) (lf 69826975031351) (lf 107213927219244)))) (node (node (node (node (lf 1335431) (lf 112161125400640) (lf 1335431) (lf 1335431)) (node (lf 131403519221903) (lf 1117010363385905238) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135043605) (lf 9002947931467330224136) (lf 64327135043605) (lf 64327135043605)) (lf 140204310192311)) (node (node (lf 24740957888523) (lf 136347495432220) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737953558569) (lf 1098963530759962638) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353237) (lf 936845490657034278) (lf 16980353237) (lf 16980353237)) (lf 1024097)) (node (node (lf 30238650327059) (lf 7896017206044386557996) (lf 30238650327059) (lf 30238650327059)) (node (lf 1614019) (lf 1062940781927301158) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 9076897092324469669996) (lf 7986798663) (lf 7986798663)) (lf 3506479)) (node (node (lf 100617059360903) (lf 963870381587300406) (lf 100617059360903) (lf 100617059360903)) (node (lf 936859236700815496) (lf 1130537660848177232) (lf 936859236700815496) (lf 936859236700815496)) (lf 7449944145) (lf 3187075))) (node (node (node (lf 4630814725) (lf 138551552344128) (lf 4630814725) (lf 4630814725)) (node (lf 16308920467) (lf 738675560167014408) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 7674584206371291693076) (lf 135804116164807) (lf 135804116164807)) (lf 66528306077753)) (node (node (lf 11745222795) (lf 136347495432222) (lf 11745222795) (lf 11745222795)) (node (lf 1564861) (lf 1130533258775068692) (lf 1564861) (lf 1564861)) (node (lf 827427) (lf 882806693846089784) (lf 827427) (lf 827427)) (lf 3350935)) (node (node (lf 12416376969) (lf 963864884700430380) (lf 12416376969) (lf 12416376969)) (node (lf 117111747289221) (lf 127555161251944) (lf 117111747289221) (lf 117111747289221)) (lf 108807751456828358694338600) (lf 3408193)) (node (node (lf 57728185999369) (lf 954873077803057216) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 1108015258960576620) (lf 59928551661581) (lf 59928551661581)) (lf 68727597867061) (lf 117653515821084))) (node (node (node (lf 4764803079) (lf 1144030866671910996) (lf 4764803079) (lf 4764803079)) (node (lf 134702322458773) (lf 1071941932593037320) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120967253) (lf 7674593222366639472676) (lf 8120967253) (lf 8120967253)) (lf 1040507)) (node (node (lf 14026907785) (lf 100059853537320) (lf 14026907785) (lf 14026907785)) (node (lf 4362575925) (lf 1062934734277804054) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 1099005864239333480) (lf 1925283) (lf 1925283)) (lf 3195157)) (node (node (lf 10551960982613777399830) (lf 1144009971319963694) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 118210990497927) (lf 1062950677531951160) (lf 118210990497927) (lf 118210990497927)) (lf 1941613) (lf 3424599)) (node (node (lf 11068532865973856059428) (lf 1117010363385823296) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040730823) (lf 8781388844198808289288) (lf 16040730823) (lf 16040730823)) (lf 136905641205973) (lf 116561319460904))) (node (node (node (lf 1122313) (lf 6442696732) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 1130531059214909452) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056415) (lf 7305793448880598712356) (lf 2056415) (lf 2056415)) (lf 115457101795695841518534718)) (node (node (lf 1220629) (lf 1135017065582231592) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 1062939682415673380) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 8560181070686570725444) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 99517413499013) (lf 1144013269854847028) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028805) (lf 1130537660042870852) (lf 7047028805) (lf 7047028805)) (lf 9298226494919463764140) (lf 3309929)) (node (node (lf 8707709976289488486540) (lf 1135017065582428232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432137) (lf 7674674271766769500168) (lf 14027432137) (lf 14027432137)) (lf 113038991888536552793096246) (lf 95663954616366)))) (node (node (node (node (lf 1335443) (lf 116561319460928) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 9372062999808240975958) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269653364932) (lf 7674584201973245181964) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9150697582724241866934)) (node (node (lf 9887652997285959254020) (lf 112156629106716) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 66524816023605) (lf 1130494775867523092) (lf 66524816023605) (lf 66524816023605)) (node (lf 8523620447) (lf 1098975077242667046) (lf 8523620447) (lf 8523620447)) (lf 991297)) (node (node (lf 10256777044238822162438) (lf 900814488306450476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1613893) (lf 1098969578946330662) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 3424567)) (node (node (lf 1035923583015338118) (lf 1144014369366474806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328511995280900106) (lf 1071984265065775208) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 893009) (lf 3416479))) (node (node (node (lf 13221568645) (lf 918844286085726280) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 138000521560072) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 9076861015148939018260) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121032761)) (node (node (lf 11745222791) (lf 963886874261880862) (lf 11745222791) (lf 11745222791)) (node (lf 2056381) (lf 1130537656821645332) (lf 2056381) (lf 2056381)) (node (lf 942187) (lf 1062950678941237304) (lf 942187) (lf 942187)) (lf 3211529)) (node (node (lf 1515657) (lf 9372080991117006307372) (lf 1515657) (lf 1515657)) (node (lf 8412634141899923931268) (lf 130853696135278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136355080093924) (lf 3195205)) (node (node (lf 3020251147) (lf 1144024264971190336) (lf 3020251147) (lf 3020251147)) (node (lf 114912724033677) (lf 1108016360619688046) (lf 114912724033677) (lf 114912724033677)) (lf 112434676557187077582389332) (lf 117653515821086))) (node (node (node (lf 2617434119) (lf 1144031961552699427) (lf 2617434119) (lf 2617434119)) (node (lf 9002839869819446395028) (lf 1107970729612066824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549304248956272712) (lf 891809494249029668) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 2056427)) (node (node (lf 1450121) (lf 1116992771199516712) (lf 1450121) (lf 1450121)) (node (lf 4094074925) (lf 1130537656955863062) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 7674728341350577111096) (lf 7315726437) (lf 7315726437)) (lf 3211543)) (node (node (lf 319523) (lf 963865984212058158) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 1130537659237564472) (lf 1646665) (lf 1646665)) (lf 7315497005) (lf 3293529)) (node (node (lf 97318390292645) (lf 138546787385408) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040648847) (lf 7674593206973476683784) (lf 16040648847) (lf 16040648847)) (lf 139104664461493) (lf 138551552344104))) (node (node (node (lf 9740205152082650513412) (lf 94564442800156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135802102669463) (lf 1107970729880502284) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728667) (lf 9002893903664964468772) (lf 1728667) (lf 1728667)) (lf 1148555360443547838)) (node (node (lf 46731190509573) (lf 1135023662652096552) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228243487) (lf 96768164323366) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 8707800059272789360708) (lf 15906676901) (lf 15906676901)) (lf 3326245)) (node (node (lf 1026919682631049378) (lf 918833286473154612) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436416009) (lf 1044943975603830854) (lf 5436416009) (lf 5436416009)) (lf 13503584176538450182190) (lf 3342703)) (node (node (lf 25841409253391) (lf 9298113888429124780108) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167571) (lf 9002839845076273135624) (lf 5839167571) (lf 5839167571)) (lf 136905775538391) (lf 107214463828020))))) (node (node (node (node (node (lf 155655) (lf 963870386754863158) (lf 155655) (lf 155655)) (node (lf 11142328850567594852366) (lf 963886874932985940) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134419) (lf 9002893888271801679880) (lf 14430134419) (lf 14430134419)) (lf 136905775440087)) (node (node (lf 1122437) (lf 100059853537308) (lf 1122437) (lf 1122437)) (node (lf 9076626847213796245654) (lf 828747553117241358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 8707800041680603316260) (lf 6510321693) (lf 6510321693)) (lf 8523849793)) (node (node (lf 117110136283283) (lf 139646433230888) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325167) (lf 1130511269750145062) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 8707800060372300988486) (lf 7449944167) (lf 7449944167)) (lf 3457321)) (node (node (lf 25841275035655) (lf 963869282746941492) (lf 25841275035655) (lf 25841275035655)) (node (lf 110514274869385) (lf 1130534361642156102) (lf 110514274869385) (lf 110514274869385)) (lf 140203773452463) (lf 3342709))) (node (node (node (lf 1409359877) (lf 6442999872) (lf 1409359877) (lf 1409359877)) (node (lf 11879694508) (lf 698134917183275016) (lf 11879694508) (lf 11879694508)) (node (lf 1098999269653250196) (lf 7674728317161321299980) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 66528440393785)) (node (node (lf 13758472325) (lf 139646433230876) (lf 13758472325) (lf 13758472325)) (node (lf 12416639157) (lf 882790749048438804) (lf 12416639157) (lf 12416639157)) (node (lf 1827031) (lf 8707745999584586399782) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 14429905047) (lf 1135001672419377196) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115941660810297348) (lf 138001058758712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911015) (lf 3359035)) (node (node (lf 57727112241189) (lf 9150548930943806783542) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663115) (lf 1130538761970434152) (lf 1663115) (lf 1663115)) (lf 16443662547) (lf 3408255))) (node (node (node (lf 13221666949) (lf 112163273048140) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337380) (lf 891797947497889800) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272597) (lf 1044931880640380950) (lf 6510272597) (lf 6510272597)) (lf 136905708437736)) (node (node (lf 1171593) (lf 918828887084204072) (lf 1171593) (lf 1171593)) (node (lf 1466539) (lf 96767426347030) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 1062957276011003972) (lf 1876163) (lf 1876163)) (lf 3178765)) (node (node (lf 1269907) (lf 819750796135940142) (lf 1269907) (lf 1269907)) (node (lf 12027664485213765386246) (lf 138005219508342) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1925227) (lf 3211591)) (node (node (lf 15772000427) (lf 1135019264605519936) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 792723703497785352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905641320661) (lf 10939269160))) (node (node (node (lf 13355786375) (lf 138546787385411) (lf 13355786375) (lf 13355786375)) (node (lf 31339772698647) (lf 747682759690207244) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 1098975077108449316) (lf 1827037) (lf 1827037)) (lf 1139548161054703836)) (node (node (lf 1204243) (lf 138546787123240) (lf 1204243) (lf 1204243)) (node (lf 8389107741) (lf 828752501791981604) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 9002902921859335503928) (lf 7315693637) (lf 7315693637)) (lf 3440925)) (node (node (lf 1400995) (lf 819754094670823476) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 1044942876092203076) (lf 44535120453641) (lf 44535120453641)) (lf 139104127590573) (lf 3514795)) (node (node (lf 130304812916909) (lf 7822338331533634011208) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071978771065127054) (lf 882802293115224072) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9298262528114529304756) (lf 963864884028997667)))) (node (node (node (node (lf 1204357) (lf 100062001127478) (lf 1204357) (lf 1204357)) (node (lf 105015240155303) (lf 1117009263874277460) (lf 105015240155303) (lf 105015240155303)) (node (lf 7852433477) (lf 9002902895471056437256) (lf 7852433477) (lf 7852433477)) (lf 140204310421687)) (node (node (lf 5033271307) (lf 116553870213148) (lf 5033271307) (lf 5033271307)) (node (lf 35737953558581) (lf 1130533258372415502) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241755165) (lf 9076861023945032040484) (lf 6241755165) (lf 6241755165)) (lf 8523620417)) (node (node (lf 117110136283269) (lf 783720897457799212) (lf 117110136283269) (lf 117110136283269)) (node (lf 581699) (lf 1130517866820010022) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 9076861048134287851600) (lf 7986864231) (lf 7986864231)) (lf 3359023)) (node (node (lf 88859811084653856798556166) (lf 1135006070466150452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 1062963871671484496) (lf 114912455598217) (lf 114912455598217)) (lf 909421) (lf 3309943))) (node (node (node (lf 4630618117) (lf 136352529055808) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 1130484879457419272) (lf 16308936883) (lf 16308936883)) (node (lf 7986667543) (lf 7674584203072756809742) (lf 7986667543) (lf 7986667543)) (lf 66528440295481)) (node (node (lf 1171471) (lf 963870381587218462) (lf 1171471) (lf 1171471)) (node (lf 136351858475188) (lf 1044920335634071572) (lf 136351858475188) (lf 136351858475188)) (node (lf 843877) (lf 8560226090190170095654) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 12416376981) (lf 918828888426643500) (lf 12416376981) (lf 12416376981)) (node (lf 112713432342661) (lf 138001998282822) (lf 112713432342661) (lf 112713432342661)) (lf 1908841) (lf 3522875)) (node (node (lf 31338833158153) (lf 1144014369366736950) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 1130537662727225452) (lf 44535388872717) (lf 44535388872717)) (lf 9224480056519836713138) (lf 10939269148))) (node (node (node (lf 1006706695) (lf 116559172075604) (lf 1006706695) (lf 1006706695)) (node (lf 101716973625493) (lf 1130531058946473992) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967255) (lf 9076861016248450646038) (lf 8120967255) (lf 8120967255)) (lf 136905708339384)) (node (node (lf 14027202703) (lf 963869282075574312) (lf 14027202703) (lf 14027202703)) (node (lf 2056363) (lf 1130511268676403222) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 1062958375522631750) (lf 1892547) (lf 1892547)) (lf 3244303)) (node (node (lf 10478164998020038606860) (lf 95663954591790) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503794375) (lf 1130517868027969592) (lf 15503794375) (lf 15503794375)) (lf 16040943819) (lf 3342663)) (node (node (lf 1417261) (lf 1135023662652096576) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 7674584199774221926408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104933028069) (lf 112161125400616))) (node (node (node (lf 11208417415) (lf 139646433230915) (lf 11208417415) (lf 11208417415)) (node (lf 65424633159703) (lf 882790748511567884) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 8560118002699601379364) (lf 1810587) (lf 1810587)) (lf 9335178535360133824700)) (node (node (lf 14161191059) (lf 963880277192015912) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 936838892849070116) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 9076861034940148318264) (lf 6778560549) (lf 6778560549)) (lf 3408159)) (node (node (lf 24741763391493) (lf 98962489475124) (lf 24741763391493) (lf 24741763391493)) (node (lf 5436416069) (lf 1071964473856475204) (lf 5436416069) (lf 5436416069)) (lf 1135037413930598572) (lf 3178857)) (node (node (lf 6936768500368374268044) (lf 9298113886230101524552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 1098975075229401096) (lf 6510223437) (lf 6510223437)) (lf 113039213253971786519593046) (lf 95668450885678)))) (node (node (node (node (lf 1597575) (lf 112155286855744) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 1135024762163822678) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 9003074032256896827400) (lf 117112149942421) (lf 117112149942421)) (lf 135805189939383)) (node (node (lf 42333143932939) (lf 138546787123228) (lf 42333143932939) (lf 42333143932939)) (node (lf 66524816023607) (lf 698140415546802196) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353229) (lf 1044931881714122790) (lf 16980353229) (lf 16980353229)) (lf 1024065)) (node (node (lf 47830836371475) (lf 810742497369554988) (lf 47830836371475) (lf 47830836371475)) (node (lf 1630403) (lf 1130533259983028262) (lf 1630403) (lf 1630403)) (lf 7986798631) (lf 3391797)) (node (node (lf 127005875364007) (lf 100062001102902) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 1130538760359821392) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 909393) (lf 3219847))) (node (node (node (lf 9463472261) (lf 139648916504640) (lf 9463472261) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 747682759421771784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068487) (lf 8707601874500905631764) (lf 135804653068487) (lf 135804653068487)) (lf 8121131065)) (node (node (lf 1171595) (lf 138546787123230) (lf 1171595) (lf 1171595)) (node (lf 1548467) (lf 1071941933398343700) (lf 1548467) (lf 1548467)) (node (lf 942183) (lf 891813893100847160) (lf 942183) (lf 942183)) (lf 3449251)) (node (node (lf 1220745) (lf 1116987273641721900) (lf 1220745) (lf 1220745)) (node (lf 125907840311429) (lf 138004279984232) (lf 125907840311429) (lf 125907840311429)) (lf 136904835915977) (lf 3473729)) (node (node (lf 10920940896786378424328) (lf 109957605818432) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 130305886871749) (lf 1130538762238869612) (lf 130305886871749) (lf 130305886871749)) (lf 66528305913909) (lf 10939531292))) (node (node (node (lf 1543626759) (lf 117654187327523) (lf 1543626759) (lf 1543626759)) (node (lf 6936804533563976614036) (lf 1130534357481406472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449786155080) (lf 8560036937906308562980) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 2072827)) (node (node (lf 1450125) (lf 900819985864507432) (lf 1450125) (lf 1450125)) (node (lf 4362575917) (lf 1130533258909286422) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 1099008063262589036) (lf 1990819) (lf 1990819)) (lf 3277077)) (node (node (lf 10551960982613777399822) (lf 9371846805035894243374) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503909063) (lf 1130533261190987832) (lf 15503909063) (lf 15503909063)) (lf 68726792478797) (lf 3178841)) (node (node (lf 11068532857727317475340) (lf 1135024762163740736) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027382927) (lf 9002749773083725561864) (lf 14027382927) (lf 14027382927)) (lf 136905641205941) (lf 117660831105064))) (node (node (node (lf 40134925950983) (lf 4295295004) (lf 40134925950983) (lf 40134925950983)) (node (lf 105015777091751) (lf 1062934733606715404) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826971) (lf 7674728330355460833316) (lf 1826971) (lf 1826971)) (lf 140204310388927)) (node (node (lf 29139004465171) (lf 112156629106728) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228309039) (lf 1071946881670430756) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 8707755023276515573828) (lf 15638241445) (lf 15638241445)) (lf 3195173)) (node (node (lf 125906229502117) (lf 7822320306140008218676) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899512329) (lf 1107993270875504708) (lf 4899512329) (lf 4899512329)) (lf 1135037413527748780) (lf 3342697)) (node (node (lf 8707709974640019669132) (lf 9298276015816687157320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712333) (lf 8560117987306438590472) (lf 1712333) (lf 1712333)) (lf 113039213253971785714155574) (lf 819754099167117364)))) (node (node (node (node (lf 1597587) (lf 117653516083264) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 1135043453861691488) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990909030104334484) (lf 8707601870102859120652) (lf 990909030104334484) (lf 990909030104334484)) (lf 9372058511608756486326)) (node (node (lf 9887797121270128132100) (lf 116554675683356) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524816023593) (lf 96767426330644) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510338079) (lf 7674674288259443916838) (lf 6510338079) (lf 6510338079)) (lf 794689)) (node (node (lf 12282159251) (lf 954857684640202796) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 1130537658029604902) (lf 46734412161093) (lf 46734412161093)) (lf 15638257863) (lf 3178809)) (node (node (lf 1035927981061849222) (lf 9150485880549023481910) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679563) (lf 1130534363923857512) (lf 1679563) (lf 1679563)) (lf 860241) (lf 3441021))) (node (node (node (lf 10000375941) (lf 963880284506996808) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 828747552714588168) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951382) (lf 792723704437309462) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905775554793)) (node (node (lf 9597722761) (lf 136347495694366) (lf 9597722761) (lf 9597722761)) (node (lf 1564851) (lf 1107970730417373204) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 1071957878195994680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227913)) (node (node (lf 101165137297544) (lf 810743594733699118) (lf 101165137297544) (lf 101165137297544)) (node (lf 8412670170696942895236) (lf 138004682637422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108541542600) (lf 3260741)) (node (node (lf 3154468875) (lf 954875276826345536) (lf 3154468875) (lf 3154468875)) (node (lf 130306155323533) (lf 1130538762373087342) (lf 130306155323533) (lf 130306155323533)) (lf 112434676557187077582258228) (lf 10939531294))) (node (node (node (lf 4764917767) (lf 1144031966183538774) (lf 4764917767) (lf 4764917767)) (node (lf 9002857884217955877012) (lf 1130538755527983112) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549304248956256328) (lf 936845490522816548) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 2072701)) (node (node (lf 1712265) (lf 1144014369366392872) (lf 1712265) (lf 1712265)) (node (lf 4094074909) (lf 1107970730551590934) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 8707746009480191049784) (lf 7852597349) (lf 7852597349)) (lf 3277079)) (node (node (lf 352291) (lf 1116988373153349678) (lf 352291) (lf 352291)) (node (lf 4899528773) (lf 1130538758749208632) (lf 4899528773) (lf 4899528773)) (lf 139104127639757) (lf 3342681)) (node (node (lf 130303739125925) (lf 139646433230912) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065159878) (lf 8560036922513145774088) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 139104664330421) (lf 94568939257900))) (node (node (node (lf 9740205152082650513412) (lf 95661806960668) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968320663) (lf 698139315632504846) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 7674737337554715590692) (lf 2056395) (lf 2056395)) (lf 1148555359906676926)) (node (node (lf 46732801187861) (lf 1117010363385823272) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341871) (lf 138000521805862) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 9002947964452679057476) (lf 16443547845) (lf 16443547845)) (lf 3162407)) (node (node (lf 1026915284114751620) (lf 954862083492184116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1130531063107223622) (lf 57729796874249) (lf 57729796874249)) (lf 17114718443) (lf 3482023)) (node (node (lf 34637770711055) (lf 963882476886474828) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 7305793433487435923464) (lf 14430150867) (lf 14430150867)) (lf 136905775538359) (lf 98966986031156))))))
set_option maxRecDepth 524288 in
private def p23654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ec0408c8d0d7610bc3ca86db023a03a4726c13918690c961928c869c97103c2098c771b4230d2724c6e50ddd0c960b283250ea9391e28f831706b618741c285a518ee38fc6454e45874a154a192c51f04c618ec2fb8c41064a31dc1c2868e864b00ac19280831b5b36b439e468f862e049c1ad4325861a00ac19383250822020c20683b5186a1b0c60e80ed0eca00fc39282a1047204422fbc26300a2020435e86c50d861aec3cb87310eca1e5439e875f0f221c9436d82a3054208e471e8e43191a10bc22e868f0be717dc25b85f29c87147c18b860b1c8318fc1ad8c8b070a31dc71fc02b1c2d38f6028828d00ea38fc63b830d00560c9c1928dd3081a10441da8c8d186a3074217803f1c7a047271fc1130a3e0c5c1c2835b085204fc22d811d008e103471ec0e70221374e01583271c2e103464584f31ba538ee1c28c769c4f389c6424e3982ba14640c84e378a4235aa71ac5151b8538ce0ae82671b6336c40404e31861e057428c81910696098c717c4290c39371e63f8055191a371c7144e2d8e9a38740c74e2798fe389c62a805501021b14398874f1b7938ae15588fe9c4f31fc02a80810d8a1cc43a78e29191a14840b28e27188209fc0cf4e29861e1454215834a9c4f31fc02a80810d8a1cc43a78347861e10b41a34e2584263592711c6390a6938862cc8c869c3f04e46364e1d8eca1c0a6eacdd50e75134e269858a9c37137429a4e198a6a36ec6cd876e9c23009c7084e17861a13ac70ac40f064d384e36287310e9e36ea708c12b1869368e187834688870c5c1c38da2888311042388442812301cc2968387062e0d6c0988aef01210cee1ff843e8123129c01e8165087e11e420383ff0176008419d81c901460242707c5a509fe1362706c1371869382e20883269a2f0c5468b4e0980a20474002807e9c0f09bc6fa4e058052009460e4e038a2a10c41a54e019bce01546ffc77500fe37f63b286c2851314a4033835a850f0a1c15f82889bf713cc32285409bf3015c046800a9b23056c6c84df582ba37d2380c7011bef1e2c3674df58a1a01740c84df38b4a190430e42618ef61b7a12ec261056e09726f8c4a7069a10ea3aac0730ea937be25f85ef0ed61e5c3c44d37860e34da6f6c38d0d3313d429d46878d0e1a64347890c8d0f241434389069bd711b423383050cf935a63028d689bd3058c020817a8aef0e7c1f045738aee130c2b9470d8efe1c326f3c50b0a6937960dd82069bc7105c2414de18a9a162a6efc3030501377626084c30b15376e27d83c50aed376639887769baf13ec3d04dd58f2a1d146dd417182b600b40e881709ba716942f247398a560682397c2b30e721cba38ec7930e39374620085ae9b9f1d1c6e6c7970f01372e0b381c5004137266dd8dc79b4a02026e2c62514b1370e02a8da89b8309a40c84dbf802a13626dec5191b770c3c1a44db9861e01841a54db78df21e0e3bd87829b6b08ac1694db382ca149c26c4db1832236be3b486ba8def01f437b8dad8f2e1af26d5c7690edd36a618783491b4f01f46d2c7450f2a1aea6d1c03d067d16a626c865b0b52120a6d0c047067d367e28d853c9b3b0c341924345861e0d126cdc7950e89366623784810791365e13488d69b2b056c0b845a78cb6169a6c9c30d09c20dc419245a78b4e120a6c8c23d09c600c40b94d8f89c20dd429a471f85421bfc3ca871e9b1b177c3354d8b89260cac1e44d898cb212a430a867c9b0f176c2e584d89b0b195c24a85d10cdd360e35b86f09b031a0c3488a209afb35f46bfc9df0d0627726bec68d14471a5c511466d892e19b233fc3a50cba12ac2bf867f0582154a6bdc6570cd619b42d284f909b135e60b1803b0a0209440c046a780161a9c3524d778cb217ec33e84710b5d35d618386809ae713d419c4d7189ee14fa6b7cd470d8135b627181709ad7059413c819e9ad30c146934d6782ca14b40ce4d6582ca14840ce4d498bea12c429a4009801200046a44d6384660b4a6b0c4930799357e2ec864c9abb0c5c1c4851f06b5356e108819c8eb7354439046ad8d5a1d6c22d46818cb21a02391c77b0e452a4e18a8a929ab30c540b1804900412a4e1a083f5067d1e1624984828dab001c00086d48d631ac43c24a9195262a442414d578a06012419e4d558eca1d026a9c16503311b5608086d508b535463cb86f68dfb10a422d46b58d6a1bf26a7c0211a9b05240484d4b841e082c1694d4989c214d469283269a8f1dec3ad4981848226026a0c3d71a8135160b2819e9a87196433f4d4187aa087a69fc52b033d34f60b281a08217041408580209a772cc41eb8b2c9a73124c20f4d378cb212ac2c4867e9a6b059429681a09a571cfc36bc77b0dad1b5669586d49a67195c3364d318f2e1cf23aac52d033d1c2e3ce870a8d6f1adc3aa4d2f88b634b639e8d2b8f2e1d62694c7190f261b9a375c4bf0dd61cea693c6590cf5349639e87970ee11e862a6856e8a8b1c643c9879e8a87150c26085448d731ae43d04d2382ce05a41694d21838607d268fc7350dcb1e7437247178e6a1e7438b431986320c6c2414d1d8456346e0e182e905a534660a184910299345e27f833e8ed31e5437f46a38d461da425f47138efe1c4a387c7a50e1d1e6e3ce879a8ecf1ccc376c7a50dd91bd63b386f48f471e943d146eb8f2a1da235cc6b90dd5) (q (ReplayFast.packedGroup 6 0x31dc36287310ebe370463f83851c9537061058001095e370462a80531c25370600086c50e621d3c7298c7f00aa36ea6d0c5fb09b120461058621096a12c425784e509ce322c63b863f0c8a0c546468c6d00021b1436187310eca1d3c3c88703064a31fc1c2881118aa014c6e0481182ca14841ad84291c8217d2192c0551c51082e1058e3d064917de2578dc2864b31fc02a84af1b91082e26d8c8709ce31dc105851f1b41082e63f820b0a3a371a105c055190e139464580010d8a1cc43a78e29191a169425984af0d8a1b0c39887650e9e1c0c1a58e31085210b42fb8c5483273214192820b09e2064c1a48c6d0c8a322c3be8c5500a6398c63b881118fe147c1c2853e9023082c0c98e2f191a0d24636877d18aa145c02986451916168c3108e29085620443a6851b0eca32243c786730bdd204610581931c5e0d24636877d18aa317c646851700a605743228c8b0b4618841878e2908561d1c3a687450e921e5c3b287950f161dac3c786bb0d9e12fc2f785f50a8e19c433981851912000e2c58215000630ba3bec1650a42204225ec0511cc50d267178c8d0c4213c40d48c5518be0594290819f033a389413181fb0422322429f8c2f0a1e013c1a48c7f070a31dc015807b0d8a1cc43be87910ce617c425e857c9c5f13c428e864318da06a41a48c5518fe05940cf827f1c86310429f873d00a20e143cb8c770d7a00ac03d4193841613c472c8192855f1cc43c84193841638bc64684f100ea31fc02a85150d1e133c290851b18aa32240d48c6d18be150c1ca8e290e9a1d143b287950e061aec0c982af00f6008c0138e05186a0f140868340832705741318193040239be0658c2e8bf314541878e0308621d342fc8e618eca1e3a717c4f11c2b147429e420b990e38bc28f8e610c42082c6468e1518aa06a463686451916168c330874118ee39b61c284f50a7d1d06015840f1c2e16f4358c6b10e81385670a8c869cd70e14732c4f51c8b147c29f420b8a3e0c5c578864318da06a462a8c5f02ca067c0ce8e250c1617fc105835b0a72391426c4e619c5e147c7348c770056399462a80530a7a13cc7308c8a9ccb38bc28f8e649cd3147c733c3850d3139960b2819d18be0844617804f0a7a13d42798c771916398e0158e619c2e396e6d6807a9cb3147c29e4e2f990e31fc1878e2f0c42396428285210a36147462a8c89191a05740d4854918da1914645842b0ce6168c6f74e598c4201541a48c6d0c86191472c8c8d1916315428a8e290856168c33087470e9a1e5c3b287810f1e16f42fa841304de38ec61a434980aa0c3c0d48c5518be05940ce8e2503f608446448c2f0a220d243a287490f2a1e2c35d86cf000701ec00180b29c5f31fc6438e2718da396462a8e2f099a130428d851d19121524646851902ba01541878e290e8e1d143cb87950ed61aec25f807b0b4600ac0138c8b18ee30d472bc41b04a61792717c0551c5e323471487450f2a1aec72d4e2f9cb2315428c8e5700aa38bc72dc07b005614f427a8c769c5f0c3c36287310e9e396c717834a9caf098c02a8e57188209f46468e290e8a1e5435d8e5f80f6009c0978c349caf0154187842d1cae0d2a72ec7471b79396e262853c9cb3015418781650a4235ac0cf8c4104c609ec6468e030862395e3a2874b0f2a1dec35d86df000b01ec002811c9cab00640564e278352315470acc5f1c4a163c6444325990a0c942788e271c7a188472a8c6d0c8a322c72b8c5500a6020435e86c50f2e1cc439e875f1c29395e28f81651021395671e862109e2000435e86c50d861e5c39887650e7a1d7c3818e5518aa05740298e15191618fc7238c8c9c2b147c725838518ee0c340158e149c970c5c1ad8e4b0df9395628f81651caa067a725c40d1c95395671e8e5302ca000436187650e4a188428f826305460674181867b991a2bc462f8e25191219ec339869f120d394e0b280010d7a1e5c39e851f1c86067a728c15d00a6391e28b8dc09c83098c0cf40838a9a15c2000c0810002020a71ec51f0d1d36861c2853a933f09ec0cf48118556067a347c4f10a7917de30e827f18810c966428c871c4e0c5c1928c5500a617dc63680810d7a1e5c3c08da11022190c3228c8d1916168c33085bd081a103c2098c770d1e30d2408cda10d7a1e5c39e899f102223ca6d0c6bd0f2e1cf4310899f1b4220461c28c77061a00ac1938411102230d4646826f1c7704bc6204da18a3e368464686251bf6322a6d0c62110221a6463b4811861a20424cfc05302ba1af436187970eca1cf438181910972145c6468543070a31dc408c02b064e385c2088dd31916094c61a45f780a6147c18b80810d7a1b0c3cb87650e7a1e0438187250c7617dc408826704d2310464684391c8120460ae831703220a8425b8517191a18fc6458661048216f461a840d081e31dc347c38509ea36822fbc5f700a6020435e87970e7a1b0c3b287030c761c943478c41102209a464684391c8d2046029815d03222044150899f0a2e08e41c28c8d1ba631da347c05301021af43cb873d0d861d9431d86bb0f2a1b6c39286c50e621d7c13382a1047238f22fbc05301021af43cb873d0d861d94381863b0e4a057428f82630bee06441508c410972145c11c8c8d1c861a3c6e98e3a9c9f10e462043258a3e05941928c6d1ad631040cf805104c6) (ReplayFast.packedGroup 6 0x18a001cc850e4a147c18b800306ba31b40488c5502ba0cfc033835b0852371c1e186211b82136c27a84f309e231dc6458c87061a103c62f8417191a168c31385170bea1e243cb876b0e7a1e0425f83290aae16f2313c02f01a6307220bc09118aa31b46428dc109e6322c27a8c77081e0f0c392800306ba147c18b833f00ce0d6c6e3860b026e105a21ac4930841105e6458c6d186a0974211824112c90f0e63686d9191618dc642833f078613d43ab43c38ef21c9219fc725062e0f0c0068c85179e000c1bb8c7709ea0d7419f833d092631b40388c41012231541338af115de0e7c21a83db0906105c09f44358352014c0ae8c890a26064437f87950d76317c06b8e0500f10f0e5e7809118aa31b464287250a3e0c5c001835d15e22bbc1ad84291b8e129c1e18c8b0c4e323421c843506ee31dc27a813f008e0cfc19e841907cd0f0e636809118aa1c946428bcf07861c9c0d480530c7e32346e986ff0f2a1aec03c4779990a147c001835d0a75189e0d480530a2e189c72c46d98e4a000c1ae8c850a3e38f2048cc6d190a1c9428f831700060d740b2807306b61de43108e4d033a067c3058c8d1cbe322c2d18137186a09040488c35191631dc38f8787024e1cc462086d91439397e64287250a3e000c1ae84f30a7d39365e78e31990a000c1bb8c7709ea3702717c2631cb9370664287250a3e000c4c0c35d0a7d1de6392800306ba321428f8c6d0e4e38c42a084f3191618dc3abc13713011c9e3928c8500062f3c1bb8e2e8e4b31fc001836b1c990f9e1cf848287c70f8c23983e68e3f13ac20a85c08d9706a4134871f1ba512f605984b98f2a1b2a0c6c78b0ef1018e001835d0a863212002c7a50e4e0aca001cc8500060134031807300e2019c62a8c41179e063425c86210c8619146468c8b04de145c21785a30bea1e343c8877b0e621b0437080048973019c5e780711882147c25e853c831b01cc62a815d00ce2f3c0388c41009a31b40d482670972063437f85ef8f2a1aec00044b980e2019c0398c55179e31b40d4804d097231042f78517191a18fc09f8c8b04ce144c64484b7095e188428f81fb0e4a18141a888d68e4b019c5e7800d002e2bc4577858b09860e942a6835107b6321c330874118ee0cf419f84931bc517be0d48e328973315463681a91882099c2f784af0a2e32347348c77005601fc35e86c30f2e1d9439e87030e4a18ec25c45ef8352099c0ae851f03221bfc3ca86bb00fe00ac2f740638006018c09e8756943b03a4080c411006604023abcc850eae000a3c7c41308b51d5e63f875718aa14645e780631b8218843218645191a322c192842b0b461d343b2878f0bea09bc50e4dc180c604cc3ab8c5500c601346208c7f0a320c3c216834b0e961dec36f8139186a03a408e826f191a14746e0475780c601bc6208bcf18fe397c31086430c8a3234645842d0eae0c92706c0271cc5018e63f8e6100ca315428c8c6d00c63104133830f009a3832731ce6300f5399e27880829cc71b14398874f1b4539865e78c7f009a39840378c55025631b40d48c350327009c0c94e6198fe31045e7804d085a317c6d187450f2a1aec03d80d71c09397e2908dc0897b13d42798c77097a322a3aec30d0eb9260663b8c35082231b4645825d0846260272ec1650ea939666e985a30bea0abc3824e538c160a1a213c68508ad108e2118469084d1d76208803308b61d643ae87970eca1cf43c78327096217d270ec0611c393836216834b0e961dec36f811d01d23832727c60b0881000e0018e4d9c862f3a725c315067d391e23c84730875390e06e8c5e9c831cf43cb80611cb938f627985409c63148434cc3910d3138be7348c76896b12d42578e2784ce064233dc315008619ea70ece290efa374a3abc7450f2a1d5c22d84131c9937861cf83e49ba7057472345f38ce617ca1e1c3c31c09371e13482671c9e323250ec133188118a63148a1c8dd715243754dc18a7a150c27a83949b6303a408e43c38a3e0c5c5788aef004600ac0138c77186a13d41c2833d067e0f0c1dc835b082e083a6d3c2111ac9204626784d100411df670e874c8d9f0c5c2788043070a19ee1e2833c8973014c0ae851d03220a8425c82391ba617be7338c76869310d424142a3827201fc0138c34841f129c24141939b4e36f2040c5111b75000e6428193095e12c426d8081041e18841518c8d1022321c1a48c6d0c8a1df46458c5509d6014c63b80030a3e146c63f8c891c5210ac339867a8007317c029853f070a31fc714842b0e9a1d143a487650f2a1e2c3c786bb0d9e17d42f781850ce219cc644854d00052046107808109ca322c3228e2718d90a8e10780810c7e38bc64584e5190d083e26d8e59054602041078c55035231b463f8c8d00a612c42578e2908561d343a287650f2a1e3c35d8811191a014c1378e5f1881204631485f48cf71d3473085ee8547136c70a420f89b6082e290853c810312d425884af041618844088c871b8232341078c5500a60a8c63686451b8e322c18b851f010213ac36286c318ee1cc43b283850f221c0c1ad818f085207ec2f786710ce6378464442a380a609a46d8420f8416083c3be8c6c841f370410580010d861d94392852102ca188462f8d65041e067c131867b0545372634585ee9b83082c31084db0a3a18fc64584eb0002))) (q (ReplayFast.packedGroup 6 0x5c627481708ef301846de466d8cae19b23bbc1b11b211d7e18a8d728eab01bc6b5474d8a4235c2079c14701e516be32d85ae839b059c0e646798cb219e233ec6590cf906760b2819c833705940cd418182c606020bec16302f905fe0b1817e86830c541a045538cba154a335c6570cd519a632b86688ccf195c333435b862e0d6a11bc169046d102e18d840a82f7058c0bd466f8cae19ba19ec31506790ce618a8338832301bc0c840918956024219fc529067d1d160378e368e7301ac6d34727860a3622382c0731a691bfe18a8d56877b0ef419e46e18042133c0ce46df89721cea157c375055d000e721800283f301940b28d5a83e707cc15c81f88db711ac1f246d99c2e34b422f435586ea0d52361c03306a91a962a6856c8cf713ec33d45f3860634722f8c7310e0917be1cf83cc84ff09bc13f44178a9a1362157c0331b1e34941aa427f823a17d415786e0833306ac3178dd31b5614d20c8c16504fe34fa001c003179e06440da8c6d0332015436c8c7e8333105c0c88bcf000606d463681ad18aa066403981a1191a18b43138c41085e317c0b2852d033a084c644875504c636c437087310f2217ca259c1fb016506660018bcf032206d46368133033110de0b2827b0a56066a0cccc410332105e61a8003179e06440da8e1e833f05940cf819d04ea352a0ccc003179e31fc0c881ad18aa05940da8c6d18be06640358417191a09ec2958af10335105e0018bcf06da10c47064199979e03a40018c7f06da0c3c0c881ad18aa05940da8c6d18be06846468e0308621d2c3bd86df023a098c0cc819e8343059420b4191979e000c1c08bcf0db6315402981a1032230d471d8191186a2f3c0d086db18aa1e04001850d18be17c463b84b30a6a386c26d84df190e322c3938e0500fe1b0c3b287031c0e3234320843689672f3c3ba845d8eca1b0c0004191979e06442f786db18aa1e04001850d08521cf436287310ebe1ddc3c8845d0a6a12c42598c410872372464644b398be2f3c36d8c550f02000c28685f118ee1cf436287310eee14d426d8e1b190e1c9c60e815d09661af43cb86a5004e03a46fc8e6e8db717bc0d0819108521de45e74355861a138470542a3805601fa0d0c1910852317c5e7800318da18f41518355009a014c028804f18aa310461781650a5a10e41088c8d0342098c3c487310d8a00021aac739025631b415180030c7a06445e78c410f0e323436d835500e631546e388f30c16235a36dc191000631b431e82a3179e31043c38c8d0e8a14a418b8c5f0db61bfc283850d1912315410981a10c2a352237fc0030be2388463b46db8546000c5e78c41032210a43b787750f2a1d9436d86ff0d8637047048e2f18a91d16636816518aa371c3ed860b0f891ce663682a3179e000c31e8191085230d439e86c50e621d7c3bb879108ba04fc21c8c8d0a1214d42588dc885472f3c001863d032210a42978c7f07320c3c2858055069617c43a6874518ee1d943ca87750d7614d470d807f09b6321c33d8e048323064409982a28e4f000c0f483c51c2215c2151cc4103221ce462a8781179e014439382a28eaf347c18547278006143436286c30e621d943bb87030a6a381c26f8c8d0e4e322a39cc191000614bc3ab8c7f073210b4477472780061c9c62a850d0d8a1b0c39887650e9e1c0c6fa82631be614a463f8725861e1c92393c52b04f637ca0c8ce27025606422f8c02b1bfe363a0c8cbcf0be2315402980030a1a05742f78e2700e20c5c636863d186a1cf436286c30e621d943bb87031b1e06446e98c7704c632342948c85003a04a22f8c5ef179e17c40278c2f07ba267a2f8ce27179e1c9c0018739191a14242f78e2700e214b4636863d18be1b1439887770f2214d470d84b1190e267c0b282130a9a06842c582630ce217c24cfc99f000538ae2d3848301e2102a6edc1e91bb5389e5e78c6d000631040288787191a1ce462a850d1c651e1e21787868e732f3c39c8000990b1b1439887771c411ce636287310eee000c29785ef00e60c5c296835b07360594636863d18be38842838c8904261ce46428e2b0ca2389a715c0030c1e15fc6d9859909f6321a713c4d30c31378e20c8de2990b000c6428e0e9c43000c29a8e1b09be321c6458e0f1c2315344cfc593191117be5e78c7f00aa17bc620899f0e4d17be63f842d0bdd1e1e317826b0f0e1e2628487889bcf1054193c30d064d37660ae81909b8305742868e269a93162c642c54d1c4117be001850b061e2f3c02a834b0bde1d12578c21307c506660cc852704220f8a577c15d01020804716499f8d8a1cc43a7800312cb142c6dd47898eee1e446a4477980060e040b287550c4e098c3bc8c410f0f1cc436286e11c111e0631c80028ef31e443bb800304c609ec64685090c5a35223b5c4df0c66379a313c1650c4d1d5e00181650eaa09ec646862d085e38aa39ec02700fd1c9e708807e8e4b10b41a546d980a61b640b28c548db3014c0288c551882189e13c8754886f169427f8e56882f14ac4cf43c39bb21b12048c5891ae9018e6d6807e8007000c0318c411c6204d45e740638006321403186451916190c64685a30122145c310805d085e09bc2fa87910e621b846d88c351c6204ec5e74349886e0d2219fc31700e210e41ad409198aa000c64287250a3e01cc0b2819f0556) (q (ReplayFast.packedGroup 6 0x382627681729b93343c6168d6b1832340c1e583731b9136a61b18dba80c735ac60c8e111ad630647058c2d004a386403b80631a0613d471085050a3e36a468540639ad630647058c2d004a386403b80631a9e35ac60c8e0b185a009470b8d1509e614fc28f8e2f1a15353e6a78c8f1c5a38246874e2d86ba35ac60c8e0b185a009470c80771a2601f435e8d311c6238b46814e3189de1f6a704c35d1c61353e6b58c191c1630b401280771a9e3824282851f1a1638646b58da91831382627b853f1c12343c6a78e319ad630647058c2d004a386403b8d130712342c2888da89c5f344c2888d6b1832382c616802500ee370a716c3851c57342c713c5111c3d38861c6853e9c3f00946e14e1b821a096a1d0c3a10aa51d6e3ad82a09c3335ac60c8053009e32cc39c8c309c231b441bb8d649c17036c7054e0f9b4a1c92705cd0f1c13165c6894dff9ad60df460c4de78a3e0e146fd4d6589ea340a0f0c51300a6067e100807d1b5e063a03bcd131ad6306403b8023033e344462081e1185a010c020803f1a06323c61e81a509de32cc66c87391862013c03d86bd1a623622620cc41097b12f46814c4189ea1b4225ecd6b06ee30620f0ccd9033e3444011800d1ad630640f08cb3034a323c02480451a0630f40f08cb3097a342c2898d6b1832014c70044bd9ad63064029807b0d7a1aec69884b9097a30c41eb8d0f075e0c8a25ecd6b1832014c0468201016507866b58c190e72359461881fb009e023403d84bd0d75067e011800d1ad630640d98c8f009201140208d03187a30b41bc819f1c12342a0cfc4e11ad630641bc81b3191e33640da8cef035a32cc5db8bb31c1614b4618819f009e0784126807b02fa1af42808d311bce345203bcd131ad630645db8bb31bfe30b46208077191e383c68881ad036a0db46598cef19b238446854e0f80ee323c6a7c4f70da30d746b58c1906d6391468540779ad6306403b835d185a2edc5d981b3034a06bc6888cb319b233bc0b285210e721d146188c4f011a383c685831700e639740cf819d0efe098c15c81fb0852129c05986d104c2047421f80e708f2353a707cd6b06d63062620cd6b183200945db8bb31c12342c6208c31009e01ec35e86bb0d9212e47078d11035a06d40d98cb319de33646478e1180e614b40cf81e1049a05ea707cd6b183202340278e0f191e0694659807309663592707c51f1ad6306401284f702fe073c04f83a91c0a340c1d78d0f071214fa702c385067931066b58c19004a382c6888e0519b2343c39c8cb3034a014c0d48c8f00f633bc27b86bd0d8206046988d47049e094461e8d151c1e18842568c409c1f39a4706ce171a05382e0368d6b183206b46598cd90422359a704cd6b1c063062703c18102fe09340ee82d29c0b033c66c4e038a2201540128e019ba236ea6eac04f1ba937fe06b8cd89bf335ac60c81b519b234440f18d909be70ab429e4dd580b637466d2807a9b930ebc4754dc7806608f40b94dc18a0206026dec467087d36ae05483ca9b4f04840794d9189ee05fa6c6c3ff041d1ad601a84ef1b1208f43a186b502e5362620883269ae7140c0c04d6d858207d26b5c0dd19b1356e281817e9aaf078c0bf4d4b8e4a10b4356c6ad0e951e26019830d01d21e2450e4d498c720aba69fc59f1a1d34d62c98d129a3f14340d6818e87a3014c0d6873c87970f2c23583d0864700cc191478b8a5a02ec0ce4217842e1e2a392c05f0e4934762e284d88ebb18c43ae4d178b46385c2fa872d0e7d1b7e04683af0dbd3236295819c991708cc2744c8981e60082643c47709020f82642c50b09c2386263fc5d9083931de28d868e98db104422d432388220c8a62fc51d0c7e14f262ac39f078d3106209845e986b045c35346df81661b7c1914107820e03ca31ac4df0c6a14d23cec02f0f3930be2758326983b10bc63446a98d5202ca2a0c6430a812f3e0198e168efb099c3be47918f223162354cdf70d512bc61cf83c895df142c6ea4aed80ca1e32575c08d0d4d267e27d85ee8837106c68b48ef80ce1dfa1d1c3a31a99235e5758aed09051f6e1d78d9c8f8b13c429f47a58a4a0d6a3bec7790efa1e023cec3af1b251e5e32885a50c9d17c62f887788f2b11c423c83e08f27098c30f470181661c040c745f18e9e17c40c7479198c206ac628478d84261e2e293819c8f131b5c00547878a5a0d6a3bfc51f06b51dee31e82ae86330c64715474186ee1d023b6c36d1c01066628681988ed7144457746cb80a61b2a2fcc05f0bf10ef618a83bc8ecb0da43b547638a3614fa25ac05d09691d8618a8e0e8ea70c3c701475182b635b2398c6571b1905360a1814c82a705140a94157828a055a331c6530cc505ce0ad8172829f050c0a74321861a0c82191c30d06450ca6186832882ab05140aa434b861e0d2a0c7c15d031d19d632a86748d870dd436140818e620202362c7310d891abe3b286ae8e0f1dfc38347198f261c62394c79d0e511aae3ce86aa8e371e9438d472d8ef61e32395c78b0ea51b263cb86c8873b1e541ce46a18f2a1a8225fc76d097d11963b184648e531d84232439d8ea20e72159c72d05651ace39582b28d571ca4159400b8d56002a354c6a900151a86350800a8d5f1abc00540818d66002a02dc05b01011e060308e3885130c5c144432586d60c92274c65b1ba1) (ReplayFast.packedGroup 6 0x2cd21d9cae503a2051c0a487e307660ed45988b29062a00840b284c915f60cf41c78a3b034a1f0a69fc2bb059a07d43f2c147029205fc0b184c700411f8e0a381490fc61f940104731892a0bac39846ad88561ab47144d2f84a205f268fc09b029d345618d83170879153e2a78482821f043c2ec84229a230ffc20f41c98392087a158c5cd0bba13620edc4cd098217920ebc1db0562075a24ec49d093e22e2687ccb506ee2f92685c0b906b20f8a681c2d711dd088630184a90cf9087611082c1043902463018090987b185461e4cef8b6a16dc4f74cd98a56066a659c5bb0491323e20380f2989f0d642bb4c4180d6354a61ec127050930c627e817e89a713342694c2f800a1c240ea4c2d8ba6096260cc06f1aa52ede27e817c976b181433e47158dea1c522a2c545048d2ec60be850109fa19ba477c1bb03b11e3e2e9866a874f0e9c05b8d4c8d5f060c2f48286897f1abc25f475b8a9a13e42b646c9814a1b22397c1c3044a02ec2c48307043d1b2605080208d8311cc1e646b389f6392a25ec10d084112ee38e86f0896b066c382858507c51196293819a88bf01ac10f4459880603ca20dc1a5192d10661ff843c87b708a40c286b30e2608121e1c2c703e10ee60f781c70ad90ec627b817c8757014c1b5851900fe36941a54355882200cc6978326864713dc01d817e85470e2c47742759a2608fc3ad40ef81de00820e6c1cd05a50996013873d1b5a0d5210bc6330f1d03e620a8c2e813b01ac10b406380c6032c66c40639ad6306413a8cb3013a018c0d280f9008a323a031c09d0272018a0ffc50d0c7a363a031ccef03fe35ac60c8c31009e018c681802b00fa1aec3b486bd1a6209d46598265189e12d46ce8cd901ae038c61683af1a1d0996095809c83ff12f4031c09d008e03e4031414b89c600a4286804f0d7a1aec6a887690ea205cc68f8dd904520b740fe81ff000a1c240ec40f9813a09d46598d6b183206940d481ad191e33bc6e48d1080c703e4616814b1a2238246878dff00c5052e6b58c190702018e1518275196635ac60c8c31009e1aec3b480631a2214340a58dd91882099467740638d76366c07c8c2d013a011c13a8cb300c62edc5d984f51c12343c6ff87791a160e147028e4b07720f6c6f1414b9bfa1dd413a8cb31ad6306428683811c4503e604e804704ea32cc6188d6b183203e468881ad0a1a052c20d8d1509be0e043198e2b078614d20a5c275196635ac60c80f91a22143461881ad06ba38ac35d8769009e3764132814b19dd099613a8cb3013a099c0958c4e829709d46598d6b183230c407c8d110a1a06b47158dfd0eea310471140f9986235ac60c802504ea32cc02780f91a1614641b5814b1ba212ea0a5c4f50ec6018a07cc4f5013a011c702839f013a13d402383851c961064702806301260f541e6409d84ea32cc6b58c191862013c61e802708be33bc0d480790d7a34c404e84af0a0a14642868d0b1a223594058c02706ee362204ecc311ad630640278275196630f4013845f19de06a403c86bb0ed21af4698818f1bb233640fe81ff04ca03e4681830d01c6343c1b986b51b120c8c64784db075e02740588c2c81f330f413a8cb31ad63064618845f19de06a469f8d1109ea018c28d8d6b1832009c02780790d76366c25d853e81d7140c024817e816301040bf409d9ad6306461e802704ea32cc22f8cef035230c402780790d82351c35d84b90d7a1b240ae8bb1176a073c0f18c2d011a027c04e86a707520ebc1d583b1029603ac07c8d030e5e1bfc232835d0162128c24f84589acb39b4681445f987a117c6888d3f9a7e038c66c4c4189b6138c26f8c8f1a2a012470c4c358a063842368cdfd00f1117e13a8cb31ad6306422f8c8f034a009c618804f0da2310403f46d198821aec6cd86bd1a6209d465986d10ef2342a368cd6b1832009c36884db09ea30d2368c0630a36367c29f8645070a383468a445f80c6146c6b58c19004e30c402784f70da2367c31086451a2a104c03d86bd0d8234c46a38e1708be340c2568e211a1d30d66c48d028aa301146e444bb9ad63064027838506ba382a1bfc4ab0cf909d613a8cd8868f00fc0884255808a140412a8180854735ac0008c1884ef140c024834084eb30c413a82a2839b15440e6427580c6084c293819b1c5a018c1098527033a01bc039800d033635ac60c8bb717660d1c68881b5036633bc647827704ea381a1a3cd0b061e313c6b58c19009e018c6b28d9f055633bc0d78c8f1bf230b4012808d00f61af435d8d9b097236ec6d180b1097630d2151c0630a4e30c41bf8d111c4a01cc0378d0b189e359415186bb1b36342c6b58c191862013c1a34e2d8986162c2558e2e9acb35ac60c835d06c6359429f437f80c630c46b58c191c5a0a8c1bf836d1a1e0f5468542a39ad630640278e2b185a0a8c647802900fd0a8e6b58c1903c601040bf85030546340a716cd6b183230c40278e2c9c5f0c1433e4e2d9ad6306435d8d9b00c6084c293819d00e6342c1b689649c570094027807c9c3309440c04e118092392a705cdbb1a1534d61c183bc80c7018c69a8d109c1313d41c683bd80860ef26e4c4f71a9f093c0c04d13847e3822031c06319b1067e2778d9c80ef144c012819e80c7382c61680771a2635ac60c80631a1e0df47158e0b00c601dc6a78e651b91)))) (q (q (ReplayFast.packedGroup 6 0x11dc3a083e08eff051c0a48315007a008207ccb6f0eee2d6407c8d2f17711dde57b8b590aa22ada3afc5c50b5d1d0627883170a9a36cc296848108de0b2423e8e5d1cda31dc2ff83c90b5e17142b6462782ca138e27882c908fa153463b84d90c8a190c2d744178b8a19aa1e8c6450a790ece15d82c907621f94022825a875700a40128a648727004c26c434b881e1f520ffc37706d62d820acc48108ee0f7a041c055069501462a68db2805b06745348083166a0144592863d005a28ec01281b50702000435e8dfd1a6235443ba8159062a0c5c5948b2d0a16363a0acc63d02b22ca42708e1703fe363c3af8b4115f614142838b4509f216940b28417167905660a381491ab20e4c572802109c6059429a850d15f500b60418b3500a22c9431e8a69033a0b3415d83ab07a2058c0b281ef15ca2bec01684e3036214340ac87cb0a6a1f0c3b8876f013634c41d98d9d165a0e1c59443d181062cd40288b25033a0eac1e8863d028e05240108315062e2ca459684e1026e04c454f8ac7085a0d521e8c03d007600e45948ae5153e06c435a43ab86ea1dfc3e7415982c61eb40d38ae480a31d040418b35033a0eac3e78133158e051c0a4813d027228ec54f805101d205640108315062e2cb41cb842d107d05665348a3b004a2cd416682bb02c605640b281ef15ca2bec0d383d10f5a1f0c3d586268e8329a40418b35033a0eac3e78133158e0b340a382bb08ee052468a802102c605640b281ef15ca2bec01681a700ba04f409c8a3b153e00043d687c30f5603a4313c6bd012a1a9a1d5c083166a11dc23e877715f606845a28627158e10fc1d5835d06d21e1c59643ab885e18b43a083ab027a28ea1d5c3ab028e05240d98ae51ab201145948a9f016234b4636474187561d043af4627828e11dc23e827984f204a4313843a8f9f0d741ba837b0f172ca4598878189f602223bbc77707020dd451d877f807a2ca23bbc7770a1a0eac71187418ee21dd46988dfd0e82000451d4777834e06b4572803b14751d7e284862d0a691d0601e803916521b0c54f43ab89c2138c594804915c90e4e024804715ca1ddc54f423d80aa014c0288b2d15f6189c563408987760cf2041ca690902051c2378149010608f401083151652022459883c9075e2cc42568846811329a40a48147010608f40108089033a13c429f853d062e2cb41c98a3b00aa0c54594835f005e0eaa368c317165a0c54594847708de11f43228643168210745a2843b081e10ac4264699835201fa2d0c5d10cd508f60418089033a13c411e8a3b0b422cb41c5853e8b43020c044819d09e2260411e8a3b14d2058c572802d02ca2bec15d82cd03de020c044819d09e20ecc39d85a103462c9434c8b291c62385c5988b41072637ea34cc08908de11f434c83910c8a392c09d84208b43120423787c30f5a1f2c04d839107260f243e743b382ca2bec030851902c62b940a387691b361c94714834b158e2d14214812904fa098c59281a30f0108f6534816315ca00b40b28afb05760b340f78083011206740d280530f861eb43e2809b06ba1f3c03e83fb0d7636646cd83850ef22cb2044c14702922042041c19d0046020c594808914760ddc11e83b30a42147c28e8afb165a2d14029845d9ba20c921d9ca3b16520ddc278853f0a7a0e245968055075701ec198c3770d7a1aec6988d9b1c7e0c945a0863f168908f60418b29011228ec0088013033a13c46cc823d0662153463b84d90ada18842d0865f0b8a2d04275874086632cf42cb8b30847b120423b851b0a3e0f7a044c19d01062ca401c8a9f14d211bc23e8411083e08f45988d99075e0dbc04489e6847b13c423b847d072614fc28f851d165a2d1421d835f085627a2041c19d14d20b3415d8049007a011c0f78ae514762a7c11e803d1476008c04183310a42147c28e8afb165a2d1421583aa810700f451d84f106ba0cbc1c28b2d1c06020c59e4331807a28ec023846f08fa0cc41dd8ded0ebe15cc2e8842086632cc41be80010d7e1cac59884ad113624ac04d83f2847b11dc23e81af034a2c9457d81a10e8a14846a28b45158e098c028843f085e36c4130874b064a2cb41c2877e833b0b3415d81f507662ce4534823d165200f451d804915ca008c16682c306620dac1be8381165a2cc459a83d70a3e3504542804f0da206940ce8afa866300f451d8047153e012457281d108ee11f422e81b3035e06941988b35164a2bec0d087450a422d1421f8ac71a8a10bc43d893101fe0a9c48a445d88ba05c2198c03d14760124572804708de11f41988421118a06cc0d781a5166a2c9457d85211bf508f65348b390766008c273823d03a22b9401d804514762a7c1bb80b10e861b1403d805500a6013c5968afb0f162a1211ec46f09020c741e78a6916720ed41d982bb059a07d411e8045153e0c74237847d125908f62378481063a0f3c5348b39076a0ecc01182bb059a07d411e804b027228ec57283b509ce2c940d781710df635541bb8d9c847b2b9401c8a9f122608f409e8b2492270aec1648913027a095a496c41f082224b2368c1710da21bea22ec45d0df52ba61c683de8fc71f8c024803d14691f8e521803b15d11b860b286e087670aec16681f50902051c2378149167229a469f8ae503a20ecc1e683cf062a00840b28afb09a213243e181a71c42) (q (ReplayFast.packedGroup 6 0x19146f3854318ee2ba20a8c04906e505060688a2d09e211bc23e841f14861044046814102a226041b9800d18be28fc51b814705860b241418a5d025209a428b84290eb9054606884f108ee0b0c23e87ab0c8a297429e8c770a3e29543408a47087610ac3398a0c828302340688a2d082200cc1868a3702ba13c452c84eb1c2e1cec39f878301621eac52e85171b8a168c38f85bd0d46090c32f8547126228d2058c0d105760b244c0825b03ca0ec2046c0d106ba0d7c3548a46810300dc0688147096612e40b584fd06e607940228d2f001a008c024817d0472020404687e3149a28b452c84e106ea362420886330e7e1b5c6a38783143a1c7c51885a314ba09f437e8128811b0234058813315a102c60d68133158502360468aaf17422d9c27580b0811b06b41c08a9b163a02345824081806e12e427e81e502fa08e42598d2f06e60124022842300460034020816b01a211dc161847d04f200f40d0878d0d0210fc369814101022a2c53f8a9515120e04046c08d1c7d05065688acd152e2b7c3c48ada810302042178ba516ee2afc27080b1816202366958a1c81030504040815f02c21f9c3da87bd10ba0b8c0a88655185d02060408abf042e29f2040c04f0846212c5578abb154e298c1c085090c5a38fc2078d17061a02343a188bd022a0202425c21714e629ec5378789870218b471f85a31341085e027808d0f122d9c5b98381042e35bc03d46d388ee11f421f80230fc628b45138a31145629741868a1d082203a40468057085e1b4c42586a0897303442408477122a00f425c878d01c60f9225cc0d1122a00f403980e3190d00f6067803c84f3051c23b847d00de064413c44b381a212cc25c887b12f512e651f889b149912ce06888d906e60114020800d004601243c68957019e12cc52a8593149912ce06888d914a229940278a7714e62d9c1bb808d00f6375435d8b7d097212cc41f4a77809e0e040da8aa31692396c361495791b200343c6895691b323645268a37035628fa532cb59036a2e72528ca8b036a2a1a4c0c981146a28dc0d18a3e944b2c640d28af693d3000c0d28b0c92af11dc240803d07c924564ab891514992686358871e926307942b748d991b224c24c0c981035e06a4571498196020694573497b96a206cc573487b836a21ea4abc957162206945794957835a06cc571493196a206b45804915946e069c51a48d9836a06a4588489b836206d451a487b949a06bc579483d8a421f123edc4fd03da05fa3bfca9f08222ca239cc1470292201c405802081a30374068808500591c0601d83728d5313c4722438b857611bc2b9857109f219aa1b9c1e518610cf631886ac833b140470c4037806e2ce20a5c0550e76366c6d44037806e038c5c74039890211dc39c8e2507d100de01c8a7701a229441be8037062a00e453b804306e610e458a8a5107160cf4546804f033a2bd40148a25028201f40f0814b17522e642928e6c8873051c0a4816500e6008201bc03706e70cf423b848107d60f8201bc19d15ea2dac277803507d611bc24083c7067a2a3401c8a77029200dc5288373009e0e2c03e83710d7a073c69880ad007e02c45594037859a0aec0a4803701a607c4056438b867a067457a83eb090211dc0d28b39162a01cc3c683e486e313bc01a86f71b290cf601c8a7701862ce20cec03914ee0fac0ce81e316710676020848108de05240568d5b078d00060da800080732ce401c80cb151900f6108806b0f1a21ea01cc03907d6120421c8a5108ee02bc1f0838b12ad00e61f5848108de024c1e6843914a211dc05783e1007a2dac1d78067062e0f940ce8b15028e0aec164847d02920cf4010803900762acc57a837117321d8c2798bad04be1094121841512f50dc61d781a706e223aa19ec4c9107a1d8c1b88b98807b019c01e877f070e132419e419d8872294405783eb0902024c23b8065033a2bb41f24439815e0fac240809308ee10e4354802d00e60f82354c439015e0fac240847707ca02bc1f5848108ee084c41f83e088730094027808d07d612042378093079a2c540ae843915aa1c040d4889b034a2d5457a855109ee2acc48a80e90d520c344988b6a8e030df47158daf011a013c58a8701175210e456a802507d612042378093079a0b0c1648e2b0d7a1aec6988d9b0ef22e0429289811bb237d428b8b9900c61f6c1408e6d11b20ebc5b54981804a099c1378b5500c61f6c4abc59f173124c6237847d0092140c13b892d9c32060412784208fb714943218e6d0a7a2dac26d87da88732c54012804f125a0df471586bd0d7634c46cd8779170224c43b48dd904c610e2498c4af0a1a145c5cc8bb3067e0e143ed8b6a88731aec6cd804f028e1de45c08071025210e40318dd302662d52380c2010a261c02496cb15004a013c04680af07d6120423b81a9113606945aa8af509ee24540598df70d7e0f9428d853f06ba01ea48ac2bb08ee0b0c23782011752367c3218d330cfa244e2568d7c918b12940ab489b962a06b45cc487b890211dc41f83de908f2cd41b68b2c907f01cc6b3481195f606b459a47e592ae2bec0c289a08fab120423b83e48f9f0d9c71347cb802a005c28d84e28f87153429382c3059213c43138c771b6617fc14247ad8c0610ea013c0270272298a3d5c6431c29022627d803d071e02223a0c09d0902) (ReplayFast.packedGroup 6 0x40358069019e2cd407c8a6716122b0c012850b1c1e01f2097cd9b0e4903e603d80cf166a03e428680311b862cb207cc02514d1000603d8001165903a66bd802788ee0b0c33e4001805a01340188b3506da142c70f850b06da00c45308e13004e000453640cf86d60e045be40b1908e2cb459a8b3d0a0e370a03dc0b1005a01cc03d806d001a00c401b83d501a2033c57d40d187061e02067cb3d075600b402680bd0e0637f403e8b3506f22ca205ec513031e0804542408d87060232013c07d1c56009a058cb350b3e2cc203dc02d00da01d459a80b100f61f52058ca69005a01b4542807315f601340188037016201dc1ea8b3c81630d741bc8b29011b0eec37f407b80da00e61ea80e4806300dc0188039010220440468047005a01cc03d408d966a06cc572407b80f602060688a3a80f700e40408847165a2cd411e81b30a162b946dd80470e9e29a4362802500f5020659a81b5164900e60688481057611dc23784f10072011c0168a3b011a1474058808100e601ac05e854d18ee1f1431f866b0ada0fd41f040bd967a034401c8047147602c4016808100e62cb405e835d0e9902f628880d10072011c51d8a69004a00b40268e008163023427887aa811b02c40468b448163034401c8047147600b403780810f9600b4038848108ee01a41f4408d88de00e4068804714760234290808109e200b4006818104a20b24161828b08ee146c34080b10a3e132c15d866b01a213c42a1856d017a0e340ac40bd87f60e52058c03909e2011c016800d0302034451d8521010209442a8851b167a0b34161821b0a3e11bc23e853708421acc0ff86730fc9023601c8047005a003427881811be613c401c8047005a00340c0801701a228ec0b182cd05860b2423e82850d1e0204035819b043e153426c85c90b5d020657d81a91649011e02087da8073034451d80d100722b940d78b25011a00f416682c3086e117c0d0403d858611dc0468d43167a1d14563815b0a42059427882c908fa2d14023803d0a1e19cc5968445168216bc18784310b4613b43118080811b14840b28c770da2138a040cdef10be151c26c4047858611dc01e8b450e8a2b1c29082cd08de11f41a1831700e620fc21c8627005a087c21f8043007e34ec3bf842f095a1074503403d8a4213c41e8403995f62b940d28a3a806300dc068848108ee0b0c237847d010213c40188039008e00f42bc8681011a260405886450a7a147c21d80cf034a235c05e8af8819f0b0c23b85790d022c8458480bd885619cc31440b1806200e404682c308ee011c01e85790d020aec237866b1226038c4f4408d8586011c01e857900720b3415d846f06e607940208151011a089c33582230ae6033c6cc408d89e207940be837302a2010404684cb0ade15c42e98d9907ea150a046c4f103ca05f41b9815100821f1429e85d30ae60fd46cc4047807213c4068851d0f5614f44c0863f06e60114058403d807213c40688481057611dc161846f007a153428d8c770f8a011c4c086450cfa19ac2c5856d0ade08541fa81e907c20e1457840478a36153427882bb0592058c1b981e5008a004c0be856f09c60ac412d403d807200c42788b19144a2ef40d281a906e607940a88b590eee008c0be8b6f1a5e08e41bb8bb901f2168c31289a08073120423b803d107a050401c80bd011900e60a0804709e2148429e80310bd21eac31f803906e6079400683b2811b011c0a08b8501a220f40468481007a11bc23b847d15220d7401880e9075604ba0a0c5210f1a084c00b806f0f86066a097c04f08ba2ef2074c4f10a4214f441e835d007a120423b846f08fa0dcc0f2804502a200340be8e251a8a0aa45488b85177a2adc5b78b59009e104419e404788ee15e441e803d0902011c05ec38907c9011e01e8046811b05240f480db072a010c1e280ac808f120423b857907d100e657b8bbd035e1eac5ac403189e20344164847d0062059401e883d0a4228ac1ae80470f561d141e88a5d146216bc02b803904c639746a2819b148e005c3e581fb0a2a1d4c26c8a550e92151c339818d0af900e606884f1008e1eac52e80310a420f4452c85a308ee1d14518847d087e20f41ae803d007201cc3e58a4714aa19cc2fc4047806220f4068803d08fa011c518806f032237c401cce250072120423b8d5d07c9011e018852101a200f42408477011a011c72e819b04260fa2023c0d1042e28d40898a3f09e200c4290853d028e0aec161846f05920a1431f860514b20964335823f017a04440238a43081e058205ec031107a120423b846f08fa10741c2838d1bb61d041ef408d822604fa018c0d109e204bc046813f146228b40748a3700ba0574297847705860b2423e828d0f5610fc1458a5d04de10bc444811d101222bc36e899505b20bcc18587370e0e032c06b81b71456289c0188aea811b03440978a31146e13c4166847705860b2423e821713021eac21f828b14ba145c137842f011a1ce43e58a550d0226a42bd8945017a088a046c8071016034427887ab14ba05240068023008e290c046815f0a7a269c6e282530216076a097c0d1028204bc4c08217808a0dca0afc6210c8a345c52c414181a213c415d8477058611bc164847d145a05040a88981146a1eac0af825f14b2108420982430cfa19ac0b0c9850d06260a0afc48108ee))) (q (ReplayFast.packedGroup 6 0x1c7e17485dd0ace19a2383c2e71a311bf620285fd0b920e2a37bc52b0c9d1b7611582808da72fbc3308bec8d530ba435446d1947a2c9c0da8b368d9f11fc1f446c5964e2bfc0d48a3c8d830d3435fc4a707bd1ad616381ee86cf129c1b346a982ee13cc12c46998816120a348c5e90c9501de255807f00ee350a347c66117f90de60e383788ce701946a2462788ca189a32fc795087918a666c87051aa601bc22046278e0a31041f145f9845612042f9865b0bf103b611680ed04ad142628489ac8c471854340461d82260552309c2d905ae21f22fcc22b0be60c0c32e81da8bef18146f5866a8be30c2c2bec295120d154e1a783948a8f072c1bc436786ce10f229dc34d072909b6136846302ad143e34b850e8a271a744af45118d3a228a287c69d143d1426482818512c113be094813e89db0d341f144e382d6097225ec16906e512e614a880c896b119c36044b38cba071c169448185d205dc2eb825884db0514376870f04da00121bfc60506fd11de09b825c88bf172412d445d82ee175c12e44398956350a21bc11b09460c2c3b381548863051c1168d1a87e71a444ed43d1988212d21e2cd03076f1c34374429f853e0edc481429f853e0a544d543c38bc2096a1dbc29711b50c4624983108767061464843ab830a0a54648439d8912198a1c5c22f0b5d0e2612c825b008a05fa1c2c7e90fda13621bcc3a50aa50dce116802083db124c19581ed083909b6101826d02a509e6309827886cf11e41ef421b84360d9c10f437185e60bbc458436d808236421b3c06b1a890d8e26284c10c3906de0db825e86c30d441ca434785a6348c0e384d886631d9c18543279a6e253a188c32b078d092e12582d284fb161c26c42798c1e1362132c697131d094e0e383a08487128c0ab423d87ea362a10bc581074108060208d5683ff046c251815483db11e41e341e18af208120edc4d90342065c14141b7858e07da0d0c5ff0c1213620cfc4a707c9063e1a68440809b0d84026418d80a61a620bec361190903161cf80c482c30c1461e4033806636220afc3110739056e17180e881630bac058408185ce020203fc4ab00fd05662808d2e82830ddc71f40f980e61e1a074c48f1a3d034624787571a3d033e2ec8420818b267c1e440bd8bb212f2058c5d30cd102b617483c304b10206248814e80ff1614300867880f7180c32540778afe1362036c6011b41013e1db83c10905013601584e10a1601fc3b686bd0d7634c46cd83270896020a01ec03f1caa0d1a01cc493073e363201bc3f50aed00060008080802f005c6df402389e21d8a000c023000200c401b8039165a00f4026804f00ee02b459e80b1005a01ec03640b180720134240847701820f82056c03700ee008c01c8b2d007a00c42888dc280f7147400a8017166213c415d846f0a9a136429d8d7b0bf6244a03bc02500f629a2036ce351689013e0268b31006e008c01c8b2d007a015400084f100ea00c415d846f072a0c54027802d14d200540128e2700fa38d459e86bf168a153428d872b1af612b42b683a907e5013e01b802300722cb401e80550062052403d83c5015a073c0f68ae500fa1af46a885f71b29013601b802300722cb401e800109e200c40268b2900562cb402a807d1c6a0cc470a8b44809b0e343c0403d86ba0d8c1b3878a8073008c01b803906fa0ddc59880d1165100e601e806d150a0c5c011843915f6014c03a8031009a29a403b80391679013601e82c3062e008c21c82cd00da086400a8afb00a6000428f803709e200c423b807b0d9e01fc59486bd0d7634c43b48e17017a2d0459e854d0b1613642d2867c807b0c5c011843915f6014c0008031006e051c0a4802d004201ec367816316522b94277837700fe1af46988d51033e36541d480ce80470034016804316520ddc006802d007e2a7c0208ae500862ca40008031006e008c01e86b51649008e0268b2d001a00b40118001006200dc57d804f167a07840608a84809f147c006802d059a0b0c02783dd04310136006802d007e2a7c0208ae500862ca40118037000200c402a804d164a00f457d80b10a36013c0fd80c481632bec1a18b3d01621dac542403d834200f2026c6f70099031628c85f0816300b40628158809f004400984f1057611bc2a6858b01d215b4055856e809b13bc6e34001809a0e040268001006e0d7433d837716cd013659a80010162013c026803716522cc427d8d34809b013c0008031006e052407c800d009a2cc41df80ad039e07b40a040f981f2013c0588317000200c457d8b3100a6056c01f8265153d056e01b83bf0062051c0a48021015a058c0e7814186e22b9207cc04f016203e41ea8b3081f30b3416180f9043e20fa07cc3431a75013e00080b101f2010c01f803116522a7c0a08a85009e09920a0c3dd0b2a2cf207cc00101f2056c0588317087200c40af80370d7a34c40a0415b81620c5c21c80f9000200c40a480ad039e056c3a886fb1bfa057e03e8053009e0304541415b806e052405681ed15c903e6000807b006d02c60008037016215340188037165a015403d807d0d7a34c46a880f9071605061d483bf078a2cc46c98b2881f300c401b81cf03da1d44572407b829201ea067c1cf015902c60008031006e0524058807b804600ac0148b2915ca0f140f680ac800300c4016804d00f6) (q (ReplayFast.packedGroup 6 0x13d454f89790d3e0a6c4fa880707b627ac4958aa382da2a8a4bcc69f12f202c44fa4aa398e6103c6354a9f8a722a6e34b8695136d2a5e115848095132a2463c81af18092a56671866119bd2a465f8840f17f92a365fa8bf9151a163c1ea8bfa9517000c545858f07aa2f5207ccc0117ba0d7c07c8c08951b2fc41af8bf295172f2c1af8bcc951319846038c7d035e338a542ca85150e068c3474a878cc22f5a542c661180e2f8c1af80f9181d11ae23c846b08392a0e0018ce9035e304a53fc137084529f60d78c6294f7124c20e84790ea6036c1e74a778cc2163c5fe8bd71836068c1098be294e7337c0d18ca68db3188460b8c0517a62fe434a803503462f8436c835f181a03e4537c60b1cb91b6620786d894a3038c06b83ca947736dc25847078e0e39240aa499584560a9c70d466f860e349a1efc58509560f7a1d0c55f074116fe2b285db0cdd160e52883e2809b0154026454785b228ea1edc2ed1329085e0e58216859b160c2a34001859a00042aa82bb03e90bde17b83da821f189468b40ef8bb216fc0878c7f01de108a536c2e3029d29a60938e4e94770b8c51d4a2782ea289a3bbc1030eed299e5f481a5192929965f38c93035232d2531c47507c1298623a847f07c92976253843c87d311c41f44a598a5a136252ac9cf088e275a528c19f06b52936260835a948f0bac3374a43937a114c4e84a3182c628c2125c41b04962cdc51e81ad15fd28fe23a847f07bd28ee1738926820f100c0834a37986a078c1e54a3585b2053a518c16703e128b627e85748eef101c3bb4a2b97d206a464a40d185c60342116c2eb056219ba053c0a70041041e11681068eef08b46d343d180d60f421a3c2e9068d0f4625583d1191a0c14340433989f60ce2307c3050c1e1dda513c109009509361338274849709341254751944e28b451581a703661d42516ca27036a06ac3a84a2b979206b46294a27944e28ac0d181af0ea128ae65081a517ed289e6378c5703522f42512ca251922325c0da8bd8944b28945f581ab17c928960d681a919752886116810301e51b76034806b0db9250e4a681ff12850dce691837305a5287e4e684531371113e227844713990fa623c83e8878712341e14a0588d216ba4f4c48b135339240ff41fd85fa05140fe45c38b8e170a4d3c39f01520fdc6b0485d892a12ac33f86671a66361c15a85851a85201e24a88068e93026c2ae874902b51abe03f84ab10ba157c33f4205894a1bb43d1870f02aa19d410281130d5d0bd617a82f311852176405885d056a19f2074c09b0aba03a248ac1ff130d23660b68c328f4f12546c3866a8e370fdc578471189161b8c37687a3122a0552122c0ff048a122a2dbc5b70f7907f6376871b000a054c0fe827085f715ec252814504520bec32a88bd03761e9c37787110cea236410249a182da25ba46dc123032a0a1a468c4f109f219220e6c4f10f41006600c823103991f0e3e188db11a20a3c471499f827a106a1c9c19d0a020e4a4cac5670b9e19a24c2c69d126d09ce17c8291045209ca4c1c2f904e526062cc866119a925ee0b688e292af050c0a28874928b125420e49318bb2386a250c2fb0941245621786749227065c14348ef84521ef246cc26f02a9235e2fe84050875231620380f30596120a2d4c5290b5122f60dd82dd0d5522c617086628b4f169c2f3441785da105a198c28f066122be27e856c8f7b0b7c3de848a9137180c19d48898d2e229243dc4ab09b209e42c286808b5b185419d429d85be122c6948716846f16b42038236852f0a744b7829712cd0a7643d8297053921ee4ed8293132d1dde11982828db7119c36d44e9859213a2250c4a10eed091e114828f048d217e305864e8b4312542d047bd81fe1ef214bc28f052e263214ec29d13552176408806c90971a344534811892e2042423c5d10c9520462b285cf0ccd188e18286229017125c336866b0abe159468e451f8a3e1362404c5d10ca1201e2e886668fdb1a344c8423b8d1a2812074c8ef076e03a20e9c23b03a51fa60ff88a086ff0c141bf47e7832a08623f2c23105a51f8e27b81808fb7171c27447d58c16049c729883f08811c5e07f8cb28bab17542e3827c89170b7c24580ff029907fe17c81fe897701246b942458dce1c6412242738236128c13984bb02a9091e1858717048d1f2e471869712091f0e3e189670536265a3e1c291052a25ba3decd290491170e2ea84d88b7f0c6c18a841c807f010401f82568963170c25885be8f6b0b5c0ea427d8b0209f23c7c4a5060205523c5c30111891e2652d866114a51e1e1a6865f894e197a10ec06f04391e0625d82708eff13f42b747778bda19d23b6c5271a891dae175878e87e7143c1f989dc83c3101c2414183830607823b4c3051769123612b850104b50e2624685590cc50ace37a82b284b3096427e83888ecf14a41ef44bf876e07620c5c4fd0f4106260c58189097d138e07a84e28e871d043a1475d8aba30aa103c2ff0af6081a3a9c493078d06c60d88c968ea32f6c5e281b117bd1d3e32785e08e9b11ec236841e8e931ba438681d68e831a743468a208e5715fc395441b8e82318420d8bea8e831d040d681b318a11d1639889ca8e87276c34489de8e832f1c0d38bd880870d0413b804303dd1ce6293858a8e6f12ac6a1867d0afe09e2395c5850561) (ReplayFast.packedGroup 6 0xf60f1836c806b14646dc40298052037406d851d0052188431f86430a7213dc27884f5007a019405687211aa201e4151860b0ce6180c19f80f904ce019401486210c7e190c29c84f709e213d401e80ad0e42354403c82a30c16036c28e8673067e00d206dc51d0052188431f86430a7213dc27884f5007a019405687211aa201e4151860b0ce6180c19f824d0b3a074203cc0790b3a1ac40b98171198901e6663835f19ca320403c8d08815b00f427a84f1015a036c663835f199d036e056802900ca00f427a84f109ee190c31f86210b3a1ac40b98cc518b6332c330823f02e2036c37c417198b605c44b5417386be31740b98cd0815b00a403284f509e214e4321851d0546182c3018673015a0cfc07c824d04cf337c6268267194d09362ce858f198a0f5466440ad807a0dbc28e80290546182c33986030a720cfc03284f509e213dc321863f0c4202b40e8c58f0d6203e40e88267189630fc0b9c66102e5074664d83d5192903e646a868d11bd02b601e851d00520a8c30586730a720cfc03284f509e213dc321863f0c4200d63588c6319ae312464c8035049901e601a8d128053019401e84f509e213dc29c84db0c8618fc31080ad01f200a403c836f06be074454581731519074660a8c0f0b1e0f5460d4173806a103c11f8a3b1a2501e631f864309b614e427b84f5007a019427880ad0c4203e40148bf11796301c2ce823f17ce300403c86f90e46036e3c184b108920a9406d868d0c06234c058890c81b7233c058890080f305c406d8bc080530df41b5837700f205cc0148cdd0b1e336c1ea8ce082e733e467f858f07aa341203cc00318ea163c1ea8c7a80531884014823f02e609d437d82631bfa01e467980e3198501e672e81d100a601e20e8cca50b1e0f5465440f981f20dac1bb8cf719be31e4680833f0052313413a826304ce397465340f997f2305c5e98c05081e08fc01a84b11b6e05ca056c6950d2e238a032c03d09ea13c427b85390c8618fc05680f900ca2a241bb86d9150a2a1c30581a30da6198453b862917c5019607c80ad09ea13c427b86430c7e1474341869703a20c7c63c8a73032201946a28c4d0c1618144ec82a3085a33da18fc6610b1e31f46658d0503462bb465541d1815a1a5407c831f007a13dc31f835f065219842c781d11906334468681a315da32b2194c03d06be0dbc0568695063e13c40e88ccf01c2341a0e8c2a30c0635f207cc0ad0d2e18fc321853909ee13c427a80ad007a2a541bb80f906be0dbc34a868303a23394151860313bd0746330858f19d633c41ea8ce681f31a3c36c40ad863e00f427a8643065202b40e880f901c60fb447840f9815a038c0e88329063e00f427a84f70a7203e41f6c3f113b903e600181af0346300407c8bdd06be182c72e8c0883a30c7c194803d09ea18fc0e88a7f139d074622989dc815b00f427a84f10c861ac4194831f007a13d427884f70c8618fc1f681d1124e02b44b982911336182c4eb8449139e29fc5e3823f17dd074627b84f5007a0c7c19483ed03a211dc4b9816d0522316c4cd835f0c160a8c62e41d189ea13dc31f8bc7125607421f6c1af06ee316a194c31f007a13d4278864306520fb444686b1052a246c302868d12791ac665a8cbd0d62163c1af8cbf07aa32da446c3ed063e00f427a84f109ee190c31f80ad03e6238444680d51a1d223627883ed0c7e13dc32180ad063e2232470c88d0d6332f42ce8cb887db0ca418f803d09ea13c432186b101c6037434f88e111e20fb46d58a0291e333741bb8bf491c30a6c14a898f152e26b2446c29b052a25a43468605111911de27b86430c7e11da446c29b052a264c54b89b08d631a7c49c4329863e00f427a84f109ee190c31f888d11c20744358855d0d3e0ca2358c0dd01c62a0c1f883ed0653284453d8a0283a300f427a84f109ee136c321863f0c4207446638cbd14fa0d7c0d18bed199e326453782a283a305bc0b6855d03a21ac4478859d19a60ca466246b19a1e06bc5f38bef06530ca435884b091e323c44b5c0d5184123c6194873f0f0612c406a8c2291c323846318c5b0b1e16741af8c6500060f5462e48e191e231e41b78377000603845e9488d807a13d427884f70c7e22344708c7918b623c62ce80e3000523861bb840f17ae0374633488d8c7e190c27884f5007a23840d784f7111a0974478813712572f9c2078bee91e3038c478836f081e037460a48f191e207442ce8c2701a63002478c0dd1809238648e88f111c216741b78cde91e323c407081d115220ddc66f491d9982103c65a48f181b60384612837715212386675840f19b9223631f864309ee13d448e831f007a1a344c986030892262a18fc03d09ea13c427b86430c7e02c440383db1022223447088f10d3e0c7c48ec29b15450c7e442897d01360fb418f855d185233f406d8cc691e323c434f897e91e30a6c0b68c710aba1a7c4fd48e191c21a7c49948e191c21a7c49748e191c20a6c34f891691c30c7c65a84530d1a089c69b893a911b223448f845312452236446896d137e223c0b68748911b22342ae88e0911b223418f88e188a6270a446cc7908a6268201ec4f109ee14e454f88f113762384058880707b62044446896b136a24744d980ff02da026c2ae8c37007a307a478c53912561a7c478492b8c7e190c29c84f709e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec2cc8b6d18da2ad20ccc08d0a1611ec1a18475022610f4319865b058a196416582810c3e148c0cc81ab16b60fc45934199960e103c6a5417380b605cc0988ac503562b2a0b9c08d02e604d4562806102762a6457786c282e704d4567414b80b6074404681730296103c5bc8acf026a06620a5c05b02e611d41a1847b087618cc236841d007a052c0fc842b063d07e609a8ae0829711d41a1847b087618cc236841d0c9a052c50481ab08562c8a0b9c475068611ec21d86330a1611b420e803d011a10b4392874b0e5a05cc207831e82e72de458385a304de05ca02dc6330a1611ec236841d007a023402d81f90e4a1d2c3968457081e104c5bc8aa90b4605cc131826b0ce62d2c260804488af10b423a834308f610ec18fc647141107e623a834308f611b420e805b087618cc01e81f9026a2b8421586470cae286c50485bb081e104c4c4824f155107e623d846d083a016c01e864d03f20c7a0a5c475068611ec21d8b5f02962d2a18fc31f168d07e601e864d08ea0d0c23d843b0c6611b420e832915da164c2c68bbf16e2052e215814a80b7142c046852b0322115c3928ac915da07e456c805b1501115e23d834308ea064421e8633011a19643a58d470c32186c19f840f08ad0cfe19f8b6c8c3718cc285858d1a96103c5b88aed165518660c88619159216345768ad888af10b4506868b08ad1866564832915ad147e343851e8beb366c32e865b0f9a13642958779160d00d65b48ab1179e1cec6cd80350a561de458940358cb6196430c861b085209ec01a8b128aaf23d447685bb1195147e47488e30d0a239a1e6c2830352365a0cccb07169601840cc434b8cba1964109873881df155c5294045808a353a056cb57036a294a01ec3cd09ee00f405680ef0b7a0c7e23d846d083a11d41a185e908762cac28f8b428297103c50440ef88ea0d0c23d85e9087613dc32e865b08da058c29b84d9002e006c00987e301de2cac215884d0822103c5508255168502b601e83cd063e13dc046865d0cb611b40b1814b0a6e136400b801b00261f8c0778b2b0472188403a8b470c7e190c056819116861b141a540ad96862b24275840f0159052e27b803d1c2a2d1a01ec4f7065200f429e851d0b7a052c2c9c47b08da107423a834308762ebc5b6851f00c5052e27b831f0652367c29e851d0b1e164a0a0c14b028116f632d865704aa1d342f04593811a2dc45d58bbf0056139c19287471a62385c0198bbb04aa2ae201ec03d06520f3427b865d0cb611b40b1853709b2005c00d80130fc603bc2c986570cb2212443888550ab22db4208840f156a09545d745938cae1a0c3458868879b03341e6431f81be0c7c2abc32914790c7e191831f14a50c8e06a8322879b11d41a184f70ec61b3a06ac2cf057a035218fc4f7068611d4236847b148a139c18f8a5b079a14f428e841d0876297c28fc40f0c4a10ac50443cd94b6291427b865d0cb611b432b847b02c60f3452f851d09b210743c4840f10a50f3652d8a45011a168c1e68a2f0aa21a421e6c62114b62f3c20a873f0f061e242de431f948a13dc046865b0cae0954517874d0bc2188431f8a5f08560d52152c65d0cae15b201ec47f08da0ca401e83ce811b0a94046835d079a30d418f451588fe11b41e48047078d0f3628a83cd008a04343f14515879a0d742a182a5011a033c25d831e819f11b423d80ce879b0f34152808d149e0dac5bf43cd854a02341c083691491035606a80e103e90eb61de86fe854b037c1ae808d08da11ec15284bb186a02f42a183ad16f60da45c643ad86f60d945bf42a5854a0dbc1af8b7a854b2d8c1b28b64811b0d7423f846d0a2a0eb4046851f0aae1c0407080d3079a1bfc152455786ba14542ab83f70dfe2caa2abc35d0a2a0eb4046851f054a0d7428a83ad011a147c11f852509ba2cca28fc47716d21bfc59b80e10779146623b8b36877b11fc236815100ca0f321d6c38108ee14545b48475062e058c236865d08fe0b4428185a9174e1394589835d186a1bfc25d83ad077a2e8a1d6c23904a20eb21dec23908f616c421a824f075b0eb45a9433f86522caa134c26911b9023628a8a4506ba11dc527837b149608fc2928a5701d6140c23b8a4f059e0af404683bd067e07d228ac37508ee0ddc527851501c22cda28ac36f171911de0b184f708ed139632e865b062e29621a2c42b068913762ca8b3e8643155c19044db8c66363a25cc63316e912de69281708963164c59f419380a6064c55844778cba196c18b851e86db2dc42c6832916d90c7618b85a8831b08fc28183150cba11fc168847508da058c2d48525031a2efc2c68062831b08fc292818d17562c6c26e8053070206620c6c503063a16342ca836d1722394469a870314f237f401283810319116e194859916ad0fc62c6832916ad0fb61da8d9c875b18ac365436d961e2c1c585808d162d0ca632e865706510cfe32e86570b1a294c194c1e50efd0c7e18f8a4506d62d8a18fc35f06ee2922152c37506f62d92151c62d0c7a2d7a13ac13115a5099e5a6806116050936587806116f508fe32e865b02c60c5428184d883fb139420783ad0641074627084df16e905ce21585150be905c6286853481f30bcc16a8229061607f439940db873e1e12056cd4b085a12dc22d85c11b9a1d6203cc7d909722092032c1e301d5) (q (ReplayFast.packedGroup 6 0x2e3402d8b0f00e616345c9878d1665016e0038b7b08ee2e3401d8b950c6600245b2805b08ee2e34270808d01061dc4698803314e2078c599408382e206b409d8a4a80b7016c0bc8477171a18cc2708317011a0b3c23f82cb08f6058c5568bcf1a621dc42c68171172606b45998a4b07ba078c0338d4d026a322202dc477171a14340ae84e1061a0c5c046865d08fe196c168847508da058c2d4804509b22e5c55685250b462f3c3758b928077001c5bd8477171a0c5c5b2865d08fe196c168847508da195c0b1850104aa13942d484d9155a14140a08b97161e2d3c0d5862f055d00265b2800716f611dc5c685150cae0024538808317220ed402d8b95007623e42ad88c6818706d40d58b3314962bb458740838cba195c516405b96ca0ed433085b116ca11b432b847b083a103c4fe4009800e2dec23b8b8d008e16645c84007800e145402d800900be2cca004c00700b6020c5c68b91001201562c68b928013016c0038083171a00241a1847f08ea015458781ad0356292c09e8b4e807714040bf815900762d3c0da8a4a8107001c1a18a3f00b6001c1a18082817f198442940838cba146c23f84750cb2162c1f082151665016e00385150686197423f84750cb204bc02d84f70a360a942c583e1042a167459d405b825e016c0038515017e2cdc01e8b9b09ce02341a58b13025a030c0418a74817f04bc05f834b000e145401e8009068611fc23a859b162e06b452980c907c102fe0038515007a04bc02d8343011a040404e80bf0f3a1cec6cd87790b362c5a05fc09d14d62bfc00481ad017e28f2041ce410065016e00385150cba195c0418b6909ee016c0418b69000e2d941a1865d08fe11d432c859116e22cac28d858b042a0f82097c343000e28fa096c343020311fc5314083800e2d9428a8b2b00be166c5b6405f8cba195c27e81e50ae9016e2b68b6c80ab02741f0404d915e2e4201ec65d0cae22ba01acdb3147d00ce01783ec8013195c32c851e800f023400380330a16002412a80ef0c4200d46c782af0ede366c3928a99007a2b040c88779153900f62858344806b0024280865b0cae09543a685e704a200cc28580070686023432e847508f6058c5548b4b006a10f4567805f085a1c943be87d70e962c1c26c82610a5636c41358b78806b0024280825502c6023401e8007155204c41a18397148a015439e86bb1b3617d41928b78801300cc2858007007a0d0c046865b08da195c32c847b02c610740e8800909722dd429a876f0ee6366c3918725159e00d42098aa9025a0e5c5228557064a020c11c824f16f210a45a585f5054213043c9403596ea11ec236841d011a0af416588ed072e04b4554813500b62d2a004c47b08da1074019850b000e00f41a1808d009a002401a88ed072e04ec08087650c661dbc1578d9b0e4a04d454c41018a16352455e4035881e104452d813b157900260198007009a142c0468009081e10445ae8a5b157a18f40968d8f15ba04bc3b740098066074423d846d083a142c003803d0686023415e8657059623b43e988fd072e00ec004812d04b6060446684fd006a2d743bd8abc806b142c18787650c6616cc3b8876f055e1a8c698832115690026285834308ea11ec21e88fb085a2b2c31e800902f900ce003803d0686023423a846d08f62da401a841d1746103c476839700660404096843d15a610b447d410196a62e8c15e82cb1562016e12d8241119900d601e8b69000e0d0c046825501de1d34558841111da05cc1cb4007807a023432d8657000e016c5b48a4f00aa00d4080850104aa1d3455885e70822094409f86ad16a62e9c0d481911625040601e805b16d2001c1a18397011a11b432b847b083a2e8c20789ef166e0ca43308b9a806b00f402d8b690686001c1cb808d08da195c23d862101de10745d18cef0c6e103c312897716a62e9c127803481df14042de405b800e016c52281ad160e2cac1a5836c80b7016c01e80070cb6195c07781010333140412a814184a21d342f34101807a001c1a18397011a11b423d841d02020ca432b86591686103c4f7868313e1040628580070b322ebc0a08a5281df1b445208329035a02b4581858d06962d6a02dc50b007a0d0c0038397011a11fc236828d036a06ac31e86d1148a28e4077832900b6140412a82010e9a28bc1e78a2908220ed44f3405b948a0a341a1839708da11ec20e8a5b081e352c4f68a3303221932003c03d011a016c28082550b7a35e40b98101000e2a940d58a9d15420ca45768ab50b1a2ae2080c08d007a016c12a85010b7a35e40b98b4b067e06ac5838b2b15da16345b84007811a00f401d805b04aa14042de8dc1047205cc361873b1b361cfc36b8101000e25920b9c62116d22ac4208813115a610b46a584af06a9052e21586d50679016e01e808d08da11ec20e805b16d22e8c019827516a618dc275842d06aa04dc5584033881e13ac1a1808d08ea195c23d813b156200cc39f86d71a8e04d421e8ad3085a31b450e85b51415016e046850b03a2016c5ba81730e4a2b7409a805b029505ce04687471a6200cc55e813b02972d740d58b1f16860ca45768baf0b1a2eea02dc50b08f611b420e8343011a11d4319805b029605cc089842d0e4a10f43a58d47033207e432b86591656103c5068427141507e6046850b0e4a1d2c6a3842d0652) (ReplayFast.packedGroup 6 0xec01780070976005c12a823f0a060124046803d15250106303843a807b08e432b8659081a176401e890312161a14484403d836a06ac5178a491472052c2958a5e803f005c00384bb011a195c32c8c350bb2007a01dc0070976023423686570cb211ec01d838f186a02f400f403b805e001c25d801704a208e411f8503062a023432e847f05a211d42368163007600f423b84e50b52293c58986cb174d00f65248b7f071a020a01dc02f000e12ec00b825104aa08fc046865b057a195c165803b186a0f0c1c6803d0dee2c4a01ec03d149d00ee01780070976005c12a823f0472023420685d900760e345588a4f02962e9c2958b13007b06a40c9403b811a195c32c801e805f001c25d801704a208fc0468035148200bc5a984770a3a14841c6808316be099c61a840d0d5900d600380eb01120352017c017000e12ec128845b164d009631d863916a5007e4f989f90d0a27da00bc007002e140c022846d08f610840248a92802f001c00b80490a062a4a00bc00709760af41658e1a8013001c11f80090a520fac2918a3e8013005c012801f0a5e001c11f84bb011a11d423d8d5f006a002415188ff11e60d4c21d4009800e007c00b800907d608fc017803b075a0e1c51f403b87d600ec2968a3e80772bfc0d58b26805f005c00f859d000e08fc04685250a4e00ec0a8802e80772c5c0d58b56806b1674003823f007a149401d8151006900ee292803a802f009400480070a0611b423d8d79002d00f600483eb018e298201acb830856018a012c00907d6001c28183150cba196c2218035004900ee597842b168d00961f580070a0600242218a3f000e140c0048443047e148c1f58277077a007c046802500762a84022802e804b001c2818009088608fc29183eb04ee0ef400f84bb047202340128d79005d00ee003850300120fac13b83bd003e14bc32d865708262d0c6bc874e805f2cbc5938aff005e2d1a012cb4309be18cc5978aff168e01842d18e291b9e170200fc0090b3a001c00f83911736054459b401f87d6001c25d8c35075a007c08682bd0596096c2ec8543166d007e0038c350dfe0024281847b1af2007a00dc0cf0a8500262ce80070012006c01d84770a3205445cd401b800e00242ce801b17060544597401b804a0fac003801b007900960128009008214645974041804a0024597803d800e08fc29284dc804b00242ce80070a06058c0a88b8314a62d5c23b84e5173606d40c640098b3a0fac003823f068600241d6806502a2294c53c802516ae00f45d587cf015a06a45cd8521162d00f628d8398804b001c1f5801b877a006c13b400986860fac32e8007062a196c2818035147a1674003823f0a0a12ec0468b3b008e29ac012803d0012370a01ec51b0b2e2cfa019c5d90ca100be0d58e1c80570d3c1cc401f808a10d200dc0070a060124236847b1259005e0228420801301d416782d1058a092c3684007800e16740044007800e11dc18b80170012023432e865b02c6006c0268b6d173600ac1d78a790082007c5d5852509b214045d7802f162e14340d680531676078c0bd807d0d7a37f46988775179e18d455a824f16ad00be0268007003e2eac039878d1675007e026800708ee007c5cd401b802e01d4003847700120fac1cd800708ee005c00483eb0a2a023423f88eb0036017c5cd81ad162e20fc29680730f1a08442c1401b800e11dc00b8163166e2cec0d684fd09ca2bfa003c007001201342ce8b82802f001c00b84770035005e00380170037292406e8007165d005e00483eb0a2a005c00d802f007a294a017c04d005e29e40698b3a805f007c019804d02c6196c32e83171756149426c8501175e103c0338009011a1964017858b16760f740fd878d151e2c5c02c86de809b00241f58515007900ce18b865d0cb6058c5b68b7109fa149426c401f8b2a002200dc01700120fac28a8b9b00be2cda00bc3170012023432e865b02c6005c00d801f16d22e7c29284d90a022e8c0fe873f0dae04c409b813d15a62ac45a982411439007e2cd8008803700242cd8a4e802f16440044013826203ca004c007001200cc2aa80550026005c06f8a4e802f11dc1918a48802701540048033000e023432e865b08da195c23d816300b62d8c5bf830d09ce13dc0098551009a2aac2128b89179e105439d8017017e136200bc5050a3614742908b8717162c2c2a485a302ba1a8a009c007058a0b2c5a680c300261474290853717162c2c1418631035209a2009c00701862d3427b80330cba196c32b816309b2004c3ee855907ea1f42009c1630cb6197427b84d90026364400f801b002e001c0d48b2f1616089437040c3811a35c4041cb4d058a0b2c28e852117160f34585405b801200cc23b805500b6163c5cf405b87aa002202ac0090b3200ca026c65b0cae0662019c007006600ee5c18329165d00ce23b803317360ca459b403387aa12c41948b6d1756141c0708a53005600cc5b6808d00762ebc12a80ef156a1884157403b9c2e349426d403386520384529802b011a197432d8163015a06b458b852d1cba1d541c9826304f62b5c5d78063085e043a004c65d0cae1454026800716f611dc5c6805500b62d3c0038b7b08ee2e3401d8b950c6600245b284e1011a197432c85250186162c59981e3042629c458784b70065016e0038b7b08ee))) (q (ReplayFast.packedGroup 6 0x79c412401180f2035c0bf83c10196037432b84c90022005400e84d7095600e472580370816013c16182bb0cfa19ac0bd837f0ed6190401e40398956032c071817f0aee195c03c84d1002a0cac1ad8039058608840bd417f80f21324008834103f205ee0bd88250d3620aa06bc0d702fe06b424b82bc82ff05fc15e407980f20af4528817f81ae06bc071817e835f059c0b1826e82ff05fc40a87df058a0b2c3ae417f835e05fc69b825103cf1a3443641af8d3e210a0bfc4d509a2132426b869f0fe61edc01d838482f71a7c34e886080f3038c16784c909aa07a40bf856d01ba05ec0f382250aaa05940b180790f8e1fbc41282cb04a21a6c018800310560ac40fc8803103206145ee8ca5036606bc6578c9f0c8a103c65840798d3e132426a856d019615543ec87f300620bc4346869d1a4621b4430830503f201e4406884f04d219ac3b585b10ffe075c3db4269860a12ac23486650db61edc33b82d90c960c2c0998733087e1bb4134417f82fe0af615e88250d2e2192167c0d709aa1324167857085ff026c1e2815a859f13542648af1092e15ba134c2690f7d0b2e41283ef10290b163ef87af0136205215ec6950d3e20c2158c659060a348a10fc16502c6087a020c3ff094e0d5c02042af88ca336433c42a58bfe08cc14240db8802036a10cc147015a00020cac1f309760f2a017c303038608640ca865705da00bc05681470fc900be17686570606070c0008d63005d09de254827680a30c0c163823300a1091e16a824684cf11cc133418d800e0632022c36b008909de09385ac849b0bac13b417f85da09320b4c16902fd0026175800884a7125c2df42058ac6094a0c4c2ff040905760ae818881930c0c0644019828e0062123c2ef048d07960f28a3682030c1408042a385ce1c5a069c2a901a50a86156893085070aac42f40d5860a035200dc08b00350a061fb8039190e05240a3835900e6008419a8d9884fb12a46ba81b10345067e1cf83f7033d09ee25481a30cf908b60b48165045909e6118811f1bbd09de0b48163185909d6179833103fd09360b38163049909be17681f684d320340ff885884cf11e41ec843a84a31a7c345883683c7078c3fc82950fed093e4cf8054849b15ac0fb424b85561f5211fc2d9091e0532116c2ab050506966338c9d034a2fba10fcc5917ca069464842118ad60bb4518420189a213240b2816300aa3164648853f034a022c5f241fd8bda260a0fcc4d50992168440382ed0ae1078e148829b1005077e254889a83b718440cc41d7851e23ba0e8c2d505360c2a028c21f00a208620dac04517fd00de253834d006d06c60e583a0835b0fdc2f741ab8c02161c33741a38c22183404441a1869a2972032c6030b8a064c0cc402f838600bc11282191a4201940f74199895219e20c9c5850afe02220c6c1df03d60b4a0bfc51d0b5602220bdc65708da05ea0bec66b08ce11bc33e8d2300d905ee2b6856f03d22bc20b9c7cb0d3e1a54473417185da105c1ed8d330ac20222046c5231a66153404641598a9a14940444151823e048c039414b89560e942bf83e4802f005c1a34141802e08b2097c017097904b600b83728223005c3d3410f802e1aba086c01710b9042e00b85c28203005c43d40ef802e202a075c01704f903a600b85d481c3005c3954077802e01da06ac0170e6d034e00b85f8819f005c13c406d802e01b2028c01700a1032600b81da8187005c0d040bf802e042a05ec017056102b600b86c8814f005c6e540a3802e361a046c0171af5022600b84d88043005c01040838952180c33c403f802e0c0c0e1822b0be610c40a48001007e008436e87e680fb0b1c15c825680eb05b40eb4073802e028c0534065802e13f40284035802e183c13e401b87f20e6a00bc01b002e00d2017c1c3044a087a00bc017005d01563c88055034606c202cca670005015664881a7197500b606580c1005900ee17180e8805f1a7c34d882e802f015401d80170d3e207200bc01700ca015434f87b3005e1dac3dd87fd13d2201402c876880ab015434f883480cb1a7c410406382aa0186724848a80bf125c3b5405b85d6096a012c229052617ac4c1401b804a210418b83150116006a02cc829095600d202ac69700a900be4148055106a125440e8455088e00bc41740558d2a20a2029c0e301b200b2012c02501be014c18b835f06de009406e8ccc80a70c5c18a802500a60d9406e8cc280a70374662402586ba133c2638317062a009429f804c806b1a7c01a404d86d60e041bb8cf4808f12a4241404586be0da4601403b8ba200ea01ec11109dd009618b84cf06ba00941af83751816131c29f403b862a0c6c4a240358d1620ea017c8210d16005c41d402586ba131c2678315062e2ffc1b4853f1805005e2558016803f0dd4605401b87f20e5200bc31706361eb2004c5df1329001e0038009002e007c206801a803f005c004801f169e001c11f808d004a2e3423b851d0a4200ba012c0170012007c5a78007047e02340128b930a4a149c291802f96f6093419e8b96804b002400b8b330012005c00381510b1a2e4200fc009002e001c25d850308da11ec12880450842006e13b83bd1665005e00384bb0a06196c32b801704aa094400f86210bc200bc00d8024805f001c00b801f097609441c68024803f001c00f8383006a) (q (ReplayFast.packedGroup 6 0x249a0bec2e90cb2174c05883db0ac205f2168cc8b01c1016e2e9805a81870924366403f81860b4401f43478d3e0d1a1c2c16d0ab6318a1c1c4050ebd0e06345869f12510dd61818db485531a7c34588b8807f0aa401f430d8d3e0c321b9c15b013612fa1b6c5c500410226044838a84ab0bb412a419587fe06521b5c1471189081e24982068687134c1a140db8cb6036a1b4c31507e50d9e1878d7c80cf0e1c03342238bfe088a07cc28f01f100fe174803e80cb173c032436587f213b21afc69b12a10d76345897486ab1a2c4ce43538d1622621a5c68b13a10d1e34d89c4868b1a2c4e443439bba050219fc547029d0cf61258628867304940d042878a9a146c2c54197832e0a1a0c7c83f0c52049c0c740478cb2011a079ca25107e0e62053c2c701e6029a198c4a90c450c961cc839509ea367a04ec09d07a10a1e30b82868293129c0a442558bfa0c920d4ca65081e10441988255123a2fbc0d48c9c86632f0c61d81a918710ca65158cb8850319a4140864a864b181c32082510cd10c8e29f84f30c9508de23e823685a70ee40f941f583ea13f40f7423788f608dc16943218a8a22c218fc38106ea3002100c221057e020c3018200862b1a7c18a430f8d3e0c3a0edc58503b50c761a183948637044418bc2ad09010c5634d869513c10c4e3458a42861f1a2c34a89e4861b1a2c34d89e284030f6c10081e885ff094405840298052194216ac34d06cd0b3e087819880e30ffc21d80710675042e24b810a84ff03540b1419585da11a4202866b04fe34ca055c0ab0329081615e80ab07ae0f741e58205066e00820f0c14703c106be1a686c10a7606bc1cc42cb8266193a162c4691b790af62b4856300410ac629b853900410a4e1ab860708810a062fe825084fb0fa452e4125824a09f213fc5670bc909f6090801484f7201c423855f015909d6056864a84df0bb42d0426b87b601b2130c06d0cdd074e38582d505e206ec0e988bc823b34dc4a6400b823a098400542698d362752128c5670ac2008211ec69f0479093e16f814e82bb03cc00a400380060572005c0030015093600186a08493000c3534247891216ec458423d8d162762116c3db00ef12ac33e85fb00ed087e156845c83d301fc08641d7880a00820d7c4f50221059625483ff092a195c3338d330bb60ad415d81650a9e350a001c003035e075a001c003043e075c34588388007087c0eb81e90d2a000c11080830c0620cc15f83070fe201fc077881700761f841ed810d0403019450281108007087c0eb8695106608b440f81d703d211341008813092a174439885a1100e1fec17687c9176e1f840b680030e92205c1df8206845b075c1f780ef102d088e119875e843f1a7c0eb42198c0e192a108c6070bfa00820f3c3f71bc1075e41381d70d1a21ba0ebc22310a2075c42d81e70896218a0f3c2190422079c43381d710b61f04111885103d227a440085d3043d08460eb885b0f82128c189830f0bd21814108880e8447079c433822310c6209c24a876b1002075c42d87c1003a0862115c39f0479088e34e882682d705ac12341f9880a0e2a0ebc223095219f40cc82bf056a0c1c41387f503ae079c433866b08d2125c2d788450cd207a40f388670aaa0bfc3f585670221075e0fc885103d2088c4138727101e06640f388670b62075c067880083f3088c254867d104e0ad40f388670b4207e20dbc229052616da0bbc2ed0c22043c044856702ee06da111c8270c0607e20a4c4930291087e156864a84330dfc40741e983d21ec2108c11b03fe360c219420786560fec23583c88403207c223881a83f31a7443141e98d3e1ee20f3c697104d078e1358248835f1a7c34d882c80cf019c526844280b70aa402d4149873e36341ff8149028e06940928359083106960518015066a107a0d1c4ff0ccd058611582a702c1004611280108327180c6f8418f8c2a11020bfc08b027d05ee17585d30bed016e115805a82e3124c2e8846b083a1d4c200855f004100be1dd8338802300440174167802208620b2c01104f5058e008827c82b300441404151802205420a0c01102b104460088192821f00440d1408d80220232086c01102e101960088064807f004401f4073802201ca01ac0110069042e00881408203004408840ef8022043a075c011021903a6008810a81c7004418e40e18022040206ec01101dd035600880ea81a7004407440cf8022038203bc01100ed032600880d48187004406940bf8022033a036c01100d902f600880c8815b004406140a3802202fa044c0110179016600880ac807b00443b040398022028a010c011011100560108011802205ec15e82ad0499004626480dd09a2038c29f817b00b2005401e801103c6080401c87ab0266063a071c0dd002205940b1824e80b30af406e8011099205940b18015104a05ec3d7803d0d3606bc0f381390266038c02c87df11b205b420d80f7187e19143d5817f0349016615e80dd002205940b3816305da08440f782cb01b201620f3c0dd0022087c12681e2835f037400884d1099205940b1808b027a14fc02a417f82c600440b28c5100ba307463485170b4609fa071c2ad0ff1037606e87c6807b0c1401e40dd8d3e1f6206bc0cb044501e60dd8206807b181411640398d3e1efc40688590ffe007616a827480230af4008801584a2) (ReplayFast.packedGroup 6 0x1a74500805b12b2020404889a313fe07fc376873306160a5447b405b925e0b5c0dd837f00ca268c4ff801d03fe25f4377876b0ba602c415686e50e1612142aa814d09c61ed200dc0b90029004600d867100220d9a02bc0f501fe016c4b740438236274a018c0310cae01d41dc81d8807f0ab412e40118036066c4598893094a078c471820100ae0bb40e1822507b609bc02189cb0022265c01f85d3055a082c4e9811b03fe17b41fe86f108921adc4db843307f2022c18e403f932e09bc4e582ed12de1f0c11489e90f7a274c2d8866b041611a4233813304aa10fa008c225002200fc057806112dd015e0fd8893091e129418088230cae248c1e2855d14da0b8c01886e306e61d2437681b9037a05b40b7878f02ae25bc02b82eb06ea02cc4cb86cd022a0922100c6710e85078e0cd88931166255c00d8671129e15ec01d892311c61d0c10089970612078c2e982ad04160e2c4e941e3932e09bc4e582ed0caa25bc4f482df05ee078c4e981b9026609542538237087d08064a7803b124609bc4e583db0496274c10c896f0162158410042198af61294180871083c709bc4e584a5060208a424580ff13d20b7c37186e713a61bb43d1871904161e3c33a85b103c5082e176821880c301843c542018ba60aac13a419b8d1a006a08cc9db132e238c14c8531129e061410584c10336080465083630a8613d408c420b93b6265c47182990a62253c0c28267040218a410589d30bd633b2100c9db11c60a642988ca3194217ac100854284cf336470a8ca0840308044e94251810a005210cc219050108b622082c5028234ca111c2af075508061fc808b069a391c19241df87f20b5207cc3f906c1030e15783b2813303ac2d08809056a399c21c40978206042400a40898dda09b2040c7690c0a35a4155847108ce161c2c082230042173c46886668037255c00d808901f2277445989df11261cbc4a78165132e02044e981db06d208843018083057e0b0c2bf8267022e272c24c8047080a044404b831712dd025e17385bb09161ae41c4408185fa277417384a303fe046c37786f10e0e1b943cd871d01ea02041c48099012e0da42d8800312de0ba4156821f0186096a001c2e70ca608a407b85b3048216e435582710382000a0b2c37f06d103e600d8089111203e41b341178c06077c07481330c9503e639780f90e4e0dc41b486970442020c4608961135a0afc068898f0dfa0c6a068c2d9051e0c2c39987350dda1b9406840f98e5e0b6407c86971182285c4b089ad03fe1bb439983af02e503e61bf850e81a3122c50880f903bd0226044811713bd022644480891a6e288a044c697127200ec4b0401b8036129c04480d113be224c4cb81170402276c0ed8101139606dc116896e822f224c491803b064d034600d808906e2045c068816504a226443a182838dfa174c156821905fd09463a1826f047f284c0e8c48b0dca1cd40e8890682cb080414f8164845b1c7c0e2867902ef183408782510cfd05960ed810104020b641b881650d3a263438f830b0e6a1b941d6823f012603d40bb81c58afe033c088810f03f105de0ed84a702ee19e20b2c37104720a5c34e82d9077a1d5c11f410185da05942b08100832f07141d341778c1a05dc128837882330fe4045853a81a3045c00d808906e204644d7893b0afa034208cc06507a1045e00d88a7022e080428840f98226055423180f8822f1a7445180658442180c0418065056a191c73386688113022439389de8113049c044872705ea045c49d811914d2182c1ab82c5021904663938742822f1c9c093803b01a21d0c4b1828d14d2182c1418197069a0c8a044c727114d006e00d80891166274c4ef8893132e34dc4a7803b124607a44ed844b004a272c398896e81130dc40448117023207a446189af14320b640ff86ed0e6617c20f4c3db05da01fc11681e9057e09ac33f836d0cd109ae234856104a2199413585ae823302241ea87431a6e144c16c869d117e26ac0ff86ed0e660ebc4814117822e24d450c803b1a6e257208bc117118626bc1e6893a822f34dc08b894712220f34456411785b200ec454891903fe1bb439983af1191030e15f8076811321d445388a1111634dc440801d110a1cc444f844b114601fc3b580b108d2030c43e82ff0ac217ec04440c383fe1bb439982d7075e21e200dc01b05560dfc4ef88c305ea229c50c80c312760f6c08b89910ba602c42b08274822f0bd4453826f1426045c16c86e50e6a0c2c14d8906822f08fc24580f500b62642061c2d9094621ac0ad803b0aba1b8c3a483730dda06f412181550232045c48380b302de030a00dc01b13b6274c4ef88931a6e03244a784c1098600ec49182ed0202112c4e5401b8a22006c1eac69d1429006e1ea82ed0e861a7425580c9060a130426185670cfa0404334803d141e13cc224801b13e50f563a183d19a6e1a7449b803b12bd0f364d4815a878b248c04d8892877f276c22889b6877b263407f8a0e8777281c2458986877325bc0dc82eb06e90ed60578de487170e2c0ff43af85e20a5418541fd845207f21d6c48f14690c9619286c087430e94241437799f60ddc60841b5809a06d21cbc69f0d2a271a1c9c69f1381060e182868103060a2a070c5cb0bb603821c8c695112d0e3e34a88b6871b1a544eb438b8dea1ea425043878d2a)))) (q (q (ReplayFast.packedGroup 6 0x99401a800906d20d9c34b8939118208944b0801d06fe26b200ec00905e6007450b80d1114900d6004836706d2073c113801100c200d4004869711820d9c1b481cf012a089a01ac7691ad2119c2398213041a085430282ab04f2236c01a8073079e0e8c19b801480c300241b38369039e089c34b88c100c200241b38369012b024450b806b803a26b2030c6051ad21e8415588d080bb16ec1ce405b80120d9a02bc06b07c50146007800d0251010e1148c2e807b00f418f8376807b0dbc1bd837d180500e6253812508890026004805b015215ac24b81ac806302d40e440278462041422c400b896a0f2c01e867c8013002c4918009001622ca004c0270012004424b876b001600444ed874300720172004c0270012017c0084009804e002c00889db129e0fdc47182270012265c08c8627030a1a244ef81330112010c62140098016002401889cb0896274a018c89302c20182013c00b1166009c04a800b0cae00444b780d505ba277c44988e302da00c44cb87c3045207f44e982450292272a018c00b0022125c018805100ae2edc6f481ac80af0c0c15b82ab12de238c0088893011a20444e5805711b204ac15280bd03621534166405185560c0c47180d513be1294180849712de2ec405686ed02aa1e2c08980af0cda204415280510abe02f2056c2ab02da316444982dd0dc61c2424589cb0ba236141298c670aaa157c12081d5015a23640dc88db0166028a018c00b12de00444498031056e0aac18180d513be1294180808d1022272c24586e30dda055408982a51bbe02f410981b080630aac06a89df094a0c044b780310dda055408980dd0c12244a018c2ab0606238c0b6889305ba1b8c384848b139617446c282530aaa157c01881d5015a024c0dc864d040e20f401180d6816702d41004095804e002c008896f129e06ec44980ef13be0bec2bd899705560624371848b011a272a013c00b1166009c3a18019002101e61fd81ec804f002c32b801112de276c4498079132e009c3a14079836e00944e5814913a5009e005894f095600441fb889305fa276c4b78305004e272c13b89d300f20e7c18883be80f302fc33e40278916112c37189d30e1e0cc40138579076901864ef8657129e00ec4e184a7092e0e7c0f08095015e1e2c38a807880bb274c22587448017002c08a800b02de24bc00c800b00ba2464488887d02de24bc3098657115202cc03089168167125c3b5898480c30bc4147801d061624d439a86e509160524499405d801605bc49781150e4e0184499805d1309018620680ef00c1020619a83c8808f01b4324400b808e002c059405d902216842e88807056e0ad46bb855f00da0084693851b0c8d011e00880ef037a002e0058011092e01743468047001600444c888a70cae020417981d0812b129c1fb819f0aee0d0c1ac81fa8103052450940478016004424b8081019e011c04a40cf803a070a04ac68d135d011e0058011092e011c02ec76b0e81011e005884b00221fb4023805d011b0aac408827a80bb0bcc346823e808f002c3a040398072157c2b2827f021e17340fc4039892e291c10b810b0bba161c0b1400b80160044309803900ba03bc02380898952125c32b839f07ee009c0f080b900e617bc062855f038a0b3a023c6570416011c0a482f306161cd437287330dda055c230814d0d3a0ef2023c0af004f12a424b8657073e0fdc6f0857703c2052c1ac8073018a04440878405004e011a02ec0ef0a2100e6393800b8022184c0058039092e0bac3358d330bba1734067855f073e12ac1fb80210ece19e201cc01104160bcc008830b0e661cd437686e5046e0924245801905e6125c1cf84ab07ee03bc10c805d015e378401c82bb01b604442b28333078d0176376824312ba26940dd80888073094c25584971bc2052c2c2808d022200e427480da8017004400582eb03cd002e008800b003312ac05d819a801700440058019092e05441fb80c5019100661468305092e0fdc0f382b701c60a1406080bf0bdd002e00880ef05e6184c18587330e1e1bb4008800b130e2504251824309560fdc0dd8155015e052c0898de101c60062005c2f30c260c2c28887350dca1ccc38786ed04c6051407080af0486055c0a9885712ba118c0ec81bb03a6080c07d80f7012a017400540e180220bcc309830b0a221cd437287330dda03840c1815509361184251824f0776024c1fb80e31bc215dc11581230b0a0d6a0c1c0e10022044c071c2bb056e0c1424b839f09560fdc1f0814b107e0a2c05f80e303463152070c01105e6184c18585110e6a1b9424587350dca1ccc38786ed09560fdc6f0814b01c2256c1dd81bb0946187400cc4ab073e0c1424b8657003202340708183059208cc34c40e1892e023407040d5860e204411d80dd056e092c06a81b10041092e2e28d7684931fa4445423b8996161c1304237922a259a10cc69d141d082e0778296840304140518073074502fe2af8565017d07ee03985ee83cf125c0f1c66b1a6613e406441d988c2128c0a688a081c3094c07082d083871d04346876b132106f634e88be833716240f3416f8752004208ac68d127502ce34688c281031a3450c4061926e24d422589328023004402d89c30d2e280a02dc011117600444e1823b0022016c4e1869d03d2280202dc011138624bc16b82f3113a) (q (ReplayFast.packedGroup 6 0x44482408d8022224a03cc011120501d6008894e80e700444604071802227d2035c01113bd01a627886a480c700444ee405d830a326201ac63f0cf1009615a8d6c8007004402f88b300122774329896f11260b7c4e9894f05fa018c00189230376017401a8996800700444b789d30006017401240038022253c4e988b312de0174001899680cb00444cb894f11c61f0c06140038022046c17e84a30012277432982df028627a40ff80350e0e272c37786f1037e03ec062879b0e3a000c1c489c280c7004402f80091afd017e008800900b61a5c4c78a1711820174035405b8022016a02ec0110012059202bc011124625ec4b7404d8e0a015c69e403b802225bc4ee899705c208a419040258022265c4ed8025116500de1cf820e806b051407140338c06193a008c033022a1a7c01a801100661a6c0268970806b1a6c019803506d2125c00880bf095219640a480f7143d00d634d803306d2004405f80b3068e08e43938129112a34dc0ed8951007624940ca8101028e018c2298113034226e2019c69f006a00cc008806500ba00dc1ae805f0e62174c0588283055a0d2c32880bb1cce114c1b2868b1379019602e80350066195c0328811092e0d4c1cf80b5094e0524154849d03c20d2c039848b035a1b8c2af86ed042201a421f829303ad019601a805d00660d4c032826f06960aa424e848b0dc61bb40348293021a11a40d0831280d3044c093815505f20d52032c05d068a0d4c1c0815b0dd21c3404d82390d16157403a405d806a088415a86030066020c02e806501ba146c1654065806a00cc0f4806480bb088415f80a1056a180c041822d058a173c335404d9a6e017a01ac69f002208f401980ef002208f40198393023a035444840338d3e0d9c0088033010601fc067857f02a2114c08b80ac80671a7c1c6401180220454008830f0d3e1a2c01989750e620132019c011061e00cc403855504de1a7c345803500f211344de403580221a7c345838111320b7c2438345013600d4474403380221a7c02640119a6e1a7c008868b006604544aa889900ba0134137808d070200ec1a2405d8d1600cc008895505520d54026873112ea0174474404d888e0d2a019c69b002200cc4a88895016601344cc80c9089e03ac0908565124a00ec4e2404d8d36113c398897100ba2392019c37f002200cc07781e9009a038409c8098809b10a4223804d00d200ec4a54033802221fc4438873088e223c398888300ba21da008c36702ca1a7c34a844d095a035c0a58011062a0d9c2148a5512a60544255807f07f200cc2618077057e04ec038805d02e500ce08d831506ce03a40b982af030a01746228071026604ac019821f027605a4325405d85220172008c36702ca05641b380d702ae121c214814b03fe1bbc372833f02b6024c1cb86950d3e004452a41598d3e0e1a0a5c69f0295055e34f839080bb0bf402e41518d2a26ea0a5c6951335051e34d89cc80e31a544b9403780e20d72007c00f006d031625580a907ee124c4d380db018a158c085806d1bc21614088801d05921f6a09dc2e90541003e007812282530be417989988037020400d4123880e0ce2090c2ed092a078a038c0710619046634a8d80822b0c343a140db8926036a05ac0b9016902862fe838280bf08e402f40818142065a008c4ab073e124c1fb80db01020042031c49f00c501d64ba807511d1033e254834d11ae033a07cc08501f1042e1fb808081470fdc05b80b90102028c19584031a7103de1cf81e1006d009e08f802681c708a415981fe81c3168415a85d101d601dc27d842280f31744045807906560fec2a9856502e1036e0a3840301b501a648f8447124101364e08447137d0116034821c803f06d40268045003d0206249839f017202dc03980810029036e32c84ab07cd035e34f838e81671a7c34d88b4802300441f24095852614fa044c08704a1017e05980890d3e025411e838d00be22441c980d5807607a449040958dfa035415680d7061e025404140d7855a1a2c34f85d3050601ec49483450076226206ac6fd00e2020c1568095812a01ea01bc3f7006d03460548197073e0fdc0cf8d0b0d7e00541ab8204819f064c1fc8479019d02260598089017f1a7c134408986d20c3434f869b112a02241a3803b124a076c38f81c502ee066205ec0a903e500de1a6808b006e0e5405c80b701a102d625383f7189d02ce059869f127d02ce34a80b5017a02cc05f40d1865e0052067c08b035d02ce15680cf0d3e02ca067c5d30ed605f405883db08ce0afc2b0826b00da192428d8678817b02d405e80bf0d3e0bac2e9866b092e0ab4487887f12921a2c0ad89550dc605ec03d86ed128502fe34f8952817b1a7c45540b58d3e0d7a059c68b12a902b634a89ce812b175c0884071861e125c3b5830e80c3021c09d815c803b269c06d82bc80230e7c2498d611bae2bc2002c009000a05cc00e8225002202a41b3836913ba032c4a788b312de224c1bf87c3132e018411489d3053a12a4301822113960cec160807109260ffc09083a30349018617e896f0f86265c02ec229030a07fc08d8780806b01d41db814e800b0074004892306d20d9c459896f0022032c0028019129d001600489dd0ab619640a282e10ca606ec17e837f132e08a445e80050dde1e640ff805d13a605644e5401d8012) (ReplayFast.packedGroup 6 0x19e400983a5027e05fc24180df018e0a243ca401d85d2006c03b82bf054201fc255801d01ee00d412d401d8102025c084834101f214fa00dc5d70052192a00cc6fd010608840198111057e1aa200bc697018900360068003000a003c0008009002e02b4031836706d208843938033010601ec15a82c101ae01a42d8816b03e1005e0068003094e0014007800906ce1a5c3938064802b01cc34b80c2801b00240064013895601b41d28318802301d40c280dc801f001c004800b0006003639783668017002404740078012001c0478004800f04cc09c813d00020024003800d0032004c00580d903e6008c64780150022020427c84fb0846007c1ac800e802b13c400b400b894e0204072865f014a0d5c1ac8015080e002c21f867b007a13c42a040138012000409e8133000e04e406081f30046323c00d804b09f6004616986a5056a10e402d400d869a0fe43c381df0732030403481f2800f04cc040800d000e048c1fc801b0f0d001e0068007026604e409e84a70002020400486ff0032004400f803d06b20f4c06c8053002a0dac3bb8407191e0b1405382b703ea004a008c4f7002d00360038133027a0024006817502f20124008853b002e00f400cca9b00e1005e04a85428023059c0998139094e000400480cd07f200441ab83d30a7e004c19d82c50b4e191c1b440138692126421185a50c82178a008c4a7087a09f4202811106cd003e02c801503e600bc025400b880e323c05382b703e100060408011010e022400082350016049409b8c8e8017020400880010152002c0078087002e13140c08013010a13341fb835b0039004e0448409010a08d401584cd098a14fc043800908ce12ac38d8e4b004e04146a280550842024c2e381188003003c00580a907ee004c15e84b50001004e04080110112021c0078017001602a4260818100321c6c72581050806004c011c2b70d6900660088087010a003c1fb839f010211a400c80230f4a031c36d402b826a0182011c3f70022119c00ec0c70aed00661ab80390a461afa008c00f002e002c05483f70012039405d8003094e0044000802306d10006054800107ee007415e801880470fdc1cf84c10082181c1ab82930bce00641ef86bf02660a1c3264019815200641e5401180120da400b83f70152002c07280bb0006196c0008405006e13342538011001e020400485fd08760b141ee8133024e049402680ab0f8a2894023400f802e002c05483f70102022c00780e500be004200bc00b01520fdc174802d00ce01ac00b83cb0ad20e6c2a982bd01de14f200bc0810152002c01f83f700d6028c03380b9017600b4174800100120cbc196812f002a01e4003807d02fe047c07880230786005c01283090956013a00bc2e90966005c158802a80470204054800b007e02e4035832f002a002417483f7005a028c09780010176019c196807900fa004426680ef004614f4079407d873e0a9c0998a2108d210242f782bd031a0d3c1ef830880f3097c12b82ad026617842048a2080d70204054800b007e02ec1fb8067002200b4174800900d601e402481ef00fa0ab415380230a86189c20d4079810202a401f80b901760fdc01682e9000204bc00a807903e6095c3598133020d01e661a89a7004e036c184818c80d70204054800b007e02ec1fb8067002202e4174839f00120f242348493008e0d9c04e8a27002a288409980ed03520ca4532836f01a9019e04080a90016031c01fc3f701ca04c404487771442041c234879500ce1c6a016c0810212040c044801b01c9002e00580cb00d5008e049869300f1002e00583f70012032c01f8de08017089441f800505d202a41fb8081001214940168023079639ac04c81f7058e0b040e3858b013e04e4005825e813f1d440b94099844a0204002802d07ee02a401181ad08de11b423483cb134e0ba400481e5009207741a8812d012e0054510811f061203dc1b440478d2e024a011c225000a0fdc04085690ac60d0c0a08023008d023e1568368804739ac6cf802306c2025c07b4047800a00241b482ad0b92011a035c3f7001215dc01fc4ab06cd00b6045808501121ddc3d24019986a02f2008c0090022042c06d8366802302e401680cb001202dc05780cf002200641b34011818602ec03a82fd0012018c04682e7092202a41fb839f07960f242aa85690ac611a4233806b0dde1b9401f814d03d603d4008836706d203bc03f82bc80d702bc3c5824302a601ac0648113021e11141ee81988033033c061801900ea0bf404680eb01520024031839f0956196404781f30aaa13ec02783c1007e1bbc12180c903c2101408880d0807f0b9c24886e50f360534245866306d203d405885b1007d023e067800900c60234173849100ea0bf432981cf075202fc61a8d59001e039c06484a307fa090c37786f301321b943948713029a053c04780fd013e1b1c0af824d0a9607040c3820881ef0ba410f811101df08bc156845e8023023407a80b1000603fc06784931a21001600880048013004400440eb8022255a074c0110a11038e008896081c3004445240dd8022265a06bc0111359035600889ea819f00444e540c98022274a062c011142d030e00888b2817f004441140b58022270a059c011136d02c6008896e815b00444c740a1802224e204dc0111245026600888e28127))) (q (q (ReplayFast.packedGroup 4 0x8401885550b32156c623809b00a2067405e403181620a34123879f0e320a8c04640298012018c0108005001a0a341b3898119aa312c01d81a7026a00a40d98bd8805b10a400e802b001a00241b4802d0c8e17a402f80c304e602c2016c00906d20d9c0698002804b1a5c2ad8559013602d405480248057002406e869701ad0086004836906ce0dfc016802b0d2e000404d800d0ab6002401082270022119464c81cd03160152016c00906ce0004016802f9a6e089a016c02b0d2e030c004836706d2020c0648d6901ba046c17c8001013600342ad8027028a194c016801109560abc64d8c990b2e15cc1fb8c94805b35a406e809b060e06ac10d80310cde06e416382b9039601b401680b100ae010a016c48d0bae025c12c8045189100ae000800906ce008400e84ab0012035c07180630126089c111401f8166002400f402980de1db40c8866f1831009e16d82e5013500860048020803b002400e40238ab602b2010cd3706cd007e34b8070803b05941b3401b8012028200cc07500ba0372009c0e105b20bbc21b8072801b00240b9400180120da40048367001e003400d82e90002002432c84ab00fe006403b82bf05860a8424c801d0026040c3cb840b07420082009c2e9003601dc15f82a10586006403f84ab0cb203bc07b825b0042) (ReplayFast.packedGroup 3 0x3a4071801b028a2bf464c81bb05ae0ab417b8022801f00241b48367001602441138005039a063c1108727001a1a5c01280188017002c02f800b002200840048005001a018c058800f039a0ec41c2809a8017002c01040058042002c002401180120d9c000802e800b0074006800906d20d9c0028029005a1a5c06480910c060cf4008801e805b00a400e8005001a00241b48367018a0244301833d01d2007e3238c970a66167c2cc801f192a32641fd875a80530074214802d00be10a4010802b051a002403180c30162033c08d84890b7600a405a85590076003c02b40298012018c24480b10b7600a40158229000a)) (q (ReplayFast.packedGroup 2 0xac00382f9028a0084001830703560ab410d80b100ae06e4021400b80120d9c1b480051ad200ac041800b00420a3434b80128017002400b80c8800700241b38369000a020c01082ad0005001e0048014800b0084005800700120d9c005872700560da4048818f000a00342bc8021039a089c007806300e6) (ReplayFast.packedGroup 0 0x241b38001005e002400580630002026c2ad80270ca60d9c1b480051ad2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23654 : (runProg 6 (evenMask 217) (s23654,get4 s23654 0) p23654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h72 h76 h80 h84 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4451 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,(R Z5808 u112 112),Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z6840,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3030⟩,⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z5110 u78 78) u112 112),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1407,Z6108,Z1407,Z1407⟩,⟨(R u109 Z2326 109),Z7534,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩,⟨⟨(R Z483 u12 12),(R Z5406 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1569 29),Z6406,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),Z7760,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3501⟩,⟨⟨(R Z933 u84 84),Z5635,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u44 Z1838 44),Z6582,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2828,Z3843⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4532 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1199,(R Z5867 u112 112),Z1199,Z1199⟩,⟨(R Z2185 u108 108),(R Z6972 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3052⟩,⟨⟨(R u72 Z276 72),(R (R Z5178 u78 78) u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1437 u12 12),(R Z6188 u24 24),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2394 45),Z7582,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3317⟩,⟨⟨(R u76 Z542 76),(R Z5458 u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1733,Z6442,Z1733,Z1733⟩,(R u113 Z2605 113),Z3582⟩,⟨⟨Z988,Z5671,Z988,Z988⟩,⟨(R u109 Z1905 109),Z6662,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2893,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4572 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,Z5988,Z1323,Z1323⟩,⟨(R Z2239 u108 108),Z7312,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3082⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5305 u79 79) u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1490 93),Z6228,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),(R Z7640 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3355⟩,⟨⟨Z618,(R Z5516 u112 112),Z618,Z618⟩,⟨Z1763,(R Z6482 u24 24),Z1763,Z1763⟩,(R Z2678 u84 84),Z3639⟩,⟨⟨(R u29 Z1057 29),(R Z5719 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1967,Z6721,Z1967,Z1967⟩,Z2970,(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4698 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1359,Z6030,Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R Z7506 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u72 Z398 72),(R (R Z5363 u84 84) u96 96),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u29 Z1507 29),Z6288,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2525 49),Z7693,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3430⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5579 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,Z6534,Z1821,Z1821⟩,Z2769,Z3735⟩,⟨⟨Z1132,(R Z5750 u96 96),Z1132,Z1132⟩,⟨(R u103 Z2025 103),Z6813,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2993,(R Z4327 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1174,Z5840,Z1174,Z1174⟩,⟨(R u109 Z2128 109),Z6848,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3034⟩,⟨⟨(R u72 Z180 72),(R Z5132 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1411,Z6130,Z1411,Z1411⟩,⟨(R u45 Z2335 45),Z7542,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R u76 Z499 76),(R Z5415 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6414,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2577 49),Z7788,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3527⟩,⟨⟨Z953,Z5640,Z953,Z953⟩,⟨Z1850,Z6592,Z1850,Z1850⟩,(R u103 Z2833 103),Z3852⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4536 u96 96) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),Z5956,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z6996,Z2189,Z2189⟩,(R u64 (R u44 Z3058 44) 64)⟩,⟨⟨(R u72 Z289 72),(R (R Z5217 u79 79) u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1443,Z6196,Z1443,Z1443⟩,⟨(R u109 Z2420 109),Z7593,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3321⟩,⟨⟨(R Z564 u79 79),(R Z5463 u96 96),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1737,(R Z6454 u24 24),Z1737,Z1737⟩,(R u113 Z2615 113),Z3591⟩,⟨⟨Z997,Z5697,Z997,Z997⟩,⟨Z1924,Z6674,Z1924,Z1924⟩,(R u113 Z2933 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1330,Z5996,Z1330,Z1330⟩,⟨(R u44 Z2244 44),(R Z7338 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u72 Z385 72),(R (R Z5322 u84 84) u112 112),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1494 93),(R Z6248 u24 24),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R Z7648 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3373⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5533 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1788 u39 39),Z6494,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2682 49),Z3645⟩,⟨⟨(R u93 Z1082 93),(R Z5724 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,Z6795,Z1972,Z1972⟩,Z2976,(R (R Z4271 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4704 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1369,(R Z6054 u24 24),Z1369,Z1369⟩,⟨(R u109 Z2314 109),(R Z7510 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u1 Z408 1),(R (R Z5372 u84 84) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),Z6362,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),Z7707,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5596,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1826 44),Z6548,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2779,Z3765⟩,⟨⟨Z1137,Z5768,Z1137,Z1137⟩,⟨(R u103 Z2029 103),(R Z6821 u24 24),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2999,(R Z4350 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4503,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1180,(R Z5845 u112 112),Z1180,Z1180⟩,⟨(R u44 Z2151 44),Z6857,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3042⟩,⟨⟨Z244,(R (R Z5142 u78 78) u96 96),Z244,Z244⟩,⟨Z1415,Z6154,Z1415,Z1415⟩,⟨(R u45 Z2339 45),(R Z7567 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R Z510 u78 78),(R Z5426 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6426,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z7835,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3538⟩,⟨⟨Z960,(R Z5646 u112 112),Z960,Z960⟩,⟨Z1860,Z6612,Z1860,Z1860⟩,(R u56 Z2843 56),Z3857⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4546 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),Z5966,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,Z7165,Z2209,Z2209⟩,(R u44 Z3062 44)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5253 u79 79) u112 112),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1470 29),Z6212,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2492 49),Z7609,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3326⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5488,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1753,(R Z6462 u24 24),Z1753,Z1753⟩,(R u56 Z2646 56),Z3613⟩,⟨⟨Z1004,Z5707,Z1004,Z1004⟩,⟨Z1939,Z6681,Z1939,Z1939⟩,Z2946,(R (R Z4147 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4655 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1348,Z6010,Z1348,Z1348⟩,⟨(R u44 Z2250 44),(R Z7489 u24 24),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5347 u84 84) u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1498 93),Z6270,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),(R Z7657 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3386⟩,⟨⟨Z741,(R Z5539 u96 96),Z741,Z741⟩,⟨(R u103 Z1798 103),Z6510,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2720 113),Z3661⟩,⟨⟨Z1114,(R Z5737 u96 96),Z1114,Z1114⟩,⟨Z1976,Z6800,Z1976,Z1976⟩,Z2984,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4732,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1381,Z6072,Z1381,Z1381⟩,⟨(R u109 Z2318 109),Z7517,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3211⟩,⟨⟨(R u65 Z447 65),(R (R Z5377 u84 84) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1555 29),Z6372,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),Z7727,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3463⟩,⟨⟨Z906,(R Z5605 u96 96),Z906,Z906⟩,⟨Z1830,Z6556,Z1830,Z1830⟩,(R Z2783 u120 120),Z3794⟩,⟨⟨Z1143,Z5773,Z1143,Z1143⟩,⟨(R u56 Z2047 56),Z6829,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3021,(R Z4379 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4526 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1195,(R Z5856 u112 112),Z1195,Z1195⟩,⟨Z2180,Z6876,Z2180,Z2180⟩,Z3046⟩,⟨⟨Z265,(R (R Z5147 u78 78) u96 96),Z265,Z265⟩,⟨Z1422,Z6172,Z1422,Z1422⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7573 u24 24),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R u64 Z3280 64)⟩,⟨⟨Z530,(R Z5449 u112 112),Z530,Z530⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6434,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2591 49),Z3566⟩,⟨⟨(R Z983 u84 84),(R Z5660 u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1869 u108 108),Z6654,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u64 (R u56 Z2851 56) 64),Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4551 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,Z5980,Z1307,Z1307⟩,⟨Z2235,(R Z7215 u24 24),Z2235,Z2235⟩,(R u64 (R u44 Z3069 44) 64)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5267 u79 79) u96 96),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1486 93),Z6220,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),(R Z7635 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3337⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5501 u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1759,(R Z6474 u24 24),Z1759,Z1759⟩,Z2668,Z3620⟩,⟨⟨Z1042,(R Z5714 u96 96),Z1042,Z1042⟩,⟨Z1957,Z6690,Z1957,Z1957⟩,Z2964,(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4674 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1355,Z6018,Z1355,Z1355⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7501 u24 24),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5354 u84 84),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1503 29),Z6280,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2521 113),(R Z7680 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3420⟩,⟨⟨Z830,(R Z5554 u112 112),Z830,Z830⟩,⟨(R u103 Z1809 103),Z6518,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u56 Z2748 56),Z3726⟩,⟨⟨(R Z1119 u24 24),(R Z5742 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2015 103),(R Z6806 u24 24),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2988,(R (R Z4294 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R Z5083 u78 78) u84 84) u112 112),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1394,Z6084,Z1394,Z1394⟩,⟨(R u109 Z2322 109),Z7526,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z466,(R Z5388 u84 84),Z466,Z466⟩,⟨(R u29 Z1565 29),Z6394,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),Z7738,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3493⟩,⟨⟨Z928,(R Z5612 u112 112),Z928,Z928⟩,⟨Z1834,Z6564,Z1834,Z1834⟩,Z2787,Z3821⟩,⟨⟨Z1147,Z5787,Z1147,Z1147⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6834,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,Z3025,(R Z4426 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4470 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1169 u24 24),(R Z5809 u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2116 109),Z6842,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3031⟩,⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z5116 u78 78) u96 96),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1408,Z6118,Z1408,Z1408⟩,⟨(R u109 Z2328 109),Z7536,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R u76 Z488 76),(R (R Z5409 u84 84) u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1590 93),Z6408,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),Z7761,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3505⟩,⟨⟨Z936,Z5636,Z936,Z936⟩,⟨Z1845,Z6584,Z1845,Z1845⟩,(R u103 Z2829 103),Z3847⟩⟩,⟨⟨⟨Z35,(R (R Z4533 u96 96) u112 112),Z35,Z35⟩,⟨Z1200,(R Z5868 u112 112),Z1200,Z1200⟩,⟨(R Z2186 u108 108),(R Z6979 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u64 Z3053 64)⟩,⟨⟨(R u72 Z277 72),(R (R Z5184 u78 78) u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1438 u12 12),Z6190,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2395 45),Z7586,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3318⟩,⟨⟨(R u76 Z546 76),(R (R Z5459 u96 96) u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1734,Z6444,Z1734,Z1734⟩,(R u113 Z2612 113),Z3585⟩,⟨⟨Z991,(R Z5675 u112 112),Z991,Z991⟩,⟨(R u109 Z1906 109),Z6664,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2895 49),Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4602 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,Z5990,Z1327,Z1327⟩,⟨(R Z2240 u108 108),(R Z7320 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3087⟩,⟨⟨(R u72 Z382 72),(R (R Z5306 u79 79) u112 112),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1491 93),Z6242,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),(R Z7643 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5521 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1765,(R Z6484 u24 24),Z1765,Z1765⟩,(R (R Z2679 u84 84) u120 120),Z3641⟩,⟨⟨(R u93 Z1070 93),(R (R Z5720 u96 96) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,(R Z6752 u24 24),Z1968,Z1968⟩,Z2972,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4699 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,Z6034,Z1360,Z1360⟩,⟨(R u45 Z2304 45),(R Z7507 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3183⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R (R (R Z5368 u84 84) u96 96) u112 112),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u29 Z1508 29),Z6350,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),Z7694,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5580 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,Z6536,Z1822,Z1822⟩,Z2770,Z3741⟩,⟨⟨Z1133,(R Z5751 u96 96),Z1133,Z1133⟩,⟨(R u103 Z2026 103),Z6815,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2994,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4492,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1175,Z5841,Z1175,Z1175⟩,⟨Z2133,Z6850,Z2133,Z2133⟩,Z3035⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R (R Z5133 u78 78) u112 112),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1412,Z6146,Z1412,Z1412⟩,⟨(R u45 Z2336 45),Z7543,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u76 Z500 76),(R Z5416 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6416,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2578 49),Z7789,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3528⟩,⟨⟨Z954,Z5641,Z954,Z954⟩,⟨Z1854,Z6596,Z1854,Z1854⟩,(R Z2835 u120 120),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4542 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),Z5958,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2197 44),Z7011,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u64 Z3059 64)⟩,⟨⟨Z292,(R (R Z5224 u79 79) u96 96),Z292,Z292⟩,⟨(R u76 Z1449 76),Z6200,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7594,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3323⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5468 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1749,(R Z6456 u24 24),Z1749,Z1749⟩,(R u113 Z2616 113),Z3594⟩,⟨⟨Z998,(R Z5699 u112 112),Z998,Z998⟩,⟨Z1928,Z6676,Z1928,Z1928⟩,(R u113 Z2934 113),(R Z3911 u84 84)⟩⟩,⟨⟨⟨Z87,Z4649,Z87,Z87⟩,⟨Z1335,Z6000,Z1335,Z1335⟩,⟨(R u44 Z2245 44),(R Z7340 u24 24),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z5342 u84 84),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1495 93),Z6252,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R Z7649 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3382⟩,⟨⟨Z688,(R Z5535 u96 96),Z688,Z688⟩,⟨Z1789,Z6496,Z1789,Z1789⟩,(R u49 Z2693 49),Z3647⟩,⟨⟨(R u93 Z1083 93),(R (R Z5733 u96 96) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,Z6796,Z1973,Z1973⟩,Z2978,(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4705 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1370,(R Z6056 u24 24),Z1370,Z1370⟩,⟨(R u109 Z2315 109),Z7512,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u1 Z415 1),(R Z5373 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1533 93),Z6366,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2530 49),Z7709,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3456⟩,⟨⟨Z883,(R Z5598 u96 96),Z883,Z883⟩,⟨(R u44 Z1827 44),Z6550,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2780,Z3767⟩,⟨⟨Z1139,(R Z5769 u112 112),Z1139,Z1139⟩,⟨Z2030,(R Z6823 u24 24),Z2030,Z2030⟩,Z3009,(R Z4351 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4515 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1181,(R Z5846 u112 112),Z1181,Z1181⟩,⟨(R u44 Z2152 44),Z6858,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3043⟩,⟨⟨Z247,(R (R (R Z5143 u78 78) u96 96) u112 112),Z247,Z247⟩,⟨Z1417,Z6156,Z1417,Z1417⟩,⟨(R u109 Z2360 109),(R Z7568 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3277 64)⟩,⟨⟨Z512,Z5434,Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6428,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z7844,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3540⟩,⟨⟨Z962,Z5652,Z962,Z962⟩,⟨Z1863,Z6616,Z1863,Z1863⟩,(R u64 (R u56 Z2845 56) 64),Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4547 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),Z5968,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2215,(R Z7203 u24 24),Z2215,Z2215⟩,(R u44 Z3066 44)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R Z5263 u79 79) u96 96) u112 112),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1483 29),Z6214,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2493 49),Z7625,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3327⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5489 u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1755,(R Z6464 u24 24),Z1755,Z1755⟩,(R u56 Z2647 56),Z3614⟩,⟨⟨Z1005,(R Z5708 u96 96),Z1005,Z1005⟩,⟨Z1940,Z6682,Z1940,Z1940⟩,Z2953,(R (R Z4148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4668,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1349,Z6012,Z1349,Z1349⟩,⟨(R u44 Z2253 44),Z7490,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u72 Z391 72),(R Z5351 u84 84),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1499 93),Z6272,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),(R Z7664 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3412⟩,⟨⟨(R Z745 u16 16),(R Z5540 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1799,Z6512,Z1799,Z1799⟩,Z2731,Z3691⟩,⟨⟨(R Z1116 u24 24),(R (R Z5738 u96 96) u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2004 103),Z6801,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2985,(R Z4285 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5062 u78 78) u79 79) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1383,Z6078,Z1383,Z1383⟩,⟨(R u109 Z2319 109),Z7519,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3216 64)⟩,⟨⟨Z455,(R Z5379 u84 84),Z455,Z455⟩,⟨(R u29 Z1556 29),Z6378,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),Z7733,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3464⟩,⟨⟨Z907,(R Z5606 u96 96),Z907,Z907⟩,⟨Z1831,Z6558,Z1831,Z1831⟩,(R Z2784 u120 120),Z3797⟩,⟨⟨Z1144,(R Z5780 u112 112),Z1144,Z1144⟩,⟨(R (R Z2052 u8 8) u39 39),Z6830,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3022,(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4527 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1196,Z5860,Z1196,Z1196⟩,⟨Z2182,Z6878,Z2182,Z2182⟩,Z3047⟩,⟨⟨Z267,(R (R Z5152 u78 78) u112 112),Z267,Z267⟩,⟨Z1424,Z6182,Z1424,Z1424⟩,⟨Z2382,(R Z7574 u24 24),Z2382,Z2382⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z531,Z5452,Z531,Z531⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2602 113),Z3572⟩,⟨⟨(R Z984 u84 84),(R Z5661 u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1870 u108 108),Z6656,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u56 Z2852 56),Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4552 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1315,(R Z5982 u24 24),Z1315,Z1315⟩,⟨(R Z2236 u108 108),(R Z7227 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u64 (R u44 Z3071 44) 64)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z5280 u79 79) u112 112),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1487 93),Z6222,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2498 49),(R Z7637 u24 24),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3351⟩,⟨⟨(R u76 Z605 76),(R Z5502 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1760,(R Z6476 u24 24),Z1760,Z1760⟩,(R Z2675 u120 120),Z3632⟩,⟨⟨(R u29 Z1044 29),(R Z5715 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,Z6692,Z1962,Z1962⟩,Z2965,(R (R Z4212 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4675 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1356,Z6020,Z1356,Z1356⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z7502 u24 24),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u72 Z395 72),(R (R Z5358 u84 84) u112 112),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u29 Z1504 29),Z6282,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2522,Z7688,Z2522,Z2522⟩,Z3422⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5567 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,Z6520,Z1815,Z1815⟩,(R u56 Z2749 56),Z3729⟩,⟨⟨(R Z1121 u24 24),(R (R Z5744 u96 96) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2020 103),Z6807,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2989,(R Z4302 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5096 u78 78),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1395,Z6090,Z1395,Z1395⟩,⟨(R u109 Z2323 109),Z7527,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z476,(R Z5397 u84 84),Z476,Z476⟩,⟨(R u29 Z1566 29),(R Z6402 u24 24),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),Z7742,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3495⟩,⟨⟨(R Z930 u84 84),Z5618,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u44 Z1835 44),Z6572,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u56 Z2796 56),Z3823⟩,⟨⟨Z1148,(R Z5797 u112 112),Z1148,Z1148⟩,⟨(R u72 Z2069 72),Z6835,(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3026,(R Z4427 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4472 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1170 u24 24),(R Z5810 u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2121 109),Z6843,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3032⟩,⟨⟨(R u76 (R u72 Z172 72) 76),(R (R Z5122 u78 78) u112 112),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1409,(R Z6122 u24 24),Z1409,Z1409⟩,⟨Z2329,Z7540,Z2329,Z2329⟩,(R u64 Z3267 64)⟩,⟨⟨(R u76 Z489 76),(R (R Z5410 u84 84) u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1592 93),Z6410,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,Z7763,Z2575,Z2575⟩,Z3506⟩,⟨⟨Z941,Z5637,Z941,Z941⟩,⟨Z1847,Z6586,Z1847,Z1847⟩,(R u103 Z2830 103),Z3848⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4534 u96 96) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u72 Z1230 72),Z5935,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2187,Z6982,Z2187,Z2187⟩,(R u44 Z3055 44)⟩,⟨⟨(R u72 Z285 72),(R (R Z5185 u78 78) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1439 u12 12),Z6192,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2398 45),Z7589,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3319⟩,⟨⟨(R u76 Z547 76),(R Z5461 u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1735,(R Z6450 u24 24),Z1735,Z1735⟩,(R u113 Z2613 113),Z3586⟩,⟨⟨Z992,(R Z5693 u112 112),Z992,Z992⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6666,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2921 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4603 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1328,Z5992,Z1328,Z1328⟩,⟨Z2241,Z7324,Z2241,Z2241⟩,Z3093⟩,⟨⟨(R u72 Z383 72),(R Z5317 u84 84),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1492 93),Z6244,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R Z7644 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3359⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5526,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1786 u39 39),(R Z6486 u24 24),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R (R Z2680 u84 84) u120 120),Z3642⟩,⟨⟨(R u93 Z1076 93),(R Z5722 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z6793,Z1969,Z1969⟩,Z2973,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4702 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1362,Z6046,Z1362,Z1362⟩,⟨(R u45 Z2312 45),(R Z7508 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3201⟩,⟨⟨(R u72 Z402 72),(R (R Z5370 u84 84) u96 96),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u29 Z1509 29),(R Z6354 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2527 49),Z7700,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5591,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1823 44),Z6540,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2777,Z3756⟩,⟨⟨Z1134,(R Z5752 u96 96),Z1134,Z1134⟩,⟨(R u103 Z2027 103),(R Z6818 u24 24),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2996,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4494 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1178,Z5842,Z1178,Z1178⟩,⟨Z2136,Z6851,Z2136,Z2136⟩,Z3037⟩,⟨⟨(R u1 Z195 1),(R (R Z5138 u78 78) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1413,Z6150,Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z7544,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R u76 Z501 76),(R Z5417 u84 84),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6418,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z7791,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3531⟩,⟨⟨Z957,(R Z5644 u112 112),Z957,Z957⟩,⟨Z1856,Z6608,Z1856,Z1856⟩,(R u56 Z2841 56),Z3855⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4543 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),Z5962,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2198 44),Z7029,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u44 Z3060 44)⟩,⟨⟨(R Z298 u78 78),(R (R Z5230 u79 79) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u76 Z1455 76),Z6204,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z7602,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3324⟩,⟨⟨(R u76 Z593 76),Z5474,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1750,(R Z6458 u24 24),Z1750,Z1750⟩,(R u113 Z2617 113),Z3595⟩,⟨⟨Z999,(R Z5700 u112 112),Z999,Z999⟩,⟨Z1936,Z6678,Z1936,Z1936⟩,(R u113 Z2939 113),(R (R Z4126 u78 78) u84 84)⟩⟩,⟨⟨⟨Z88,Z4652,Z88,Z88⟩,⟨Z1344,Z6006,Z1344,Z1344⟩,⟨(R u44 Z2247 44),Z7357,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5345 u84 84),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1496 93),Z6254,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),(R Z7652 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3384⟩,⟨⟨(R Z694 u16 16),(R Z5536 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u103 Z1796 103),Z6500,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2708 113),Z3649⟩,⟨⟨Z1091,(R Z5735 u96 96),Z1091,Z1091⟩,⟨Z1974,Z6797,Z1974,Z1974⟩,Z2979,(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4706 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1374,Z6058,Z1374,Z1374⟩,⟨(R u109 Z2316 109),Z7514,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z5375 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1535 93),Z6368,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),Z7721,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3460⟩,⟨⟨Z894,(R Z5601 u96 96),Z894,Z894⟩,⟨Z1828,Z6552,Z1828,Z1828⟩,(R Z2781 u120 120),Z3773⟩,⟨⟨Z1140,Z5771,Z1140,Z1140⟩,⟨(R u56 Z2042 56),(R Z6824 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3018,(R Z4352 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4518 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1184,(R Z5854 u112 112),Z1184,Z1184⟩,⟨Z2156,Z6860,Z2156,Z2156⟩,Z3044⟩,⟨⟨Z255,(R (R Z5145 u78 78) u96 96),Z255,Z255⟩,⟨Z1418,Z6158,Z1418,Z1418⟩,⟨(R u109 Z2361 109),(R Z7570 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z524,Z5437,Z524,Z524⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6430,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z7846,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3542⟩,⟨⟨Z979,(R Z5657 u96 96),Z979,Z979⟩,⟨(R Z1866 u108 108),Z6620,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u56 Z2846 56),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4548 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1299 93),Z5974,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,Z7207,Z2229,Z2229⟩,Z3067⟩,⟨⟨(R u72 Z329 72),(R (R Z5265 u79 79) u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1484 93),Z6216,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2494 49),(R Z7633 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3328⟩,⟨⟨(R u76 Z599 76),(R Z5494 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1756,(R Z6470 u24 24),Z1756,Z1756⟩,Z2652,Z3615⟩,⟨⟨Z1009,(R Z5710 u96 96),Z1009,Z1009⟩,⟨Z1943,Z6683,Z1943,Z1943⟩,Z2959,(R Z4165 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1353,Z6014,Z1353,Z1353⟩,⟨(R u44 Z2254 44),Z7493,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u72 Z392 72),(R (R Z5352 u84 84) u96 96),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1501 29),Z6274,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2517 113),(R Z7675 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3413⟩,⟨⟨(R Z747 u16 16),(R Z5541 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1800,Z6514,Z1800,Z1800⟩,Z2734,Z3719⟩,⟨⟨(R Z1117 u24 24),(R Z5740 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2009 103),Z6802,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2986,(R Z4288 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5068 u78 78) u79 79) u112 112),Z141,Z141⟩,⟨Z1388,Z6080,Z1388,Z1388⟩,⟨(R u109 Z2320 109),Z7522,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3237⟩,⟨⟨Z459,(R Z5380 u84 84),Z459,Z459⟩,⟨(R u29 Z1557 29),Z6382,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2551 113),Z7735,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3465⟩,⟨⟨Z926,(R Z5607 u96 96),Z926,Z926⟩,⟨(R u44 Z1832 44),Z6560,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2785,Z3799⟩,⟨⟨Z1145,(R Z5781 u112 112),Z1145,Z1145⟩,⟨(R u103 Z2057 103),Z6831,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3023,(R Z4403 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4528 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1197,Z5861,Z1197,Z1197⟩,⟨(R Z2183 u108 108),Z6951,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3049⟩,⟨⟨(R Z268 u8 8),(R (R Z5160 u78 78) u112 112),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1426,Z6184,Z1426,Z1426⟩,⟨(R u45 Z2385 45),(R Z7575 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R Z536 u12 12),(R Z5454 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1712,Z6438,Z1712,Z1712⟩,(R u113 Z2603 113),Z3575⟩,⟨⟨(R Z985 u84 84),(R Z5662 u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1894 u39 39),Z6658,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u64 (R u56 Z2854 56) 64),Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4554,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1321,(R Z5984 u24 24),Z1321,Z1321⟩,⟨(R Z2237 u108 108),Z7285,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u103 Z345 103),(R Z5292 u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1488 93),Z6224,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2499 49),(R Z7638 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3352⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5508,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1761,(R Z6478 u24 24),Z1761,Z1761⟩,(R (R Z2676 u84 84) u120 120),Z3633⟩,⟨⟨(R u29 Z1050 29),(R Z5716 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1963,Z6694,Z1963,Z1963⟩,Z2967,(R Z4229 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4689,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1357,Z6022,Z1357,Z1357⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7503 u24 24),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z5360 u84 84),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1505 29),Z6284,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2523 49),Z7689,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3424⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5572 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z6524,Z1818,Z1818⟩,(R u56 Z2750 56),Z3730⟩,⟨⟨Z1122,(R (R Z5745 u96 96) u112 112),Z1122,Z1122⟩,⟨(R u103 Z2022 103),Z6810,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2990,(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5097 u78 78) u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1396,Z6094,Z1396,Z1396⟩,⟨(R u109 Z2324 109),Z7528,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z477,(R Z5401 u84 84),Z477,Z477⟩,⟨(R u29 Z1567 29),(R Z6403 u24 24),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),Z7743,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3496⟩,⟨⟨(R Z931 u84 84),(R Z5620 u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u44 Z1836 44),Z6578,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2813 u39 39),Z3825⟩,⟨⟨Z1160,Z5800,Z1160,Z1160⟩,⟨(R u45 Z2084 45),Z6836,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3028,(R Z4428 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4490,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1172 u24 24),(R Z5838 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2122 109),Z6845,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3033⟩,⟨⟨(R u76 (R u72 Z178 72) 76),(R (R Z5127 u78 78) u96 96),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1410,Z6126,Z1410,Z1410⟩,⟨(R u45 Z2333 45),Z7541,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 Z3268 64)⟩,⟨⟨Z495,(R (R Z5411 u84 84) u112 112),Z495,Z495⟩,⟨(R u93 Z1594 93),Z6412,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z7771,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3512⟩,⟨⟨Z942,(R Z5638 u112 112),Z942,Z942⟩,⟨Z1848,Z6588,Z1848,Z1848⟩,Z2831,Z3849⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4535 u96 96) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z5954,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R Z2188 u108 108),Z6993,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3056⟩,⟨⟨(R u72 Z286 72),(R (R Z5186 u78 78) u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u76 Z1442 76),Z6194,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7592,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3320⟩,⟨⟨(R u76 Z548 76),(R Z5462 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1736,(R Z6452 u24 24),Z1736,Z1736⟩,(R u113 Z2614 113),Z3589⟩,⟨⟨Z993,Z5695,Z993,Z993⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6668,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2927 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4604 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1329,Z5994,Z1329,Z1329⟩,⟨(R u44 Z2243 44),(R Z7337 u24 24),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5318 u84 84),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1493 93),(R Z6246 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R Z7647 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3372⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5527 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1787 u39 39),(R Z6488 u24 24),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2681,Z3644⟩,⟨⟨(R u93 Z1077 93),(R Z5723 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,(R Z6794 u24 24),Z1971,Z1971⟩,Z2975,(R (R Z4270 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4703 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1368,Z6050,Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R Z7509 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z406,(R (R Z5371 u84 84) u96 96),Z406,Z406⟩,⟨(R u29 Z1510 29),Z6358,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2528 49),Z7702,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5593 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,Z6546,Z1825,Z1825⟩,Z2778,Z3763⟩,⟨⟨Z1136,Z5754,Z1136,Z1136⟩,⟨(R u103 Z2028 103),(R Z6819 u24 24),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2997,Z4345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4495 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1179,(R Z5844 u112 112),Z1179,Z1179⟩,⟨(R u44 Z2150 44),Z6853,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3038⟩,⟨⟨(R u1 Z201 1),(R (R Z5141 u78 78) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1414,Z6152,Z1414,Z1414⟩,⟨(R u45 Z2338 45),Z7559,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3274 64)⟩,⟨⟨Z505,(R Z5420 u96 96),Z505,Z505⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),Z7810,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3536⟩,⟨⟨Z959,(R Z5645 u112 112),Z959,Z959⟩,⟨Z1857,Z6610,Z1857,Z1857⟩,(R u64 (R u56 Z2842 56) 64),Z3856⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4544 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),Z5964,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2199 44),Z7087,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3061⟩,⟨⟨Z300,(R Z5252 u79 79),Z300,Z300⟩,⟨(R (R Z1461 u84 84) u96 96),Z6210,(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u49 Z2490 49),Z7606,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨(R u76 Z594 76),(R Z5476 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1751,(R Z6460 u24 24),Z1751,Z1751⟩,Z2628,Z3596⟩,⟨⟨Z1003,(R Z5701 u112 112),Z1003,Z1003⟩,⟨Z1937,Z6680,Z1937,Z1937⟩,Z2942,(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4654 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1347,Z6008,Z1347,Z1347⟩,⟨(R u44 Z2248 44),Z7390,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u72 Z389 72),(R Z5346 u84 84),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u93 Z1497 93),Z6256,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),(R Z7655 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3385⟩,⟨⟨(R Z695 u16 16),(R (R Z5537 u96 96) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u103 Z1797 103),Z6504,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2719 113),Z3651⟩,⟨⟨Z1095,(R Z5736 u96 96),Z1095,Z1095⟩,⟨Z1975,Z6798,Z1975,Z1975⟩,Z2983,(R Z4278 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4707 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1380,Z6062,Z1380,Z1380⟩,⟨(R u109 Z2317 109),Z7516,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3209⟩,⟨⟨(R u65 Z441 65),(R Z5376 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1554 29),Z6370,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),Z7725,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3462⟩,⟨⟨Z895,(R (R Z5603 u96 96) u112 112),Z895,Z895⟩,⟨(R u44 Z1829 44),Z6554,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2782 u120 120),Z3793⟩,⟨⟨Z1142,Z5772,Z1142,Z1142⟩,⟨(R u56 Z2044 56),(R Z6826 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3020,(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4519 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,(R Z5855 u112 112),Z1193,Z1193⟩,⟨Z2171,Z6875,Z2171,Z2171⟩,Z3045⟩,⟨⟨Z256,(R (R Z5146 u78 78) u96 96),Z256,Z256⟩,⟨Z1420,Z6170,Z1420,Z1420⟩,⟨(R u109 Z2363 109),(R Z7572 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z525,(R Z5438 u112 112),Z525,Z525⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2590 49),Z3564⟩,⟨⟨Z980,(R (R Z5658 u96 96) u112 112),Z980,Z980⟩,⟨(R Z1868 u108 108),Z6624,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u64 (R u56 Z2848 56) 64),Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4550 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1304,Z5978,Z1304,Z1304⟩,⟨Z2232,Z7210,Z2232,Z2232⟩,(R u44 Z3068 44)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5266 u79 79) u96 96),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1485 93),Z6218,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2496 49),(R Z7634 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3333⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5500 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1757,(R Z6472 u24 24),Z1757,Z1757⟩,Z2662,Z3617⟩,⟨⟨(R Z1015 u24 24),(R (R Z5712 u96 96) u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1956,Z6684,Z1956,Z1956⟩,Z2962,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4673 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1354,Z6016,Z1354,Z1354⟩,⟨(R u44 Z2263 44),Z7495,(R u44 Z2263 44),(R u44 Z2263 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z5353 u84 84),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1502 29),Z6276,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),(R Z7679 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3417⟩,⟨⟨(R Z748 u16 16),Z5550,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1808 103),Z6516,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2742,Z3725⟩,⟨⟨(R Z1118 u24 24),(R Z5741 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2010 103),Z6803,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2987,(R Z4292 u84 84)⟩⟩,⟨⟨⟨Z151,(R (R (R Z5077 u78 78) u84 84) u96 96),Z151,Z151⟩,⟨Z1391,Z6082,Z1391,Z1391⟩,⟨(R u109 Z2321 109),Z7523,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3255⟩,⟨⟨Z465,(R (R Z5385 u84 84) u112 112),Z465,Z465⟩,⟨(R u29 Z1564 29),Z6386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),Z7736,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3489⟩,⟨⟨Z927,Z5610,Z927,Z927⟩,⟨(R u44 Z1833 44),Z6562,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2786 u120 120),Z3800⟩,⟨⟨Z1146,Z5786,Z1146,Z1146⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6833,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,Z3024,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4531 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1198,(R Z5866 u112 112),Z1198,Z1198⟩,⟨(R Z2184 u108 108),Z6954,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3051⟩,⟨⟨(R Z270 u8 8),(R (R Z5173 u78 78) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1431,(R Z6186 u24 24),Z1431,Z1431⟩,⟨(R u45 Z2386 45),Z7580,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R u76 Z541 76),(R Z5457 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1723,Z6440,Z1723,Z1723⟩,(R u113 Z2604 113),Z3581⟩,⟨⟨(R Z986 u84 84),Z5669,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6660,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u64 (R u56 Z2857 56) 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4568,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,Z5986,Z1322,Z1322⟩,⟨(R Z2238 u108 108),(R Z7308 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3080⟩,⟨⟨(R u72 Z380 72),(R (R Z5304 u79 79) u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1489 93),Z6226,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),(R Z7639 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3353⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5510 u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1762,(R Z6480 u24 24),Z1762,Z1762⟩,(R (R Z2677 u84 84) u120 120),Z3637⟩,⟨⟨(R u29 Z1056 29),(R Z5718 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1966,Z6696,Z1966,Z1966⟩,Z2969,(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4692,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1358,Z6024,Z1358,Z1358⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z7504 u24 24),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3158⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5362 u84 84),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1506 29),Z6286,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2524 49),Z7692,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5578 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1820 44),Z6528,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2768,Z3732⟩,⟨⟨Z1128,(R (R Z5746 u96 96) u112 112),Z1128,Z1128⟩,⟨(R u103 Z2024 103),Z6812,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2991,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5104 u78 78) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1406,Z6102,Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z7531,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z478,(R Z5405 u84 84),Z478,Z478⟩,⟨(R u29 Z1568 29),(R Z6404 u24 24),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),Z7745,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3498⟩,⟨⟨(R Z932 u84 84),(R Z5633 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1837,Z6580,Z1837,Z1837⟩,(R u103 Z2827 103),Z3830⟩,⟨⟨Z1165,(R Z5802 u112 112),Z1165,Z1165⟩,⟨(R u109 Z2110 109),Z6839,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3029,(R Z4450 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23654 ok23654)
