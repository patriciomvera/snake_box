import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s17490 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896125292435443646508) (lf 57349) (lf 57349)) (node (lf 65424633159703) (lf 6051198666989325418510) (lf 65424633159703) (lf 65424633159703)) (lf 1925315) (lf 3342663)) (node (node (lf 1155085) (lf 9298122882434240004148) (lf 1155085) (lf 1155085)) (node (lf 15369674949) (lf 7674584206371291693076) (lf 15369674949) (lf 15369674949)) (lf 132507057873069) (lf 100066497314846)) (node (node (lf 963870385950048390) (lf 9298239989218691383372) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6510223439) (lf 9002758795676143108132) (lf 6510223439) (lf 6510223439)) (lf 13798705064518622167126) (lf 963856087935860764)) (node (node (lf 12416589961) (lf 7969786148149640167432) (lf 12416589961) (lf 12416589961)) (lf 136904298930391) (lf 3219847) (lf 954858784151683102))) (node (node (node (lf 1597587) (lf 9150666019036560490540) (lf 1597587) (lf 1597587)) (node (lf 8120639541) (lf 8781325797102559870990) (lf 8120639541) (lf 8120639541)) (lf 16443547845) (lf 3391835)) (node (node (lf 43433863667727) (lf 954863182198456374) (lf 43433863667727) (lf 43433863667727)) (node (lf 15638077637) (lf 8560262109091584475156) (lf 15638077637) (lf 15638077637)) (lf 16175194287) (lf 1135001675037114412)) (node (node (lf 1261056277933621256) (lf 9150666041026793046100) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 48933972369477) (lf 8781478931584518651940) (lf 48933972369477) (lf 48933972369477)) (lf 8121147497) (lf 6641611578635998052380)) (node (node (lf 97318390243469) (lf 5534689831825006821388) (lf 97318390243469) (lf 97318390243469)) (lf 1827027) (lf 3440925) (lf 1135007169977434142))) (node (node (node (lf 11074183301) (lf 954858784151945262) (lf 11074183301) (lf 11074183301)) (node (lf 1581213) (lf 7969786151448175050766) (lf 1581213) (lf 1581213)) (lf 16040911047) (lf 3342697)) (node (node (lf 5436219401) (lf 9150503900445091135552) (lf 5436219401) (lf 5436219401)) (node (lf 15772246155) (lf 7305703369191469744150) (lf 15772246155) (lf 15772246155)) (lf 7583965233) (lf 1135007172595253302)) (node (node (lf 15101075613) (lf 5534653800828964536328) (lf 15101075613) (lf 15101075613)) (node (lf 9003002018649834406036) (lf 9076734923155465437220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905641107641) (lf 8855301932278463594524)) (node (node (lf 96768768655502) (lf 7231862344203410636812) (lf 96768768655502) (lf 96768768655502)) (lf 16980353237) (lf 3326247) (lf 131948912164894))) (node (node (node (lf 13355786375) (lf 9150449850652492824628) (lf 13355786375) (lf 13355786375)) (node (lf 1441187619047669808) (lf 8781695092272004923406) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1974505) (lf 3506557)) (node (node (lf 117108525670533) (lf 9298167925027583557696) (lf 117108525670533) (lf 117108525670533)) (node (lf 8117504253868195217548) (lf 8560226081394077073430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329169461) (lf 138551552344142)) (node (node (lf 1368103) (lf 7969660047360073564168) (lf 1368103) (lf 1368103)) (node (lf 122609976533143) (lf 7969930285327948841008) (lf 122609976533143) (lf 122609976533143)) (lf 1949918) (lf 8855401011470265925660)) (node (node (lf 16174817457) (lf 8707691942095406694412) (lf 16174817457) (lf 16174817457)) (lf 15101305041) (lf 3359035) (lf 7822203208151649861676)))) (node (node (node (node (lf 1138821) (lf 9298077842039919706156) (lf 1138821) (lf 1138821)) (node (lf 135802102669463) (lf 7969660050658608447502) (lf 135802102669463) (lf 135802102669463)) (lf 1876069) (lf 3359055)) (node (node (lf 42334217805837) (lf 9150666023434607001652) (lf 42334217805837) (lf 42334217805837)) (node (lf 12027736546106338197510) (lf 9002758786880050085908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139104396091597) (lf 117658683621406)) (node (node (lf 5972877333) (lf 1135023662652096590) (lf 5972877333) (lf 5972877333)) (node (lf 12396716473473078771788) (lf 7305703376888051138596) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 16712130791) (lf 6420241642551826022428)) (node (node (lf 828759099600830600) (lf 8707691939896383438856) (lf 828759099600830600) (lf 828759099600830600)) (lf 16711950553) (lf 3514795) (lf 1135002771930857502))) (node (node (node (lf 2483134469) (lf 7084369475098456277038) (lf 2483134469) (lf 2483134469)) (node (lf 12953526455) (lf 7231862345302922264590) (lf 12953526455) (lf 12953526455)) (lf 1892455) (lf 3539291)) (node (node (lf 11678113930) (lf 1135007169977630774) (lf 11678113930) (lf 11678113930)) (node (lf 15637979273) (lf 9076897043945958047764) (lf 15637979273) (lf 15637979273)) (lf 1974385) (lf 95668451000366)) (node (node (lf 1279038238836817932) (lf 9298239994716249522262) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 51132995510293) (lf 7674728330355460833316) (lf 51132995510293) (lf 51132995510293)) (lf 8121131113) (lf 7527082315773431414812)) (node (node (lf 130304007577741) (lf 7231790286609372577804) (lf 130304007577741) (lf 130304007577741)) (lf 8389402717) (lf 3359007) (lf 963875879145439262))) (node (node (node (lf 1543577607) (lf 1135002771931119662) (lf 1543577607) (lf 1543577607)) (node (lf 2072757) (lf 7674674275065304383502) (lf 2072757) (lf 2072757)) (lf 15503777959) (lf 3482023)) (node (node (lf 1225023082331209736) (lf 1080969471202017344) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 44535388921869) (lf 8707655918795945803798) (lf 44535388921869) (lf 44535388921869)) (lf 1085498367919587536) (lf 1008911880586788928)) (node (node (lf 1835200) (lf 7969624018563054534664) (lf 1835200) (lf 1835200)) (node (lf 48934106587207) (lf 6789194543922755797030) (lf 48934106587207) (lf 48934106587207)) (lf 9187586568371679461560) (lf 7822338307344378200092)) (node (node (lf 3288719405) (lf 8707601870102859120652) (lf 3288719405) (lf 3288719405)) (lf 6376054863) (lf 3457327) (lf 1008922871206674462))) (node (node (node (lf 13355901063) (lf 8855355988668131672116) (lf 13355901063) (lf 13355901063)) (node (lf 565315) (lf 6789077440436839301140) (lf 565315) (lf 565315)) (lf 15906726091) (lf 3244417)) (node (node (lf 954862087049461892) (lf 954875276826361932) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 44535523139655) (lf 8707908120375079010326) (lf 44535523139655) (lf 44535523139655)) (lf 139104933028053) (lf 1135024764781297750)) (node (node (lf 12282355879) (lf 6493929528659879837704) (lf 12282355879) (lf 12282355879)) (node (lf 9076770979996205891734) (lf 7674728341350577111096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8389533793) (lf 9298239962830412316700)) (node (node (lf 1482805) (lf 8560181039900245147660) (lf 1482805) (lf 1482805)) (lf 876645) (lf 3408193) (lf 8855247897879028072492)))) (node (node (node (node (lf 1138823) (lf 1135001672419491884) (lf 1138823) (lf 1138823)) (node (lf 1107986675685179542) (lf 6493929531958414721038) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 7047258149) (lf 3244369)) (node (node (lf 918828891447050372) (lf 7896071254737473241142) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 14564253893) (lf 9002803822876323872788) (lf 14564253893) (lf 14564253893)) (lf 8855504637150434525356) (lf 138549404860446)) (node (node (lf 3825377289) (lf 1117024657037197390) (lf 3825377289) (lf 3825377289)) (node (lf 131956429430988) (lf 9002803831672416895012) (lf 131956429430988) (lf 131956429430988)) (lf 16577880279) (lf 7527046286976412385308)) (node (node (lf 1044936280432214152) (lf 8781695088973470040072) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 778323) (lf 3408145) (lf 1116991671687872542))) (node (node (node (lf 4630814725) (lf 9150404811357684154414) (lf 4630814725) (lf 4630814725)) (node (lf 16711622837) (lf 8560027918612425900046) (lf 16711622837) (lf 16711622837)) (lf 7047274535) (lf 3514795)) (node (node (lf 3288457229) (lf 8855446061760190873654) (lf 3288457229) (lf 3288457229)) (node (lf 1044953874766020804) (lf 7231862349700968775702) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 7584210993) (lf 1135002774548742190)) (node (node (lf 10537312397) (lf 9298276029010826690656) (lf 10537312397) (lf 10537312397)) (node (lf 134704470319253) (lf 7969885242734605287460) (lf 134704470319253) (lf 134704470319253)) (lf 8121032793) (lf 9297969746852769595420)) (node (node (lf 34637904994343) (lf 6493929530858903093260) (lf 34637904994343) (lf 34637904994343)) (lf 8389369933) (lf 3490079) (lf 112155421147166))) (node (node (node (lf 2617368583) (lf 9298122879135705120814) (lf 2617368583) (lf 2617368583)) (node (lf 4362592311) (lf 7674737325460087685134) (lf 4362592311) (lf 4362592311)) (lf 1621361844068098150) (lf 3342711)) (node (node (lf 14161207443) (lf 8855392024062220468288) (lf 14161207443) (lf 14161207443)) (node (lf 59928551661581) (lf 7305739397988488773654) (lf 59928551661581) (lf 59928551661581)) (lf 1990771) (lf 112163272900684)) (node (node (lf 1351843) (lf 6789041405042750504968) (lf 1351843) (lf 1351843)) (node (lf 65426780905495) (lf 7305739412282139934768) (lf 65426780905495) (lf 65426780905495)) (lf 2072701) (lf 9298077833243826683932)) (node (node (lf 7583703085) (lf 7969786150348663422988) (lf 7583703085) (lf 7583703085)) (lf 1843423) (lf 3244337) (lf 1080981565829988382))) (node (node (node (lf 1122439) (lf 1135006070466002996) (lf 1122439) (lf 1122439)) (node (lf 1663171) (lf 8559964871516177481748) (lf 1663171) (lf 1663171)) (lf 68727060930637) (lf 864780749122306076)) (node (node (lf 3691175955) (lf 8855392030659290234956) (lf 3691175955) (lf 3691175955)) (node (lf 52232104501263) (lf 6789149506826970382372) (lf 52232104501263) (lf 52232104501263)) (lf 9298276040563618513108) (lf 1135043456478969976)) (node (node (lf 11879637129) (lf 7969669054559328321544) (lf 11879637129) (lf 11879637129)) (node (lf 5973401685) (lf 8707908139066776682552) (lf 5973401685) (lf 5973401685)) (lf 8121098305) (lf 918828887084204062)) (node (node (lf 12416622741) (lf 8560262104693537964044) (lf 12416622741) (lf 12416622741)) (lf 1925349) (lf 3547567) (lf 9150404810258172526636)))) (node (node (node (node (lf 1204363) (lf 8855401020266358947884) (lf 1204363) (lf 1204363)) (node (lf 4362543159) (lf 7674521152677973508110) (lf 4362543159) (lf 4362543159)) (lf 15638241477) (lf 3359063)) (node (node (lf 3154239499) (lf 7822338321638029361206) (lf 3154239499) (lf 3154239499)) (node (lf 15638143175) (lf 9002839851673342902292) (lf 15638143175) (lf 15638143175)) (lf 62129856929839) (lf 918828892922937388)) (node (node (lf 1261038683465875464) (lf 9150548947436481200212) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16309199059) (lf 7674674287159932289060) (lf 16309199059) (lf 16309199059)) (lf 16577650871) (lf 8264916049926136627228)) (node (node (lf 59926672416805) (lf 6789041407241773760524) (lf 59926672416805) (lf 59926672416805)) (lf 104576584825608356753915930) (lf 3424537) (lf 100060793061406))) (node (node (node (lf 13221568645) (lf 7896071250339426730030) (lf 13221568645) (lf 13221568645)) (node (lf 516139) (lf 7674593210272011567118) (lf 516139) (lf 516139)) (lf 7986798631) (lf 3211625)) (node (node (lf 5436219407) (lf 918839882334961728) (lf 5436219407) (lf 5436219407)) (node (lf 1044953874766020744) (lf 8560027923010472411158) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 7584194609) (lf 1135006073083625524)) (node (node (lf 10551816850382935736334) (lf 936838887815544859) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 134705007206549) (lf 8560226089090658467876) (lf 134705007206549) (lf 134705007206549)) (lf 136905775554793) (lf 9150404801462079504412)) (node (node (lf 61026049777679) (lf 8559964867118130970636) (lf 61026049777679) (lf 61026049777679)) (lf 15101305037) (lf 3326245) (lf 1117004865827602462))) (node (node (node (lf 4765048839) (lf 9150404814656219037748) (lf 4765048839) (lf 4765048839)) (node (lf 4228309023) (lf 8560262105793049591822) (lf 4228309023) (lf 4228309023)) (lf 16175145189) (lf 3391869)) (node (node (lf 5704491029) (lf 9150548936441364922432) (lf 5704491029) (lf 5704491029)) (node (lf 130305886871693) (lf 7969876227838769135638) (lf 130305886871693) (lf 130305886871693)) (lf 2007157) (lf 123156241842254)) (node (node (lf 10773348927598900822020) (lf 5534689829625983565832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 135804250415303) (lf 7674728336952530599984) (lf 135804250415303) (lf 135804250415303)) (lf 139104597410012) (lf 1134992876326469660)) (node (node (lf 16174686383) (lf 7231952416195958210572) (lf 16174686383) (lf 16174686383)) (lf 12986944728738600517712) (lf 3359031) (lf 1135039055815114782))) (node (node (node (lf 80396297311661228071944203) (lf 9150539922645040398388) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11953940561512599404548) (lf 6493992585651732906004) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 110016824881924623630434348) (lf 1116982328255512604)) (node (node (lf 47832447049751) (lf 9150548943038434689100) (lf 47832447049751) (lf 47832447049751)) (node (lf 100949364644900102929465358) (lf 7969741127546529169444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9298262528114529304756) (lf 819740897712521244)) (node (node (lf 15637733513) (lf 9002686722688942260232) (lf 15637733513) (lf 15637733513)) (lf 12691900407449987498068) (lf 1729450434148171840) (lf 1116987273641295902)) (node (node (lf 16443154581) (lf 8781695091172493295628) (lf 16443154581) (lf 16443154581)) (lf 1925351) (lf 3342661) (lf 8855301941074556616748))))) (node (node (node (node (node (lf 548871) (lf 8265060173910305767468) (lf 548871) (lf 548871)) (node (lf 93694038668630720082395158) (lf 6493920524759159963662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1925283) (lf 3457357)) (node (node (lf 3020136461) (lf 8855446060660679245876) (lf 3020136461) (lf 3020136461)) (node (lf 8412670172895966150788) (lf 7969732111551181389844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104396091621) (lf 105564055535646)) (node (node (lf 117659959222406) (lf 9298276018015710412876) (lf 117659959222406) (lf 117659959222406)) (node (lf 7583965263) (lf 9076545771971115532324) (lf 7583965263) (lf 7583965263)) (lf 13798705064518622167094) (lf 1080949679992324124)) (node (node (lf 15637881009) (lf 9002803816279254106120) (lf 15637881009) (lf 15637881009)) (lf 15101272277) (lf 3350935) (lf 963865983540641822))) (node (node (node (lf 7158066364012550996100) (lf 9298239971626505338924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8120705081) (lf 6125057700878335901710) (lf 8120705081) (lf 8120705081)) (lf 16443547813) (lf 3440987)) (node (node (lf 95667109314694) (lf 963870381587415094) (lf 95667109314694) (lf 95667109314694)) (node (lf 14027366537) (lf 9002983966861419020308) (lf 14027366537) (lf 14027366537)) (lf 16040943791) (lf 810743601377476654)) (node (node (lf 237595) (lf 9298239993616737894484) (lf 237595) (lf 237595)) (node (lf 46734814781461) (lf 9002839860469435924516) (lf 46734814781461) (lf 46734814781461)) (lf 66528440295513) (lf 7895990175650529263644)) (node (node (lf 130304007577765) (lf 6051198665889813790732) (lf 130304007577765) (lf 130304007577765)) (lf 1827019) (lf 3473693) (lf 918839882200645662))) (node (node (node (lf 13221666949) (lf 963865983540903982) (lf 13221666949) (lf 13221666949)) (node (lf 2072769) (lf 8707655914397899292686) (lf 2072769) (lf 2072769)) (lf 16040911015) (lf 3506539)) (node (node (lf 1225023080049508360) (lf 9298077853035035983936) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1053954476615417994) (lf 7674638250666331865110) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 132507192107241) (lf 918839888039215168)) (node (node (lf 1573020) (lf 6493884492663606050824) (lf 1573020) (lf 1573020)) (node (lf 9002984002601856041108) (lf 8560262117887677497380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1121531563521933528) (lf 9150449837458353291292)) (node (node (lf 130853696299174) (lf 7305649320498383061004) (lf 130853696299174) (lf 130853696299174)) (lf 16980353229) (lf 3457325) (lf 136347495546910))) (node (node (node (lf 10134610055) (lf 9298023803242437673012) (lf 10134610055) (lf 10134610055)) (node (lf 1581241) (lf 9003056021156922195982) (lf 1581241) (lf 1581241)) (lf 2040041) (lf 3539325)) (node (node (lf 810733704834072708) (lf 9150666030031676768320) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8707800064226900869260) (lf 8560262110191096102934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905641320661) (lf 1080980471888609364)) (node (node (lf 10847144912193109418018) (lf 8707529810309797806088) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 135804116066455) (lf 9002947953457562779696) (lf 135804116066455) (lf 135804116066455)) (lf 8389599345) (lf 9150548916650155622428)) (node (node (lf 1080969475564880044) (lf 7674728317161321299980) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15101272273) (lf 3506491) (lf 8855220876281263800364)))) (node (node (node (node (lf 1204357) (lf 963864884029276204) (lf 1204357) (lf 1204357)) (node (lf 135801968320663) (lf 9002677718788222386190) (lf 135801968320663) (lf 135801968320663)) (lf 7315726437) (lf 3457359)) (node (node (lf 112711552966797) (lf 9298239976024551850036) (lf 112711552966797) (lf 112711552966797)) (node (lf 12027736550504384708614) (lf 6789194534027151147028) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 132507057627309) (lf 123156241842206)) (node (node (lf 3825393673) (lf 1080981565829988430) (lf 3825393673) (lf 3825393673)) (node (lf 15101206733) (lf 7674638258362913259556) (lf 15101206733) (lf 15101206733)) (lf 16712130775) (lf 6641602571436743295004)) (node (node (lf 1044936280432230564) (lf 7969930263337716285448) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1117015867454570708) (lf 3547567) (lf 864790088797028382))) (node (node (node (lf 4630618117) (lf 7527091332868290822190) (lf 4630618117) (lf 4630618117)) (node (lf 16711622839) (lf 7305649321597894688782) (lf 16711622839) (lf 16711622839)) (lf 7449944167) (lf 3318163)) (node (node (lf 11678113926) (lf 8855392018564662329398) (lf 11678113926) (lf 11678113926)) (node (lf 14564335753) (lf 6125057705276382412822) (lf 14564335753) (lf 14564335753)) (lf 7584211053) (lf 963865988708352046)) (node (node (lf 10478164980977407000588) (lf 9298276023513268551766) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 64327135043605) (lf 7969876235535350530084) (lf 64327135043605) (lf 64327135043605)) (lf 8121131097) (lf 7822230220953321111580)) (node (node (lf 130303739076749) (lf 7674512144379207122956) (lf 130303739076749) (lf 130303739076749)) (lf 6241820749) (lf 3408159) (lf 1080969471201902622))) (node (node (node (lf 2617319431) (lf 9150539919346505515054) (lf 2617319431) (lf 2617319431)) (node (lf 1417373) (lf 7969822180245194080270) (lf 1417373) (lf 1417373)) (lf 1908841) (lf 3162487)) (node (node (lf 1204243) (lf 1116998268757852224) (lf 1204243) (lf 1204243)) (node (lf 59928820162629) (lf 8781442895090918227990) (lf 59928820162629) (lf 59928820162629)) (lf 1085498367919390896) (lf 1080969474624847936)) (node (node (lf 15033958556) (lf 9002641686692668473352) (lf 15033958556) (lf 15033958556)) (node (lf 65426915254343) (lf 7674638259462424887334) (lf 65426915254343) (lf 65426915254343)) (lf 1121531562716496056) (lf 7896125283639350624284)) (node (node (lf 4362477615) (lf 9002749775282748817420) (lf 4362477615) (lf 4362477615)) (lf 6376054815) (lf 3506479) (lf 1080980466318344222))) (node (node (node (lf 13356032135) (lf 9298077846437966217268) (lf 13356032135) (lf 13356032135)) (node (lf 581699) (lf 7231799298206673846292) (lf 581699) (lf 581699)) (lf 16040943819) (lf 3277185)) (node (node (lf 7822230220957683957892) (lf 963882476215320652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 52232238784583) (lf 8781695096670051434518) (lf 52232238784583) (lf 52232238784583)) (lf 136905641205973) (lf 1117024659922944112)) (node (node (lf 15503646887) (lf 6789077433839769534472) (lf 15503646887) (lf 15503646887)) (node (lf 9076798002144061472918) (lf 8707746009480191049784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8389533761) (lf 9298275991627431346204)) (node (node (lf 31339638464533) (lf 7969930265536739541004) (lf 31339638464533) (lf 31339638464533)) (lf 942181) (lf 3440961) (lf 9297969755648862617644)))) (node (node (node (node (lf 1204359) (lf 7896161321232462676012) (lf 1204359) (lf 1204359)) (node (lf 1515577) (lf 6789077437138304417806) (lf 1515577) (lf 1515577)) (lf 7852564549) (lf 3391829)) (node (node (lf 918828892453707914) (lf 8855301946572114755638) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 13356277897) (lf 7674674278363839266836) (lf 13356277897) (lf 13356277897)) (lf 9298240007368015970476) (lf 783720904101576748)) (node (node (lf 5972860937) (lf 1135039055815114830) (lf 5972860937) (lf 5972860937)) (node (lf 1728595) (lf 9076590807967389319204) (lf 1728595) (lf 1728595)) (lf 16577880247) (lf 774704903049543708)) (node (node (lf 3154485291) (lf 8781713103371979554824) (lf 3154485291) (lf 3154485291)) (lf 778315) (lf 3457297) (lf 1135006070465789982))) (node (node (node (lf 9463472261) (lf 9297978763947629002798) (lf 9463472261) (lf 9463472261)) (node (lf 16711688377) (lf 8781388847497343172622) (lf 16711688377) (lf 16711688377)) (lf 7449927751) (lf 3195235)) (node (node (lf 5435940877) (lf 9150666024534118629430) (lf 5435940877) (lf 5435940877)) (node (lf 972891882010476680) (lf 7305649325995941199894) (lf 972891882010476680) (lf 972891882010476680)) (lf 7584194665) (lf 819754099167117364)) (node (node (lf 1286293) (lf 9298276037806919712880) (lf 1286293) (lf 1286293)) (node (lf 134704738771141) (lf 8560181053094384680996) (lf 134704738771141) (lf 134704738771141)) (lf 8121032761) (lf 7527091322972686172188)) (node (node (lf 26941189316623) (lf 6789077436038792790028) (lf 26941189316623) (lf 26941189316623)) (lf 6241755165) (lf 3178789) (lf 954875276826345502))) (node (node (node (lf 4764852231) (lf 9298276001523035996206) (lf 4764852231) (lf 4764852231)) (node (lf 4362592303) (lf 7969930266636251168782) (lf 4362592303) (lf 4362592303)) (lf 1621361844068098148) (lf 3449251)) (node (node (lf 1220629) (lf 9150539929242110165056) (lf 1220629) (lf 1220629)) (node (lf 100344237589254090412032012) (lf 7674674279463350894614) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986913395) (lf 1080976073842098252)) (node (node (lf 1368227) (lf 7674485120582419595272) (lf 1368227) (lf 1368227)) (node (lf 103367511432038939215151126) (lf 7674674293757002055728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389566573) (lf 963856087936253980)) (node (node (lf 7583834161) (lf 8560081960708442816524) (lf 7583834161) (lf 7583834161)) (lf 1827031) (lf 3391797) (lf 1117010363385823262))) (node (node (node (lf 1122437) (lf 7896161325630509187124) (lf 1122437) (lf 1122437)) (node (lf 1728707) (lf 8707538824106122330132) (lf 1728707) (lf 1728707)) (lf 68727060930605) (lf 918823944650850332)) (node (node (lf 3691241495) (lf 9150539935839179931724) (lf 3691241495) (lf 3691241495)) (node (lf 61028197523471) (lf 7231871364596804927524) (lf 61028197523471) (lf 61028197523471)) (lf 9298276040563618513076) (lf 774704900767727644)) (node (node (lf 15637815463) (lf 8559964864919107715080) (lf 15637815463) (lf 15637815463)) (node (lf 6510288983) (lf 8560262135479863541828) (lf 6510288983) (lf 6510288983)) (lf 8120967233) (lf 954857684640038942)) (node (node (lf 16443187381) (lf 8707836057283482812428) (lf 16443187381) (lf 16443187381)) (lf 1990885) (lf 3178821) (lf 7527136367765052981292)))) (node (node (node (node (lf 1335435) (lf 9150548925446248644652) (lf 1335435) (lf 1335435)) (node (lf 8120639543) (lf 7969669057857863204878) (lf 8120639543) (lf 8120639543)) (lf 16443613413) (lf 3424599)) (node (node (lf 3154370575) (lf 7896125297933001785398) (lf 3154370575) (lf 3154370575)) (node (lf 14564253833) (lf 8560172037099036901396) (lf 14564253833) (lf 14564253833)) (lf 62129856700463) (lf 1008900885470511148)) (node (node (lf 1261056275651919880) (lf 9298122900026426048596) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14295916691) (lf 7969822192339821985828) (lf 14295916691) (lf 14295916691)) (lf 9150697582724241866934) (lf 8855211860285916020764)) (node (node (lf 59926672416781) (lf 7674485122781442850828) (lf 59926672416781) (lf 59926672416781)) (lf 1827037) (lf 3490073) (lf 954863182198259742))) (node (node (node (lf 10000375941) (lf 8855301942174068244526) (lf 10000375941) (lf 10000375941)) (node (lf 11585104751532353863706) (lf 8560036925811680657422) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 6912794663) (lf 3228009)) (node (node (lf 3288440841) (lf 7822338327135587500096) (lf 3288440841) (lf 3288440841)) (node (lf 1044953874766004360) (lf 9076536757075279380502) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 7584161873) (lf 864791194952532022)) (node (node (lf 10551960965571011592206) (lf 936838890701586468) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 134704470204565) (lf 8707800041680603316260) (lf 134704470204565) (lf 134704470204565)) (lf 136905775554745) (lf 9297978754052024352796)) (node (node (lf 91277957943850287122169870) (lf 8707538819708075819020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16980386013) (lf 3162407) (lf 1135019264605519902))) (node (node (node (lf 9597689991) (lf 9297978767246163886132) (lf 9597689991) (lf 9597689991)) (node (lf 4228243487) (lf 8707836058382994440206) (lf 4228243487) (lf 4228243487)) (lf 16712016101) (lf 3416479)) (node (node (lf 5704687637) (lf 9298122889031309770816) (lf 5704687637) (lf 5704687637)) (node (lf 130306155323589) (lf 8560172038198548529174) (lf 130306155323589) (lf 130306155323589)) (lf 68727597867093) (lf 131954482479182)) (node (node (lf 12148121765) (lf 6493920521460625080328) (lf 12148121765) (lf 12148121765)) (node (lf 119311441649815) (lf 7674737344151785357360) (lf 119311441649815) (lf 119311441649815)) (lf 16510730462) (lf 8855392004271011168284)) (node (node (lf 12953460909) (lf 7674674273965792755724) (lf 12953460909) (lf 12953460909)) (lf 15101321433) (lf 3424567) (lf 1135043453861691422))) (node (node (node (lf 9597722763) (lf 9298113875234985246772) (lf 9597722763) (lf 9597722763)) (node (lf 11953940565910645915652) (lf 6789140490831622602772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 110016824881924623227781164) (lf 1135014318951071772)) (node (node (lf 100065692762246) (lf 9298122895628379537484) (lf 100065692762246) (lf 100065692762246)) (node (lf 1712209) (lf 8560036937906308562980) (lf 1712209) (lf 1712209)) (lf 9298276040562678857908) (lf 918820090991067164)) (node (node (lf 12416589989) (lf 7674584199774221926408) (lf 12416589989) (lf 12416589989)) (lf 123709622509781) (lf 1729448235124916288) (lf 1135001672419213342)) (node (node (lf 1499191) (lf 8781713105571002810380) (lf 1499191) (lf 1499191)) (lf 1990887) (lf 3162439) (lf 9150449846254446313516))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855355984270085161004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855638) (lf 6789068429939049660430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990819) (lf 3490125)) (node (node (lf 5167620109) (lf 9150593965840568942644) (lf 5167620109) (lf 5167620109)) (node (lf 1630279) (lf 8560027921910960783380) (lf 1630279) (lf 1630279)) (lf 132507057823949) (lf 10939383838)) (node (node (lf 1543675913) (lf 1080980466318344270) (lf 1543675913) (lf 1543675913)) (node (lf 6510223437) (lf 6789194542823244169252) (lf 6510223437) (lf 6510223437)) (lf 113038991888536552793096246) (lf 1116978477548159004)) (node (node (lf 15637815433) (lf 7674674271766769500168) (lf 15637815433) (lf 15637815433)) (lf 136904298930389) (lf 3449251) (lf 1080959575597105182))) (node (node (node (lf 1409359877) (lf 9298276000423524368428) (lf 1409359877) (lf 1409359877)) (node (lf 11511308769138242404404) (lf 6493992582353198022670) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 15369543845) (lf 3473755)) (node (node (lf 9597698182) (lf 1080963973643878454) (lf 9597698182) (lf 9597698182)) (node (lf 15638143173) (lf 8707908119275567382548) (lf 15638143173) (lf 15638143173)) (lf 16040911023) (lf 819750800632234030)) (node (node (lf 253979) (lf 9298276022413756923988) (lf 253979) (lf 253979)) (node (lf 64327403610181) (lf 9076626836764408348708) (lf 64327403610181) (lf 64327403610181)) (lf 66528440295481) (lf 8855220867485170778140)) (node (node (lf 11879686285) (lf 6493920523659648335884) (lf 11879686285) (lf 11879686285)) (lf 1728715) (lf 3490077) (lf 105558351282206))) (node (node (node (lf 13221798021) (lf 1080959575597367342) (lf 13221798021) (lf 13221798021)) (node (lf 1482925) (lf 8781442890692871716878) (lf 1482925) (lf 1482925)) (lf 16577781959) (lf 3195245)) (node (node (lf 1225023082331226124) (lf 954868679756595264) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1679437) (lf 7969786155846221561878) (lf 1679437) (lf 1679437)) (lf 132507192107217) (lf 105564055650368)) (node (node (lf 1835164) (lf 6789032397843495747592) (lf 1835164) (lf 1835164)) (node (lf 9003002018649834291348) (lf 8707836070477622345764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1121531563521933496) (lf 9298023790048298139676)) (node (node (lf 1450033) (lf 7674584201973245181964) (lf 1450033) (lf 1450033)) (lf 14832738461) (lf 3506477) (lf 138546787237918))) (node (node (node (lf 13355835527) (lf 7822338320538517733428) (lf 13355835527) (lf 13355835527)) (node (lf 1581233) (lf 8781713106670514438158) (lf 1581233) (lf 1581233)) (lf 109412288176133265261412394) (lf 3383707)) (node (node (lf 954848892909928580) (lf 9298239982621621616704) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8707854109071898132620) (lf 8707836062781040951318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576213) (lf 1135023667417153620)) (node (node (lf 10847144907794593103878) (lf 6051207670890045292552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798002144061571270) (lf 9076770958549554233392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389599329) (lf 9298122869240100470812)) (node (node (lf 3691421747) (lf 8707745985290935238668) (lf 3691421747) (lf 3691421747)) (lf 1013431976714764496) (lf 3350935) (lf 7527082324569524437036)))) (node (node (node (node (lf 1335429) (lf 1080958476085739564) (lf 1335429) (lf 1335429)) (node (lf 101167352037526) (lf 6051207674188580175886) (lf 101167352037526) (lf 101167352037526)) (lf 7852597349) (lf 3490127)) (node (node (lf 774704907278172292) (lf 9298276004821570879540) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1035945575395639430) (lf 7674638249566820237332) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298240007368016167116) (lf 131952334995486)) (node (node (lf 5972877321) (lf 1117010363385823310) (lf 5972877321) (lf 5972877321)) (node (lf 132506252353741) (lf 7969786163542802956324) (lf 132506252353741) (lf 132506252353741)) (lf 16712130743) (lf 6715389547731715719196)) (node (node (lf 1044936279761125512) (lf 9002947931467330224136) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 761939) (lf 3383707) (lf 954862082686615582))) (node (node (node (lf 2483200005) (lf 7896026214343152943150) (lf 2483200005) (lf 2483200005)) (node (lf 12953526453) (lf 7674584203072756809742) (lf 12953526453) (lf 12953526453)) (lf 7986815079) (lf 3375457)) (node (node (lf 95667109314694) (lf 9150539923744552026166) (lf 95667109314694) (lf 95667109314694)) (node (lf 15638077577) (lf 6493992586751244533782) (lf 15638077577) (lf 15638077577)) (lf 7584211049) (lf 1008901984982138926)) (node (node (lf 1279072873654468628) (lf 9150666047623862812768) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 102762089264516544363790356) (lf 8560172045895129923620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8121131065) (lf 8855247889082935050268)) (node (node (lf 1433647) (lf 7969660049559096819724) (lf 1433647) (lf 1433647)) (lf 8389369941) (lf 3440927) (lf 1116998268757737502))) (node (node (node (lf 4764803079) (lf 8855401021365870575662) (lf 4764803079) (lf 4764803079)) (node (lf 2072749) (lf 8560117990604973473806) (lf 2072749) (lf 2072749)) (lf 1621357445551800420) (lf 3252619)) (node (node (lf 10134659219) (lf 1135012667535769664) (lf 10134659219) (lf 10134659219)) (node (lf 44535388872717) (lf 9076590800270807924758) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367650955440) (lf 1116998271643877440)) (node (node (lf 303139) (lf 5460875831733246869512) (lf 303139) (lf 303139)) (node (lf 48934106488855) (lf 7231952430489609371686) (lf 48934106488855) (lf 48934106488855)) (lf 1121530463204868280) (lf 8855355975473992138780)) (node (node (lf 7583703087) (lf 6789194529629104635916) (lf 7583703087) (lf 7583703087)) (lf 6375989279) (lf 3522863) (lf 1117009263874179102))) (node (node (node (lf 1122313) (lf 1080962874132250676) (lf 1122313) (lf 1122313)) (node (lf 1614019) (lf 7674521155976508391444) (lf 1614019) (lf 1614019)) (lf 130857723322570) (lf 107212852936732)) (node (node (lf 954862087519248516) (lf 1117004865827618892) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 44535523106831) (lf 9003056025554968707094) (lf 44535523106831) (lf 44535523106831)) (lf 136905641074869) (lf 1135039058432458864)) (node (node (lf 8486322024707295297670) (lf 7231799291609604079624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1777753) (lf 7969930289725995352120) (lf 1777753) (lf 1777753)) (lf 8389402689) (lf 783720896249823262)) (node (node (lf 11363716797751741530148) (lf 8707800028486463782924) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 106994141370981130044981282) (lf 3473729) (lf 7084369473998944649260)))) (node (node (node (node (lf 1335431) (lf 8855392013067104190508) (lf 1335431) (lf 1335431)) (node (lf 35737953558581) (lf 7231799294908138962958) (lf 35737953558581) (lf 35737953558581)) (lf 6778560549) (lf 3424597)) (node (node (lf 918828892453707908) (lf 9150449851752004452406) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15638077639) (lf 7969822183543728963604) (lf 15638077639) (lf 15638077639)) (lf 9298240007367613317292) (lf 810742501865848876)) (node (node (lf 5973155861) (lf 1135043453861691470) (lf 5973155861) (lf 5973155861)) (node (lf 5839167571) (lf 7231952429390097743908) (lf 5839167571) (lf 5839167571)) (lf 16577781975) (lf 7822194192156302082076)) (node (node (lf 1417261) (lf 6051171644292049518604) (lf 1417261) (lf 1417261)) (lf 1007711) (lf 3375385) (lf 864791188308672542))) (node (node (node (lf 10000343173) (lf 864786791201767470) (lf 10000343173) (lf 10000343173)) (node (lf 1116998273120780468) (lf 9002749776382260445198) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 7449927719) (lf 3309923)) (node (node (lf 3288457225) (lf 9298239977124063477814) (lf 3288457225) (lf 3288457225)) (node (lf 1044949476048404616) (lf 7674584207470803320854) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 62129722695761) (lf 864790095440904244)) (node (node (lf 14832345237) (lf 738668406630473742) (lf 14832345237) (lf 14832345237)) (node (lf 119311307415701) (lf 8707755005684329529380) (lf 119311307415701) (lf 119311307415701)) (lf 8120901689) (lf 7896026204447548293148)) (node (node (lf 61026184060967) (lf 7674521151578461880332) (lf 61026184060967) (lf 61026184060967)) (lf 8389369885) (lf 3195173) (lf 963882476215304222))) (node (node (node (lf 2617434119) (lf 7084369478396991160372) (lf 2617434119) (lf 2617434119)) (node (lf 4362592287) (lf 8707800029585975410702) (lf 4362592287) (lf 4362592287)) (lf 16175145191) (lf 3187075)) (node (node (lf 5704425491) (lf 9298113881832055013440) (lf 5704425491) (lf 5704425491)) (node (lf 100344827939109294114947084) (lf 7969822184643240591382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577896691) (lf 1117004870861127756)) (node (node (lf 1351717) (lf 7969633025762309292040) (lf 1351717) (lf 1351717)) (node (lf 103367511405016791359471638) (lf 7969822198936891752496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8389566557) (lf 1080949679992717340)) (node (node (lf 11216124835161333678124) (lf 8707655913298387664908) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1843297) (lf 3424565) (lf 1135024762163740702))) (node (node (node (lf 1138699) (lf 8265096207105371308084) (lf 1138699) (lf 1138699)) (node (lf 1613893) (lf 9002686729286012026900) (lf 1613893) (lf 1613893)) (lf 62129722466349) (lf 107212853329948)) (node (node (lf 5838725143) (lf 9298113888429124780108) (lf 5838725143) (lf 5838725143)) (node (lf 100948774286038799349235726) (lf 7305658340891777351716) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9298276040563618382004) (lf 783712100156686364)) (node (node (lf 12416508041) (lf 8707538817509052563464) (lf 12416508041) (lf 12416508041)) (lf 8120901719) (lf 7584096321) (lf 963864884028997662)) (node (node (lf 101716973625493) (lf 9002983962463372509196) (lf 101716973625493) (lf 101716973625493)) (lf 1876163) (lf 3195205) (lf 7822284272944942678060)))) (node (node (node (node (lf 1597579) (lf 9298122878036193493036) (lf 1597579) (lf 1597579)) (node (lf 4362543157) (lf 8559964868217642598414) (lf 4362543157) (lf 4362543157)) (lf 15906676933) (lf 3277145)) (node (node (lf 5301854223) (lf 8855355989767643299894) (lf 5301854223) (lf 5301854223)) (node (lf 15637995657) (lf 7969930269934786052116) (lf 15637995657) (lf 15637995657)) (lf 16175194347) (lf 1080958479508570156)) (node (node (lf 1261056277933637652) (lf 9150593983432754987092) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8929188018558074372242) (lf 8560118002699601379364) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2039929) (lf 9150359765465805717532)) (node (node (lf 59926403915789) (lf 7969633027961332547596) (lf 59926403915789) (lf 59926403915789)) (lf 1810643) (lf 3375389) (lf 1080963973643681822))) (node (node (node (lf 11074117765) (lf 9150449847353957941294) (lf 11074117765) (lf 11074117765)) (node (lf 1581237) (lf 6789194530728616263694) (lf 1581237) (lf 1581237)) (lf 16577798375) (lf 3260777)) (node (node (lf 5435924489) (lf 7896125303430559924288) (lf 5435924489) (lf 5435924489)) (node (lf 1663051) (lf 6789194535126662774806) (lf 1663051) (lf 1663051)) (lf 7584161841) (lf 100066497511478)) (node (node (lf 10551960982613777399830) (lf 5239505895649074839560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9003002018649834406084) (lf 8781587017975575740452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905775456441) (lf 7527136358968959959068)) (node (node (lf 131403519221927) (lf 6125057699778824273932) (lf 131403519221927) (lf 131403519221927)) (lf 15101304989) (lf 3211559) (lf 116553870327838))) (node (node (node (lf 10134560903) (lf 7822284277342989189172) (lf 10134560903) (lf 10134560903)) (node (lf 1581121) (lf 9002983963562884136974) (lf 1581121) (lf 1581121)) (lf 16712081641) (lf 3441021)) (node (node (lf 46732801187861) (lf 8855446067257749012544) (lf 46732801187861) (lf 46732801187861)) (node (lf 130306960629957) (lf 7969885235038023893014) (lf 130306960629957) (lf 130306960629957)) (lf 68727597867061) (lf 136350381572174)) (node (node (lf 15369347237) (lf 6789068426640514777096) (lf 15369347237) (lf 15369347237)) (node (lf 135804250415255) (lf 7969885249331675054128) (lf 135804250415255) (lf 135804250415255)) (lf 2015470) (lf 9150539909450900865052)) (node (node (lf 16174686381) (lf 7969822179145682452492) (lf 16174686381) (lf 16174686381)) (lf 15101321425) (lf 3506487) (lf 7084333445201925619756))) (node (node (node (lf 13624254603) (lf 8855401024664405458996) (lf 13624254603) (lf 13624254603)) (node (lf 14295867589) (lf 7231862348601457147924) (lf 14295867589) (lf 14295867589)) (lf 139104396091627) (lf 95668450738206)) (node (node (lf 117657878806662) (lf 8855446073854818779212) (lf 117657878806662) (lf 117657878806662)) (node (lf 62127843434573) (lf 8707610890496253411364) (lf 62127843434573) (lf 62127843434573)) (lf 2023543) (lf 85767141703708)) (node (node (lf 11879620745) (lf 6789194527430081380360) (lf 11879620745) (lf 11879620745)) (lf 14564384981) (lf 3162371) (lf 819750793317302302)) (node (node (lf 31339772698647) (lf 9003074034455920082956) (lf 31339772698647) (lf 31339772698647)) (lf 1892515) (lf 3211591) (lf 918828887218683948))))) (node (node (node (node (node (lf 1106053) (lf 9150503889449974857772) (lf 1106053) (lf 1106053)) (node (lf 101717107859607) (lf 7674512145478718750734) (lf 101717107859607) (lf 101717107859607)) (lf 8929278100447367282850) (lf 3539277)) (node (node (lf 5167751181) (lf 9298167918430513791028) (lf 5167751181) (lf 5167751181)) (node (lf 12027736550504854511682) (lf 9076536755975767752724) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 132507057823917) (lf 116559171977246)) (node (node (lf 3825393685) (lf 1117009263874179150) (lf 3825393685) (lf 3825393685)) (node (lf 7583965261) (lf 7231916400593078714404) (lf 7583965261) (lf 7583965261)) (lf 16712130803) (lf 1134992876326076444)) (node (node (lf 15637880969) (lf 7969822176946659196936) (lf 15637880969) (lf 15637880969)) (lf 16711885013) (lf 3482023) (lf 1116988373152940062))) (node (node (node (lf 4630585349) (lf 9150395804158429397038) (lf 4630585349) (lf 4630585349)) (node (lf 12416639157) (lf 6789140487533087719438) (lf 12416639157) (lf 12416639157)) (lf 9003074085041038983332) (lf 3490139)) (node (node (lf 95667109314694) (lf 1116992771199713334) (lf 95667109314694) (lf 95667109314694)) (node (lf 14564237449) (lf 9003074038853966594068) (lf 14564237449) (lf 14564237449)) (lf 1080995317913796782) (lf 864786796906020910)) (node (node (lf 1286173) (lf 9150666042126304673878) (lf 1286173) (lf 1286173)) (node (lf 48933972254741) (lf 7305793448880598712356) (lf 48933972254741) (lf 48933972254741)) (lf 66528440164409) (lf 9150368772665060474908)) (node (node (lf 15906250925) (lf 6789068428839538032652) (lf 15906250925) (lf 15906250925)) (lf 122060556353738) (lf 3522845) (lf 954868679756480542))) (node (node (node (lf 1105927) (lf 1116988373153202222) (lf 1105927) (lf 1105927)) (node (lf 1482909) (lf 9002803819577788989454) (lf 1482909) (lf 1482909)) (lf 16577781927) (lf 3285391)) (node (node (lf 1225023082331226120) (lf 963875879145553984) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 44535388921925) (lf 8560081966206000955414) (lf 44535388921925) (lf 44535388921925)) (lf 132507192107185) (lf 963875884313002048)) (node (node (lf 15033958556) (lf 7674476113383164837896) (lf 15033958556) (lf 15033958556)) (node (lf 1761367) (lf 9076843009546522525732) (lf 1761367) (lf 1761367)) (lf 1121531563521802424) (lf 918820091125661724)) (node (node (lf 35737416622125) (lf 7969732107153134878732) (lf 35737416622125) (lf 35737416622125)) (lf 6510338079) (lf 3359023) (lf 963886874261880862))) (node (node (node (lf 11208417415) (lf 7896125296833490157620) (lf 11208417415) (lf 11208417415)) (node (lf 12953526449) (lf 6493929535256949604372) (lf 12953526449) (lf 12953526449)) (lf 16040960235) (lf 3211649)) (node (node (lf 954862087519248530) (lf 9298276011418640646208) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8707854109071898083468) (lf 9002983967960930648086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104933028069) (lf 1080981569252753494)) (node (node (lf 10847144912192639614982) (lf 6124994647185017716744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8191327264458147414166) (lf 9003074054247129382960) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8389599297) (lf 9150666010240467468316)) (node (node (lf 7717969971) (lf 7674737324360576057356) (lf 7717969971) (lf 7717969971)) (lf 843877) (lf 3375425) (lf 7822230229749414133804)))) (node (node (node (node (lf 1597573) (lf 1116987273641574444) (lf 1597573) (lf 1597573)) (node (lf 135252279746726) (lf 6124994650483552600078) (lf 135252279746726) (lf 135252279746726)) (lf 7047258181) (lf 3539279)) (node (node (lf 918820095354028164) (lf 864791189248278582) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 14027382981) (lf 7969786154746709934100) (lf 14027382981) (lf 14027382981)) (lf 9298240007368016167084) (lf 136350381572126)) (node (node (lf 5973155863) (lf 1135024762163740750) (lf 5973155863) (lf 5973155863)) (node (lf 16175079633) (lf 8560081973902582349860) (lf 16175079633) (lf 16175079633)) (lf 136905775308983) (lf 7084324429206577840156)) (node (node (lf 1044936280432230536) (lf 8707908112678497615880) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 761931) (lf 3457291) (lf 1080962874132037662))) (node (node (node (lf 4630683653) (lf 8855256906177794457646) (lf 4630683653) (lf 4630683653)) (node (lf 136902151184565) (lf 7969732108252646506510) (lf 136902151184565) (lf 136902151184565)) (lf 7047274567) (lf 3408225)) (node (node (lf 1006739465) (lf 8855401025763917086774) (lf 1006739465) (lf 1006739465)) (node (lf 15638143113) (lf 6789140491931134230550) (lf 15638143113) (lf 15638143113)) (lf 62129856913457) (lf 1116988376039227438)) (node (node (lf 1279072873654468620) (lf 9298240000213807661152) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 102762974726248130400632852) (lf 7674737337554715590692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528306077785) (lf 9150395794262824747036)) (node (node (lf 26941189349415) (lf 8707529812508821061644) (lf 26941189349415) (lf 26941189349415)) (lf 6241820701) (lf 3473695) (lf 1135012667535654942))) (node (node (node (lf 1543626759) (lf 9150548926545760272430) (lf 1543626759) (lf 1543626759)) (node (lf 2072733) (lf 9002839848374808018958) (lf 2072733) (lf 2072733)) (lf 1621361843598311524) (lf 3309943)) (node (node (lf 14161191059) (lf 7896161332227578953792) (lf 14161191059) (lf 14161191059)) (node (lf 59928820162573) (lf 7231952421693516349462) (lf 59928820162573) (lf 59928820162573)) (lf 1085497268139327664) (lf 1135012670153392192)) (node (node (lf 319523) (lf 6493893499862860808200) (lf 319523) (lf 319523)) (node (lf 65426915254295) (lf 7231952435987167510576) (lf 65426915254295) (lf 65426915254295)) (lf 1024123) (lf 9150503880653881835548)) (node (node (lf 4362477613) (lf 7674638245168773726220) (lf 4362477613) (lf 4362477613)) (lf 15101321431) (lf 3178801) (lf 1135023662652096542))) (node (node (node (lf 73733) (lf 1116991671688085556) (lf 73733) (lf 73733)) (node (lf 1630403) (lf 7969669061156398088212) (lf 1630403) (lf 1630403)) (lf 1941613) (lf 774708756574732316)) (node (node (lf 1237015) (lf 1135019264605536332) (lf 1237015) (lf 1237015)) (node (lf 61028331806735) (lf 6494001601647080685604) (lf 61028331806735) (lf 61028331806735)) (lf 139104664461525) (lf 1135039060579942512)) (node (node (lf 12416589991) (lf 7674521149379438624776) (lf 12416589991) (lf 12416589991)) (node (lf 66526426882133) (lf 8707800052675719594040) (lf 66526426882133) (lf 66526426882133)) (lf 8121098337) (lf 864785690750451742)) (node (node (lf 11363716797751741530132) (lf 9002947933666353479692) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1892581) (lf 3506497) (lf 8855256905078282829868)))) (node (node (node (node (lf 1597575) (lf 9298113870836938735660) (lf 1597575) (lf 1597575)) (node (lf 3825655861) (lf 7305586271203111387150) (lf 3825655861) (lf 3825655861)) (lf 16443580645) (lf 3539285)) (node (node (lf 1171471) (lf 9298023804341949300790) (lf 1171471) (lf 1171471)) (node (lf 14027382921) (lf 8707691946493453205524) (lf 14027382921) (lf 14027382921)) (lf 1957999) (lf 864785697394393132)) (node (node (lf 5973155849) (lf 8855401042256591503444) (lf 5973155849) (lf 5973155849)) (node (lf 14430150867) (lf 7305739405685070168100) (lf 14430150867) (lf 14430150867)) (lf 16577781943) (lf 7895981168451274506268)) (node (node (lf 26941055082509) (lf 6493893502061884063756) (lf 26941055082509) (lf 26941055082509)) (lf 680011) (lf 3408153) (lf 918834384642424862))) (node (node (node (lf 11074084997) (lf 7822284274044454305838) (lf 11074084997) (lf 11074084997)) (node (lf 516147) (lf 9076536752677232869390) (lf 516147) (lf 516147)) (lf 7986798663) (lf 3178857)) (node (node (lf 5435940873) (lf 9298276005921082507318) (lf 5435940873) (lf 5435940873)) (node (lf 1044953874094915720) (lf 7969732112650693017622) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 7584194641) (lf 1080962877555081268)) (node (node (lf 1286285) (lf 738668412469018638) (lf 1286285) (lf 1286285)) (node (lf 134704738771093) (lf 7969930278730879074340) (lf 134704738771093) (lf 134704738771093)) (lf 66527500640313) (lf 8855256896282189807644)) (node (node (lf 25841409253391) (lf 7969669056758351577100) (lf 25841409253391) (lf 25841409253391)) (lf 15101305045) (lf 3309861) (lf 1080976068271767582))) (node (node (node (lf 4764917767) (lf 8855256909476329340980) (lf 4764917767) (lf 4764917767)) (node (lf 4228309039) (lf 9002947934765865107470) (lf 4228309039) (lf 4228309039)) (lf 16175145189) (lf 3219847)) (node (node (lf 3557007381) (lf 8855401031261475225664) (lf 3557007381) (lf 3557007381)) (node (lf 114912724082829) (lf 8707691947592964833302) (lf 114912724082829) (lf 114912724082829)) (lf 16577880275) (lf 1135019269370642508)) (node (node (lf 10773348923200854310916) (lf 9002650693891923230728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 103367511432038939215052822) (lf 8707691961886615994416) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 14020088513050675347548) (lf 1116978477548552220)) (node (node (lf 12953460911) (lf 9002803818478277361676) (lf 12953460911) (lf 12953460911)) (lf 6510288977) (lf 3506485) (lf 1117024657037197342))) (node (node (node (lf 1006739467) (lf 8855392017465150701620) (lf 1006739467) (lf 1006739467)) (node (lf 11953940565911115702338) (lf 6125057704176870785044) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 68726792233005) (lf 1080971123422527516)) (node (node (lf 5838921751) (lf 8855401037858544992332) (lf 5838921751) (lf 5838921751)) (node (lf 100949364581849158054887438) (lf 7674593222366639472676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 9150688575524852891828) (lf 810733698323562524)) (node (node (lf 15637880999) (lf 8781325793804024987656) (lf 15637880999) (lf 15637880999)) (lf 8120901717) (lf 1729450434685173856) (lf 1080958476085461022)) (node (node (lf 134702591025301) (lf 8707908114877520871436) (lf 134702591025301) (lf 134702591025301)) (lf 1876131) (lf 3293509) (lf 7896071249239915102252)))) (node (node (node (node (lf 1335443) (lf 8855446056262632734764) (lf 1335443) (lf 1335443)) (node (lf 66524816023605) (lf 8707538820807587446798) (lf 66524816023605) (lf 66524816023605)) (lf 15906676901) (lf 3359067)) (node (node (lf 5301985295) (lf 9298077847537477845046) (lf 5301985295) (lf 5301985295)) (node (lf 14564335813) (lf 9002947938064399990804) (lf 14564335813) (lf 14564335813)) (lf 16175194343) (lf 1116987276527599660)) (node (node (lf 1261056277933637640) (lf 9298167936022699835476) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1744981) (lf 8707691955289546227748) (lf 1744981) (lf 1744981)) (lf 66528440393785) (lf 9297933718055750565916)) (node (node (lf 11068532859376786292748) (lf 9002650696090946486284) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1810635) (lf 3391773) (lf 1116992771199516702))) (node (node (node (lf 13221601413) (lf 7896125293534955274286) (lf 13221601413) (lf 13221601413)) (node (lf 1581229) (lf 7674638246268285353998) (lf 1581229) (lf 1581229)) (lf 16577847527) (lf 3309929)) (node (node (lf 5436219405) (lf 8855355995265201438784) (lf 5436219405) (lf 5436219405)) (node (lf 5302231115) (lf 7231916392896497319958) (lf 5302231115) (lf 5302231115)) (lf 62129454063665) (lf 963870386754863158)) (node (node (lf 10551960982613777399822) (lf 5460866824533992112136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8117540287063797563540) (lf 9002947946860493013028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905775325369) (lf 864776895597117468)) (node (node (lf 131403519221903) (lf 6789140486433576091660) (lf 131403519221903) (lf 131403519221903)) (lf 14832804045) (lf 3309863) (lf 117653516173342))) (node (node (node (lf 11208302727) (lf 8855301945472603127860) (lf 11208302727) (lf 11208302727)) (node (lf 4362543153) (lf 8707908115977032499214) (lf 4362543153) (lf 4362543153)) (lf 16712081641) (lf 3473789)) (node (node (lf 117108525670547) (lf 9150593972437638709312) (lf 117108525670547) (lf 117108525670547)) (node (lf 130305886822541) (lf 7969930271034297679894) (lf 130305886822541) (lf 130305886822541)) (lf 66528305913909) (lf 138549404860494)) (node (node (lf 8412526040113556504708) (lf 7674512142180183867400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211661586583) (lf 9076689893756261417008) (lf 118211661586583) (lf 118211661586583)) (lf 2015454) (lf 9298113862040845713436)) (node (node (lf 132504104607917) (lf 8560117989505461846028) (lf 132504104607917) (lf 132504104607917)) (lf 15101305049) (lf 3277113) (lf 7527055302971760164908))) (node (node (node (lf 111060205011083) (lf 9150548929844295155764) (lf 111060205011083) (lf 111060205011083)) (node (lf 15369609413) (lf 7305649324896429572116) (lf 15369609413) (lf 15369609413)) (lf 132507057873101) (lf 98966985670686)) (node (node (lf 117659959222418) (lf 9150666036628746534988) (lf 117659959222418) (lf 117659959222418)) (node (lf 5436465229) (lf 8781397866791225835556) (lf 5436465229) (lf 5436465229)) (lf 66528440148023) (lf 954848888546902044)) (node (node (lf 12416491657) (lf 7674638242969750470664) (lf 12416491657) (lf 12416491657)) (lf 15101272279) (lf 3195139) (lf 864786790262095902)) (node (node (lf 65424767508519) (lf 5534689832924518449166) (lf 65424767508519) (lf 65424767508519)) (lf 1990891) (lf 3293511) (lf 7822338316140471222316))))))
set_option maxRecDepth 524288 in
private def p17490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143c108434386860e741a24c05821e2cda2e7c0e1180a17fa21bcc5117ae07ec6118b4087e30fc425341738b9e16ea056cb39015a31540b942df83fa059a0bbc2df050502b659780ad166e045c0b940ad815a05ce58c8177188502b6056810b02222ad454080cd082630e44e280af02e628b457b843701fa0d745a04413866a0cdc2098b2897af053c5eb45b9815e271221bc04b03fe31746288ab50b82307c21b429984f20b4459d40ad815a2cbc60389c501760a6221cc439029e05942dc8166980f02b45978bd9145a02d414ccb0b053230ba5f1c131028505ce05d8173161510de21b804d18c902b603780ad168201346038af718ba2ad40a7843717c627140578a2d18ca17fc31585bf18a205942dcc1fb035a16e2632c26b05160d1c1e24c5d84d608045fd8c51183330642ff4be3815a2d040bb8b0b086e01345ec8a2d17da19542f98be3185f2cdc08b8c6497c709ac5f18c64980f05cc5858177816a02ec5168bd9138902b605681831632045c0858111180e2cda056cb0b18ba02b40bb8c5302162ad41058c2e98bb2cbc14c8b371876043455a83631889308e1ae8100980f2ad4540835d17c9301631581fb18b92f8e0858111156a2a04066803b0262313407240ad95ee012c03681c5016a02ec0c48a2d138a02b459b8c05087609ac025814f17c606b40b285c10bca1804145834d173a2ad2602c43b04d607ec1048c51156a17041a685e50c020a2a056c0bb138a02d4516807b0876012c0a7843d188e0a945948c07180a02b40b24c058176271413585bd0b82195c2f285f50c0209e413d828b058a0d1c60284fb1845301e135804b03f608246288ab50b7a195c2fa8c07020a00ec5404c2198422c62602c03b016a3014516441388262cfa633c507080d31960c18b188c67195c31983ec98c70cec0fb84f697af10e45eb449188ce1242630c269004e09ea62fc467094d31762df8c5098b70d1c62cc1fb0201312e26a8c4a82ef05dc58c4c578b3e16aa62ac29918a7045c59b4c4b89ee0c7c1998c4a98a3053c21d8166989f04445f28a80989b0c7c19a8c4b84f62ca2317c65b0c5e0f62623c027188d31261a380fe988f0a945944c45841203fa621c183161531060d98164987f09ac0a7843b02ce0a2c0fd83470a3502b60d680ac987b17fc60c81649877045c58c4c39826200ec5e04c3784d610dc1a5828a97db053c5f64c3582262a02619c529167d30c61048c2f86ba03fa616c43f0a5230ae27d8b3e985303dc1454c2781320012612c6190bf9308e59f832b150130860858ab4983f17943004c1d83ee03a260dc51b087e2eea60cc62b0b7d305e2908b40982b06a416f80909827102c2274c11889e2f44607cbc70c6d30360da816486d709a4209832504f50da61b483a106d5302e26a8421080d3026193827a980f009c13c82c5020a02d405d8a81145a2714602c13117b5300e1008bf498030a445ffc44f081e2ca25fec5370a5e2c640fb8b3e97f710dc1a8828a97eb053c5fa4bf98016001c07d4bf7800e03f25fac43100aa059a27dc4d50a76146a081c50b0a1a03fe081801301fd13d606680e2892b138426e875c87e713ec1f984f4892712541f8849297e70c2c1dc82e68cbf197c2e1c6490b852fc626e84df11a92fbe217844e97db16ec2fd8165013e2f4a5f5c19303752fa626a84f297cf135421084f297cb033407e4be380f6028a5f0c15317bf111c0b64bdd84da0edc1dc82828bb7194c2ed4bdb80f6023a5ecc07b01492f5e0ff816697ab00542034bd388762f461358288979f09ac02c828a979b11345e5c165179302ac31b45cf8caa173a30ac6530c2926a61348278805300a401889a8850f09ac1434bc78caa17ea5e2c269081e09e25e1c40f089d2f0606680e48127024c0048094977f0f4c28c855e977b049412c80f3027913be092825b014204fa272c4ef09ca101a5ddc3d10ac12ee61e5812501ea04ec076c3530b0a16b2073c0e7001603b25dbc019002602922c0c0050b0215fa5dac46b05852ece0348bb28b33194c2cc4bb384de0d8c222828c885712bc215845082af10440ab4bb1848205125d2c50507d6113a1e2c0fd00320292188c149077a050a001c00300022e920a3c3e106220f140a34baf80860cec0744bad8caa18da5bacb750e9e021c38e4bab819a040216ec41d05ba0a0a5d4c44f0b6b16d431c4ba78c5617da2dcc0fb0032028a2dac6570b69160e2c185b8974b103c2278b8d04f52e8e16183a68c3b191c30e4ba1972e0ada5cfc5870b5d2e76052801901f52e6e0a9816c81c3033407d40df81c2037c01143bf877e0cfa5ccc445172f09bc1464b9584de11241464b9382a611240b642e187720c2c17046098cca1822278c4d509e12e4632686688c33195c2fa460b8cca18622c3c5870c1516162c2861a8bab175432985a0971f113c5c6c5f50cae18e232ec5d50ca619725c5c5890cc1173612885cc9713161c2c980c4970f17a42cfc65b0b3d174e2f4865b0ba52e161388273074d2e0e1da8b7a97030c541a94b7f82460ed4096458d8b1a18641a945cd83ca0812055c6550b7502a605480110155162e2c585cc8b9319242e445c78cca171a5bec3170681196632d86588b63179c2d4c6650b51169631885b08b1316242d24b7b8246020c0978b79818a2dde2cf865b0b212dd60418085100d) (ReplayFast.packedGroup 6 0x18f432385df004a00d402f844b16822fec55a80cd020207ec2a2825f066e08940f480e884f3009457b8175004a0ffc58c8115166e011c597842f04d6009449d893904be12f41538451165218e431b863b081e00bc32b86550c9a17d42fd866904f609e4145828906520c8c15f83c907321884317857a895f14c459b44998bca170221cc14f04d616ec2fd816718b60a2a21bc42f188510ae012805f008e10bc135828b186e0d1c5a0820b84160402209c3ed004a011c217844f0c6e19542dd80ad156a01740668436870f075415383871652039c209802b010e09e21ffc17116150fb60128047081e30121f5c14f085606d45e543db83022c2a025c047085e190402543c5829e06d42578bcc86b70a2c2ff862b0c7e12f422643598b7617ec0b3828b03f631221a9c43f08ce101a179c02f17862e3407842df805e09ac31c86370cae19542fa85fb04f209ec145828906520c8c1e482bf0732186c1a942918a4a2f5c103cbc9089d060e02e83c480eb14cc5f7404b985e1132024cc131679009e32d8612804b25ec0138af70096011c0138af7052201241a38025166e318c0c18a8100ea2ad41b180691682308c5d241f78a763102013cc65004d03c6134840f181101266108b0b12f6011c013804901e207dc5a0842d040e0334148806902de2eac57b81fb029e012c0b385c10bca19045d74291808e009422582b8840f25ec0128c35166d07de0788c45004d060e0128b37022625ea078c075156903565c3826080eb009459b810d12f501260128c63166d00fe1358c0c804f009461d8b36804b3084585897b008e00fc012834706b20d6c5a08ab50092042c58c802700ea2e946164075840230b2013c047004a00fc1ac8c16804b3084585897b030600940258c2c804b060c01f8c21161625ec0238027156a03c403a8b41085a07dc540802500d20f145168047168210b40fb8a8102de2bdc0a780470522300459486390c6e09a420786570caa17d42bf85bb04f6059406a8c2683ef01a40238bab03f6081c57b814f02ce17042f28641180103c60238c1700eb009c55a8c3103050136134827a804f00fc02382df15ee10c40138b41180617042f2864118021484013c2df15ee25ec0c1803f0a7e0414540804d004e0a445944027820a2a0422280470862053c1378269081e009c22786390c6e195c32a85f50afe16ec13c8c4d17ea0b141c581fb01e20f7c1ed851b000a0ffc26b807517450136222804708620a445948269081e009c026844d0c6e19542dd8bf50a5207ec615404d8a7e011c218814f009a17dc31586350b7e05945fa81fb0a36304c2688b3d09320fb2026c53f008e14a459f81f700990b7e63281839632060c01f8069189e25ea0bbc14f02cd02b60a7843105bd01360238c4b083612cc59d403f98422c2c4bd8047165e09ac217804d015a05dc1a3828b0bfe18ac2df863f0c9e30f45f783eb081a103c59f8b290a820ccc01f85b9145a099c1798a81020a2ad41ae806302de2d0421c8af685e707dc6208235168207ec2824177965e25ec02682f3168230cc55a8c3d18d22bdc28180fe807f00fc0bb4503808e10bc0fd8c510b821794320865117de0fac2814c69965e02b4632cc2102de2c2a61ec2f30a4314845a04c3385e62d0459780ad12f601346108b0b18ba30b60b78af685e72cbc6168c31015906e60a782f3037230f2616cb2f015a14fc4bd804d008e10bc1358c211616112c55a816f15ee30b40828a81056a310459f840d17de18dc32a85bb0bf630a45fa4c2d965e02b455a853f12f6011c2258105150230cc15a4c13985a011a056cb1912f60134023842f04d6112c0c68c13068e0a2c2ff862b0c7e193c0568ab506ba019c5a0852502222fbc54083eb18461412609c0470896063458c897b0306019c6274bdf80ce054c1058bde82ef09b4023842f17de304c204817716752e96218814f02ce17042f286410ca22e92631c531008d3156206852f17dd2ebe5e1844f1652103459f81f7175d30ee61d897a981b0d341454653829e303230dc61b0ca6188a290c521008d2fb62188bec98a714cc0234c4780ca2e5a621c4bd08a130ce6198c4189aa10846314c2f897a011a610c1c5008e112c0c8897b0176271409b82630285307e0358b94967309740a146458cae191221bc059086d178633285e10475060e55a8b19015b042c4bd4047967202b4023818300ca28b4030897b016a310a0c1c06112f601a46104047815a2ce40238187030530161538b2883072ce4056897b008e060c6218063016a28b25f6c14f1881060e4bd8ab5021a2cdc0828a81008e001c0098183161602ec4e2813101c6039411683830295104e09889c4808f2cbc60f8b1900ba2ad4602805f15ee10ec02d8a2d00ba2ad458c826b008e001c0098011020e2a040c28bed1616195405885f3138a0a940988b2901ca023c18f8413058a09da60fcb19165e25ec6298b19008e3084033806315ee28b421d8c4704d6044454080af17da271432a8c390be6173a603c1fb01fd173e2098c4c85e710cc1798bd0868b0ffc25340ad967202b44bd829d015a25ec59c8187165e2c641a28ab504d605e457b805908760abc6038c1f0b9e0a2a611c1fb01c1307e1a38be4980f2c6459b811515010d1602b826b02f22bdc21d81fd18a217042f2860105160d341578b368423)) (q (ReplayFast.packedGroup 6 0x2a142188433081e14dc5c74557962a2cac08a8be514f91516207853702cd15065788b1d08622ecc2774005886617cc055800502ee032c62c453f87ce111c29b8a29054e28ba219c02b0865149e05c8aee8a4b02e458443eb95660bb41f5452189760f9a282c43108762cca281cbd1181e0f9a1f5caab00a22acc1f58aac8a0307f421c44ef962a29ec58e8b1b08260bca1d0c3a107c9134e612828a83ef10bc1768053005607dc219445395722abc5588abb1556103c028829088a318dc1f3c45307ce1142209c413164a148c58e44d187a20f92257cbc9088d1196223840f005e18e430c804c889701445f64449980e10e2223c40f089910e601684379832058a219c2cd178910b62a684d50a9510ae598811514fd0fae21d81b307d600b2209c5270a6e2d1a143c42f097e114431b8bc717a20a1c0298a2f069628da1ffc02314f2280453b83ed840e10ec0d983eb8c0212640b243db961212fc59943c580b230fa1ccc43107890e2e21883ea852310c414841b9886606e2105c0631739019e033820a870f09b4605415780b231720a6c14d02ad04b6091812c8273049409c413f824a04fa1b1c54f0aad05660a68158825f048c0974129824604a2095c123025509de134827686c308542e6413d824a04f209dc12502750a2e135828a82cb053c0b2435f8be2169a141c63105050d76318860c86b718c430243598c62166a19cc62b0bfd01e63248078866f192430143358c92164a13dc65b04f50a263328288864719942ec431d8c8e19aa16ec64d0c21001632a80048587190c23242c18c520e6214cc62307310a3631283988513187c1cc42838c4e0e6213dc621073108ee2f1823a80f3163c03c40058afa0012103c43b00b207fe1768bd082c70164628402d80b22f4a014c02d0051057e1388bb4826b0f34277409584da0b7203dc271058501ae0a8815e809309b4141404784e60c72012c06b1725008e0298059144500060008b2f0092016457b8053145a009404a805d173a05a40544001804a09ec012809500ba00040238bb3168210b4224826f051a0d1c1498b29081e113c31c86370cae19542fa864b0a020254000844904de009402e828d06c20d7c5d98b4102ea2c6414d8b37022a2a040668153006a008c02382931652103c13484d109a62cfc03d83a7058201f420389c5083600ac14c407b826a0ce45e04001808e00941498b2905362cdc57b8431029e025402e82f317862a0431c86370cae19542fa85bb02c62c64103800102ca06b40c08b0b036601ec5164163808e00941498b29081e10c40a7809517662d040ff829102c601440d680a9145909ee13d829b166d09ee04a80470a6e148c2978b1916822cfc1b1825f888a082427d4207812a03340128035008e103c134827a82cf10c40a7820702cd025612f8b19156a043c59b80250536025402b8b2e84bf00940ba8ab515ee097c1448b3702122a04023802500aa01240c08b0b05122cdc218814f064628b40d981650b8217943208025008e0a4c6318bfe864701240128061008e10c40a7818116160a4c594840f185e113431c86370cae19542fa85bb02ca06b403dc0a7004a00d4023840f04d2006403d89c5005609ee13d836b063e307459f428980aa025212fcab515ee015404a8b37156a043c58c40f1805e03c20c1c019011905b6216820718050256012829b0093025402384af03062c6412f8095008e012460b404b88ce1232024c3ed03062c640258095008e2cbc217802502ea0d741048af7078a0122025cab502da2a040838b190096097e5858181004907de6128bd080972ad40b68a8102122cdc1f6810716320094025817515ed05b60b6809518a62c2c0fb802482db2ad404a851d165e011c0b68af718ba2d040258409081a103c1f68b3f16522cdc19d84d517fa13da025cb2f008e10bc135804b0bca170462880f706b505b60c1816d1631060e6298095804a060c59b825f012a2a0408a81f783022c6204ac02503ee2ad40238035019a0254206840f167e2ca419d81f901d102560fb8ab5019a009402e8047165e02542178439175a2fba12fc047165e10bc585825f012a011c0fb8ab5165e053c217826b06b1097e32a8637188507de0238b2f03062cdc04a8109021e09e462e8a81163210342078b41167e07dc5944183804a097c1ed802505122ad41f68095029e011c597842f04d62fbc31b86550b7617ec0b2828b03660d1c0c18a2c85130fb404a8047165e09e60a7842f04d62fbc31b86550b7617ec614816684bf011c04a8b1907da0db4597842f004a24ec49c841305222fbc540810705be301204acaf704f202540b6c175004902560128a81165e2c6404a8b37021e2ad4066842b0bfe18ac31f83ff086e011a04acb19004a05b41ff8a8107da011c597842f04d62fbc31c86370c76195c32a864d0bea17ec2e8866905160a241a38c2f012a0f54112c25f0af502561f68025006a0e2c18f83350b9e2ca40158277138a0b14098809502962f6c0ca825d145a027c0ea416d804a0ffc54083ed1632009402f8153008e2cbc217826b17de18e431b863b0c7a195c32a864d0c8e17d42fd85d10bbe0a2c1a38323088e30bc12f820b156a03dc11281e9066e06b4286816c866f0fb41c38024841703341054323808e2cbc217826b15020fb458c8bef0c6e19542fd828b068e) (ReplayFast.packedGroup 6 0x140118b17166210ac0878be5156500165848b0d160a0bb40568439155a07ec08080cd022a0ffa001c001000a000c0284055876e0cfa028ca31009f02e4587402380a20fb2001c0050316000400180230a3a013c5118a2500aa10c425f80751456055c51b8531145e0a9c514840f088e0e6431b8a3301562f1c21f83c509aa14a451a4075853614c4517404f800200140c580030046013c2938001086214c403a844b097e16fc05583390c6e081c2238b31054e2c9a03ac43102c9013e14d829300f214c457c40238046013c5118a251456015421884bf07ce18dc5e3807704f1013e027807515de2bd425f82ed01e1008e14d82930132288c5128a2f14520154218838b081e2f0c519816d02ce18f42208a3703f6187427d802314690266293804f086202645868b07081e2f0c0b681670c7a2c4c0fd861d088a13ec5888023864a0f5c07b8378800700140c580710002000c065814f126e24d45068a23144a28ac21884bf004614c451782a71452103c223863701562f1c0b1828b03f613fc5d582df1401053e00080050316000c06583eb0a4e00042188531029e0bb41ed8b091662112c15380ab164e18dc223414f800214c40288c07029d05965848b0d040e0a9c5e38449160d053e2188177087202ac1ed8b310c6e0a9c2238b2681970a6c14980cb00f2283451785230a5e28dc12f8a3481972aac57c85230a5e2c0c12f8b0080f310c42988b0d1656112c25f84ae8007062c0388003037224dc49a8a0d14462894515814f086212fc135802307ce0e2c31c86370c7618640558bc71722058c0b2802d051607ec0d781b105d20bac5d581011402032c0f38a2f054e28a4219802f08ca1604194831500f20a320f3c1fb051628cc1358935126e30dc1a48a37087e13ec51a840d07ae15dc2a98555050608ec16181e70c6506e603a8aef15ea12fc176805301e310bc2814075813207dc584400380e201cc14d829300ea28345118a2f145210c420782f3140203345d581fb044e059c074831f000501d62938099161a01d45834099889612fc055845080eb10c4028840f17860bcc0b3863703f602ac2258aad175629e2002c0010302001403a8a3115f62c740568099166502b617685008133060414d8b43021e2c7203ac005030201d45118a2700aa10c405681fd0b7e0ce41348077881e28a41538293145e00fc5154075800a01c4000807500ee10a42178b9715e901de0c08af10a660604578807715e6103c027844f0c6e2f1c04c81ff15e902660c08af100ee2bcc207844f0c72186421989bd0c760b74038829b05de2be41798a7709760f5c18482c505962bf409881a9012501de153810f15f101d60c0843100ea01dc58a809901e22c5c226820681e301c414d8b1b1732104a04cc181162a103c2188071089e05b431b8b25178e081c5cc8b1680ef10c402780ad03fa16fc05583390c6e081c04c8077053603c203bc291165501d6027818105260a9c03a8b1716360bb40ab8207037210e45928bc7164207ec21f863718aa2c8c26a851b0a3a148203ac04f015a16fc05583390c6e081c04c8b30800b06040008005141a288c5188a2700ea28ac01180771452103c603826880ef06045138075145601c41538a2f00ee0404066840b822a280203bc43103f605dc21c80ab0c6e0c0c29f4075886201c414d8293145e28a429b82f31786280431c80cd0c32040421981fb132a1514001831f187100160c08001000a2ae45558aaf086201dc5598207178e18dc20580751561102e1538ab7013314dc2904077830201c41498b9908a50016038800100ee00142058b3315f62cb413582ed00a6081c0a78505087217f430081fb093204040b280cb019a2a1401780990b01102e000840b15ea2bcc1768053085e2f44226cbc7089318dc03a440b8a0a0144000840b180e05da205c5bf01560ce431b820701e32c9c03ac4bb088d001603b80050002155c0c0807100e6000403a8b1715e20bb4217820708722f1c0fd86370202006460a80f1163d01d6153800100ea2bd457c82ed00a610bc5e88537005501d6153807100e60004282807516620bb41038439178e07ec31b8101003230545a280f1881612d4226407580e2000429b807503f603c4080407580a201d2078c53700e6000400c8c15180e03c20fbc20700572f1c01540f180a2059c0bb840b0b7e2cd419c820680ef00140c0807100e60a6c149807715e201445f28b1d08622c6c58a8a7b09de03c417984450be6147429780ab164605dc26a81fb0a3501de0008077168604545f28a8480ef01dc57c81150b2501de028843100ee2cac207829103f6086c080844f0032033431c8449150618640178bc480ef014429b811500ee103c0fb854480ef01dc53e81fb17550bbe1778b9708822bfa224c2c5059602440d48b448523103c134c53302cd07de14881fb020203345d98a8680ef10c403ac177015600ae31b8520800b060403880010a82155c2bf857d0056001457a81f715e500160a78449000a09a4593402b938626f44e08207081e2f1c31b8074800b01dc028850508922c9c01580048afb01c4153857d022a163c2c9cbe514ed163e2248be5085515fe58b844915e115f6598844915f1155e5998afb08930bb42244541830201c4000829b0526155c5f2857f0afa15022bfc0b3138d15f608a8a771346))) (q (q (ReplayFast.packedGroup 6 0x2400380a486530ca400e80a28b8307940d8c2590361025e07980968b7f2e7c2c745bb89b621d20b6c16d06c516e62d685db08f3079410b84788b6b08ac1eb436186c207ba161c01b002a0b0a16ec21505b9155e2ab812c8b63006c00a80a2840b085c10245a789be247a2d2c03b01c5166e00c800b011d165e00c808e83db079410a81ec8b2705440a9818a8b1f0afc17f82f88aaf03742ab458b891215622c4c01b001a0232145c18b0516063a2c1c3b3081505862748558812f096419185a9040604e40b080970381160604e82e68a07140c2d0428b806e0a2a1b0c3590bad0b7616e836089d713ac27184288aff0ed40ba42dd85ba09822bec4eb0a9904b61d780dd025900d601a80e287db09641f641b181f20f2c10281b1027907b613085d303d9155e2ea81ee8aab19842c481748a8313ac20344f7876a13dc1be453f852e0d9a29bc9db130a02bc5244429894610a2293c9dd0a62277a292c011000e0242277c25104c111965ab8b05033a2732161c0a5058510ae215846511c1131626284ef015e02dc4e745238b5a140e2cc811c83230f2c1b8850280bf062c0c8805f17351146228819e823716842cc811a840f081c32f838e89ef0d7c27b4521817a254227fc2ff013e0312076c4ff062a0f2c07640c996ee0322065c0cb02410f6e1d783da8a3703641464505810a04aa280c5010b59140e18a80ec8a03166408f42d5860e0b5227bc66306c513be4a78997017a28fa262c94f128602cc4bf44bf8646167225ac4970ac1009e0138596895f27444c080af148111fe02f8be08057017c015402d882a00c4016447b86e22e0223cc0f3040910ae21584ae87d311ec1f48478860b0c0c219809d08fd09e61828278895f24c42b8892e89330954219449188c61532242c2d116d10e6e1cd81b888ff2e242d7444b8896098209fc25b027d119646e856311bd114e18a8bb887ff026c12d83fe88a3170c2d1435d86ba17ba112c193044a0a4a226c3cd1779112e2d88138881b0ec423b840c87e30fbc1f8444988c21322134c13504b609a2112c2250b39104e28b8412888f10d40038039172e0ae2032c065056d110e23084ce888316c4130443585760ac40308b96886702741e6813e8857159c2b5892c8853129420344138a26101a063c09f05fe031a206c08708170bfc0ff438f88ee0e3a1ffc3cb027d0fee079813887db03e41e5813c85270ed4149438f810e067a1adc35b0b890a1e1c78286809f105402742e787960b9a031c06301f9015e0188056807b107c01e40ad884202b21a9c56106a6157a171c3b305c503561d980d505c50fae1d683db81b204b21ebc16904190f161dc830d07c90eae0e7826086930ecc1a440ed81da04f21ccc3cb01ea04f21c5c1d116f50b0615f83ab05810df61da812e86f30f540a44349810a04ba1a2c4a10ab905de0bb813e83571424633403d807a06ac03540ad808602b219dc031082a013219cca5d0a522962199c1e102850ca600b8bd4837b131c22181bd18bd0c9621f84a686130ccc27b40338066023a182c5c30bd90bbe23186d485db08b40734291883a0a4216dc04309e90a4616d829085d7118415a42e9810a1a62173c0f502750b8e044812e85bf11fc242840685bb176c2f542c788d60e9a161c15303810a6e18b837d067d0a661fd83ef09ed0a4e041812e85231314248428d862a0dc41974279838e09e2145c42300d50a1e1cb82c706590a0e28583d30abd09e60c9819e84ef12842b041bb87a615820b2c1bb02ca0be2135c4d7008d09a611d81ba84bf14342af423b8b4a172a112c5c70375081e23b83b106c507fe15f82d483ef144c28b84870902101a0f3c58705f106e61d182e48363176c2d641af86be185a0c2c31706cd05e615f82f882ef2e7c17c417581ae04b20b6c65d03dd059e23b876882cb162c3074157866e168a0a7c07b074d040619b82d48197167c2cb40418082032a078c1690381033619a85ae8197033c0714099837e02a2016c303060e00b203cc3d10abd01de1fd8344805b26a4612802c808b1094022804880cf10d43294057882a26a2029c6150531013e01881590b6a2fba01fc031082a00fc0f585f90b06056201fc327009900be171839f05cd00ae2218b9a8007000c02f802b005e2e54515402f8056000c000817902ea05c45188a27144a10bc25f853f0c6e18f45e3861d005e28bc01f804f141900fe02b803e809f289c5178537017e26540278a37050e0d2c1808379063e0454029402f8056000c000817914620a9c514842f02ea289c0b88a25097e14fc31d8b910c721864299802f141a015c03b8301044900be29980bf132a12fc0178305044900be2078277178a0c7c017805398722802027ca2700ce102a015c00302f2000c0ba80790002033401582a7009e014c176842f17a22f1c31b80770132111c2998b14813312fc0654077885e2f445e3863700ee12fc1f3407781322c1a015c0cd00f2014c00082ed000602e45878b0d00ee10bc0158bd080f3033400080790a4903360b8800281972c3c2998b04815b0cec0244099885e103c60840798006017c5ca40778a6e05d458240758f7e03cc451405187761562011c05d17c900162208b96800701c400182af053a06140c38001000a149c5114005800200145138a2f0046043c5064023945e04545f28a00800b) (ReplayFast.packedGroup 6 0xf642968b668423073c0e9869c841f054c10740a78d961a9c0e6840307fa005400d80a7094e1b1404f85cc8403003400f814101c506c60938142814b029413280a5029f08cc074c4630b2502960528381079e14541fb8015003e101418880e909f20f94234850b01f6150c14a836881d302941e7831107020f9418b83cf0806006c185814e814b143405286c70d060f4423486bb0a2207940d884fd0abd029628a814301d2153c052856b08d20f4410e82010d121b9c35f827701e60a34355420187a20ef410086870d1a0e142df4201843a09541cc85a90bce09840e282c30496177a074c01f002a03f435c846d0d9e1a4437482550be216a42f382610396074c35886ed0b6a1b041d484fd068902962fd800d003e0c7c07483f7080a145427c80150a1a0294367868309c208041088a7501fa0e04287822b08c61522108c15301de03d4363822b042108063418015003e03ec2fe86ba814b005400f801b04021a4423480fb0d8203cc36f80a5013a27fa146c1cb02710806270828d02a62a2400a801f08d203ec3408a7501ee0804344850b15510a3627083ad04aa0a342d8856b05061b9a2d8c015003e0f44234827701f616c453a8a0b01e6026c35245fd81e629d22fdc0db0a1b1ad428a86b90cfe0f4423486b301e6144428682770bf5143633f82550d4614340e5844a8bf715ac35b45f5876e0e141f245ef8cde021c33945ed86160f922dfc30f07c9156e006801b049a02320dcc3bb078a0c3424481b88a2b093c00b4511842e086435a450d8cfe026c35144eb8d3e139634a84dd0d41131634a80d70cdd11f61e8827688db1ae410e86ce87b319e4041869e840b079410243a9842a17021d1c47d0ac20e8c23642fd880e15720bcc2fd02f10e9626285ef0bda254c05d899a867f0cfc4b78ad3022229b219fc33f12be042c549433f820e04144c2408f8022001c04740ed86de03b2170c3b704fa0b841c183a5067d007600e834886e7050c180c3a911620c04449856d06e50f1e28484a50ab90ea61b9824710ae0c04449879d04aa0ea41e388af09ca22ac1d680db09c20a321e3c3c7050622ca1e3c3010ace224a1d4c3890602224c459856706e7093c45a4301849e1e7445a814111620ea41e3856511660a0c457837309d616a4316830107b1123628a851103d50c0618088a4851b0a34246839885b70d0416d833c89d70b9c04e88a489cb0edc1e883e5114a13ac44985f10b5e161c1e5809d09ca229425a858e89d7050439b809d05ce16ac2cf834909cb0c2c44e419181ea0642246c6150b5911a62868078840711a403e807a801f003c1014429801e10a2209c00f09d5101e007841283ef003c0fb41ab801e06aa1a9c00f06a50b7e00782de81bf003c06f4401801e13920f5c00f080d013e0f5804e87eb0fd420087e508e21fa2200c47708e621a21fac86b0fd611d44454379862e0dec19e412b81b204aa005c00b17ed0a261e8855a850f0c5406c828705110d462df8432864f11042f8432187a2171a007c5c70bfa003c2e342f1822229ba0a2c24f0289032e1ed80d901950bbe1bc83d517610b061e983668567027c2c7417381b605ca138c25b0be909be0c9826d814209a2051c0a3141507fe17e81fe80431174267401d8b1e18242ce400f8bfe09c41a8800e802f090c0a1400f801e17ec00e860104de09c41e883e50772023c20083f5091a0edc010826d002e1b8433d86d70dca0c0c04289e313d60c9c07289aa802f003c00e808f002e0acc17780a505810bbe2b182ee85830c0c2388a5513da0274042866c8567003c00e808f0cea1b442388085060e27b2137c6db0dde153c13885fb0cee048c1e8826f001e09b400e82b307ca01b41db83b90dc61b4c047808505fe0d244f189eb13ce168c1af8321066a0b0417880c28bf70ef42fd460184da09bc13882b087bb0f3c1b2435187761342139c35116b909c6138827307c20f741d345ff84de09b41878461056117f61ef85fb87a22e12297c3d107890d465b2835115890136018804c86d70dac5c6852f1785103e2078c608a732edc0314437886e17ea291c01100f5075629c8be8827309540f282610272179a0dac0d90a060f6a0b9c0f3177a085c291406780b206d4033817303a917ee21d8bce873f0e941cf833c8bf3205423b88f0830b0f3c0c245f7876e0dec5be413d96fe315c09e45f582ea315c1cc4505876614122f9c01901c9012621080488be309541cc413f813604fa2f7c4c5016a02c405c89468bdb030405f893c8bd70044003808c895f12bc2f58955017626722f5c0b1016a2522048c01900160242067c0cf01c917960e587de8bc725144be80bf130906260a881888bc3021437945df839e072c3494485890a2dba0c4c1530311175604380830df5174e2e985d48bb7021438745d98b522ef22eac76f03921dfa2e9c1cf03961db22e8c5411302044454745cf958a26040828a8e8a832d544be81131515138e5258987015e2772075c013000e03aa09cc25b024a04e2101c4e30a8105861e08160836f0dd407a8523073104e62d483230bc204e40db82028b9b126c52245cb8b0e163a280c0f50a0116e612c85b9086516ee12c85b88b4f16ec2d388868b7713742dd43298b620ca4203406b883e01aa2e3cbb1029107f651d81fd1439171625684ab14bd0b7612882dc8013)) (q (ReplayFast.packedGroup 6 0x171c1de88d70ac623641e8856108d2231c03c849701fe22441e6809d0606141c0798bbd0b5e161c17c8179057a22f41d3830b09a228641c28bb7008d0b76158844508690b660f084ce85af142414440a1879a126c050813505872e7c0bc42af8b762ef200fc3c1003e1562156c49d0745014e029832c855303dc16e420784ba06c20fbc3bb07c907ae0d783da83b3093c0a141c7877217b20d9c1b3013e026c3e041b3908a02743c241ab82ea12fc1024197842e086443041538ac61d120a8c5a7110a24742708930829f07240c9840d06b60e3a000c001032d052600082fc801f00040074145800210a2074c0010825037e0008406818f00040fb40a7800206aa052c00106a5028e00082de807f000406f402d80020e1a00fc0010801006e00081ea802b042408a8abc801b04240898968800300fc0a48001018e00b411f83f7080a006c05284f3002a031c01681d90d9e1ad40e3824b018e003400f814501c6035c548401b818e09140164015818e00b400a815102920054063814e802b00fc00080c7005a0fdc20280e9014e076436782a9048a081c27981c70ce21a9c0a9800d002a007c00d80e301ae2a240d980a28553031c125802c83b3031c016824b1671071e36684dd0d6900fe063803e828b2ce433840c7818e076406385c703ae000407480a5048e2ce433886cb0d9e1b141da83030d0602741c582450d2d031e13285c7028a031c00080e902a3091405240e981d21b2c36785630d9905160ee80c6820303cc10c844a818f099400081c503c6040436781490d62094c35086910dbe10cc06385a90de2179c11183aa8203100c1fe83f7002a007c20281510d4e15b42b386ad0d5e02942348329028a08c4352810101f60864509415183c607140a882a9055a071c3414241876e0902156c3d107fa0fdc006845f014a08c4187838907ca152c5ee850b08690aa6345856d0d05054620183fd07ee101404d832902a2005400f86c50ada159c36c86dd014a11a411886bd01f608640798a1282a305241e880c702a209b60c984b504d90a761bf83c482a31a5c2b3869e818f0f4412d84330b5e0cd40a9815108be0294118818d00da031c5dd849704da064c34c8389078900de0c7803703150a3622d857c84d301f416b815e84830e0c2df4211952a04144c340ed84b203b2095c3af025504a61db8128841f0edc1bc41d5882e0752101c3010e6d080616c820283e307c40f6c13301cd06fe12881ec8333096423c419787a612342af403f847e00fa053c153014d05160a2809f013a19f20a2c6a901361a12000c145049e0002080c67d01e61a92000c55b167200040cb82430d9619c40cc8101037e08044e741bf849a090c59c855b00021b2c33881990202078c5dd81bf0d8a0c0c4cd809d0d05080618186c48373273c25b89d48333020c126869682030bec59c82430ce20004365830b0d8a1b0c15f83b3010a09341a486970b4611d4080400184862ce4338855b049206e4361824d0d2e0b8c2d18337066a0ecc100820f0d8a0c3c17f8151000206644e784ff03b21a9a107c40b0d89080610085ee8373083c1dd83f7080a122418681b9005e0c242ac420f849202920cbc243049a065a103cb390d69080604182e8838f159c34741c389fa06420cdc1c704c103b607c80ec83130f0c2c54129879e0dec1f2404d86ee06d2016c02d007e013411880a5029103c6041812881d303a437885710dd903a62b3856b0dd50136026803f00c7091c0a1404d809a018c01f86970d6a1b341fb8405049e1b3c27984dd01d20b0c35381c90326081c2b286c30d9204dc18683d10ac2275c5b18683092e1b14059826881d300fc2b186ca80c700fc0a1404d805a018c02640a78942070a031c0630586177a031c03f0286084c127806304aa09842f385a90866159c36f4063849e159c348404d805a084c34f868f04aa0eac2f3868f04aa16a421986dc805b03a42c9803f02a6007c01686cd08c2013410d86bb041e029c078820d0a32018a053c03f014d00b607481890b2600fc0a98151005a08641118461055e0aa414e82ad0dd6065c108819b04022d2a108cb5b04030c0c36e419b8872058c21b83030b7a00045b08b590c320dc419d402d81d206242c9803f02a60544026846105520a7415686eb032e00b2026c1890b2600fc0a9815108c20abc154829d032e2d3c5a88b0516922d5420a843b00b20ddc1ba84d3009900b65a78b51160a2d240168b52832f084436581d10d2d00fe121803e830f0a8c1558342807f098c01f81970d3a1a8411e81870d3e02942b4869a830f1a8411e83f7080a147427284f3030d065e2c9823d0d420fdc202845f09e61a7c2758187847a1a5412085650d3608042628221153100fe120823d007e162407483f7080a0544279818703360a340cc8197137d0a362378151032e11920cdc151033a066c58281978aa614b43784187830e06740cd8b10830f272c0cc89d6807f0d1401f82630b2500fe0c3831f051a090411e8151007e02fc000819707ee003400f840501d2038c26284f307b2139454f403f830e003400d808d08060fdc00f815101c6118415782a9091e27944e489e113e600fc4d7431f84c60ab42c9428d863e0a321a2c26303110c7e131840307ee123c2308592851b0904006801b011a08f41fb840513aa098c5ab80e909e6) (ReplayFast.packedGroup 6 0x1e5a0a4c3ef02910b26164872901b61d22164c0d701b221920a4c49f0291066e1e0859c82570874130412384a6066a029c12302560b3416480528783182c23d41238b3a048c2d043bb81ae140a143c0f701ea1e52091c61502460a1a1d8c1d10ff50e8e18a8836872717e4491427b842e09ea1c7c77708ee1f6209ec0f304b204f20b3c47502cd0e1e12487e486f3021c2f0436588e211d43bd40fb81f60d920cfc1d1033d0d9e1b3837886130c242154139842a04e21c0c25304aa1e1a09ec0d702790de61bc883b03a21f721bcc1cd03921fe21b4c25104a620ca1b3c1d30396073c3f1435b893a000214dcbe705350d4e4bf8ac3020a2a32186c30d108e02743c3435188b2006a1a2c4df0f9d02c652480b113b50cee5248b53016a261207dcbdf06cd01265fc808f0b2e03ea01cc03900910cd62e88541022e04544ad432f813e1ef218fca9d1316041456f430d813e026c3e140dd904e212c06e872686130c242b985750ada24ca184c3090ade15a4473430991c6159447242eb86120bac3d24309813a027c3bf42eb813620d2172c09b013a21020cbc2eb032e0b9444a42c5858a1f3217ec1d303961e12175c19705d50bde424809d0f110bae111821d10b10b96110885485b30b6443088e709c2234a16ccbf110c6136c42e41978436065a169c4db065d0b1627084db0f210b0e142824300cd0a964f789e3065626aa142c28502850a4e0418304850b093c03341458a0e051213dc0db0239067e0438475033d09d624d817884df0a3405341df811e2f620bbc1df09ba05da0efc87309b621fa0bbc4e11231019e2e3806702ee077c137892904f609bc494830d038a072440e848b088509be0e981d104ea236a0efc5c700ce077c137847d125109be033828511b6171c1378176850b171c0ef847d0b8e019c0bb89290faa0ee41e881410eca243c04e830306160f941c1891b075e2dec13a41df8b8e05dc142806710a21f540ef82530a5e243c09a85a90bce0e24495822304c10a1603381df02ee171c494826f8ae20ba449541df80ce236c42887d5013605dc16285c707aa2eec03c8497050a12a42bc890f0152199c1378645103a0fa424581df14850a1621f885104b60ee4494890f064a317c182846b01020c2c172427b88fa21420bbc06702ee236c47d85c70faa09541e88561121e125c04e83cd06a109d611f881c82ef019c47d85c702ee1f52136c1410b8d05de5dd8141092e1d94194890e820316442cf83488117021415e40678116019c2e3810108fa09d2080c08b00ce171c1e8847d0ad6158447b890b0fa2125c04e83cd057e0bfc12a81768117019c2e3810101160a140e583d10ace0ba43e9881b04da2432045c10100ce171c045827a850b0ba4149408b89160c3412e852f0286022c01782a5063d09ee08080670b8e09d617482748203171c033810104f60a141618567109e24340a7881a850b09ec0548293050a0b0e2b388f88527159c42742858396159c3e9890d01360bfc0ee830f147d09ee12e8311027f0c3c16f410180ce171c13a813f020109d62b58567124d04fe2b588f7109a0d2412981cb0b3e17a41308469043222ba080c56b0fa2213412d809b039611a4080820280cf171c03382fd04f611f409f4183830603f209fc2750b8e09ec161823f05d20c341e88bbb00f2127c24e824105260a142ce85a9027e144c06f80a308ae0b62149c7d30eea1f1c04184db09ee11bc0f08442850b0a4c1f5881284f7171c13a83b905860a1417483d106160f941c1827b05a6242c48b83cd013a0fac2ce85a9089a04ec45780ef05ab08a41eb42d3876a158c486809d06060e2c11f881a850b09d416185c705d20ee45dd8079087e0c9462f846b06160b9413d808106fa16742d482850ac6213409a890a850b213c09a890c84f71f4c2b187d084eb0b0c2e382d508fa09d441f87b504f60df42ce85a9026a23aa13dc083047e200213ac3490b460cdc2e183350b3a182404283b51776125c13a827b050a210c184823f10150a161e6801c84eb1e0c3df809f05fe0afc06182f705a601b4142827505d504fe13d813f079a210c451825b07f50b5616183b50b8e0b541a98bbb0692021424b85a3066e0cec23885630816243216ac2c3076a171c16a87b507a201e412f84fd113609641a242d58692168c19b859d0b5202141da83d11776097c24b82d506770cec3e842d588e20b5420583930f7e2ef4451435391ee158c47c434581e606ac1a242d588e20b5209fc13f177a20b21a2c23d10cd0cee4858329879a027400e42c38b8e0b0c23e8328865b0eb4270836286531c043a987231776125c11f8717039209ba161c5c70ec2158c3b182c305d21d2a161c3d104be1cd45dd84970e021d4c1e6809d0586113218fc1dd099d0c260e48193071d0bae18782ea85fb019c0a142f584b203cc06c813c85d30ee418582df8712134215ecb7906f9019e2e3814100cd09ee04d809d1085019e2e382bd08fa171c15e80670f52231c41c81350b56196418683d10a5e09041c488cf11b20eb426d824b0fee07241b1826f08de125c2244067857a171c23e88bd07620af425487a9024a171c1de854f1072026c18780a9118e04d41e6814f05fe0afc2d585af0fee09ec2c381dd0626163c17a8a3f092e019c14484cb07a228e424080c7074e148c5f042bd8f52)))) (q (q (q (ReplayFast.packedGroup 6 0x4b45c5832c80cb0b140328151025605dc27081410ed60f6c2ce85a907660bd20bbc12b02a209dc0a0875c82732efc45b412b85b201940a8812b124a070c0bb813908fa212a095c2d900ca0544270812b05eb11f4429412b84aa072c09585e70b5210cc48a4139839604e45df88ac84ef05440328925076a05d42ce85a908fa212c48381350589070e0a88065124a11f44258277092a05040e1427782a211f44258925076a0194138838e83870b641c7821d07f5019603282f505b10196032888d02a20f4423e8277104e0b1443c840d10b22efc03c81c302ed0bd6437888d10f2105439783db071e16741e685a905ea160420b4065911a0e3c032872f10f20f6c2ce85a910de1604226841782ee2efc42c406580ca10560a0815084ef094c13b8826880f0204203893309c224820b2c19302c9104e2588aea878303d407b879885230a441e0889a88171dac26f875e880f137426f892287df27744d9810d12890e161c28113021225021c2c9a1021a24fa00ac01514ce043c545435193a2269408489b0865f0b341f780830e79010e10780430bed07de04080d703ed0c8e25984ad13250b36042808701f10ace2b58902853b2dac5b782cd13c10a461e080f30f6906660cc87d70ad61f6a103c1250ac623020dbc7ab0ac61eb20ccc5710ace1f620b9c221036d04962098173117e05043a6807909fa090c48087b7040e02042bf859d0646066444e8bbf08d223dc47f83cb01ea0492103c173047a22fa0b9c29111ee081c3a68413049e24042b3807911fe13f4234889d0f6e08641d480e30102073c12281728523081c3a6828311fe093c2b3890083ef020406d875a824b0dd409241618eee20640b980f903ee05843f741f788d2105a0b0c41707da16ac2cf834902c105ce20b817302821fe20b9c81904aa0e642d785870796105c5dd880d092e02742c7816185d2201207cc6f302c21c3c14e871b01f21c7412185630e3d03e60b0870f050603e438b4161882a0f440b98715053a1c6c2b8856b0e3a1c7c1c2840702c213a40fb871717760a44107417382e61c7414e840705061c5a09cc0f3065e0d4409c417384aa0acc38b85670e3e0ddc5df870d04921c2c38983cd02e50ace2058414853b0acc20a83cf048210f414e44078e3610541e8825f0e1a0f2c2b5871f04921c2c20382ae81f310541e8825f0e1a0f2c5de85ad0b0a03e42af84fd08f60abc38a870b045f0e1411784ed09210ace20a82b307a20902159c71708561c5214ec7090e2a10545dd842b092e1c4c38b83cd026a0a742d787110b0e0aca21ec47d08290a7620a83cf053910ae20a807909fa11f438486f304b606421ffc9af13c204544f9423b84b6026c11d83fe822310ac5398ad7022225d2215c42b152e04144c4442b8216041c4b14419954a2ba40838b7085e30f8c08bc41905e2045c08a8958883325ac56a811314d110063eb87db08e21ee21c7c34505890df638884730ea10d961b2877108e61eea177c38f0f6d059e38d81670e990b8607a80f70f3905b610b81e509c205b2078c419083a133a040c78f010210040a1408188561004121888b1776125c03c872d10da0ca443482ef0b56167c07883eb06fa034c43b808105c10bbe1e68bbd0b02215c28c887c82a30bbc0a8443b85de15da21cc2ef0af510de17787c888570bbc441442985de200a20bc2ef103d1056177871888270bbc47e40f196fe222c12680f10fd110061278400881b086407982550396026c225440b8322101e27e807888030bbc441814110be1004444846910ae0864141887d01c6073c12587e888030bbc441814110be159c44543098e72158c10142b997760c2215ac38306850196200886080b7016c03240458572011415a435b849608fc0a140458706011214cc35b0ace0a621adc76b0ae21da2092c22106b5014e06c83af06e20c541e5812500a50ff62b588ee828b01e40a28bba868b0d143c684db0f250d1626e834487630ff41d888e2880b25f45a980bd139909e605b8a3c824709e40914403867602e40608950858b0b143ed4401911a15ac44443fd83a6073c410436f8bf211cc23887fe85a70dbc16943fb8396094c22083fe87f3108c0c643f7813a22821f8c6f5013e1bf217bc2f7013e026c3e243ef8bb61fca197c21509dd09be1978780819b03d450840c5813a0314066813a81fb128c074826f0a8d017602e80fc87d3152c2a68423014d0f1607b83c487b3127c26643d784b2095444a42d3875a0b4a1eac3af0a3505261fc814887a7106c27943c388661ff21ddc4e109be240a1d9c13512290e6e2228c4686f30de42ea8770825f11440974395920a03643aa42f185e225c207dc1c917d5009601280fa86bb021404187e4864f136c3954037831600dc035419b83360f6a14cc56b0ecd038e12a832680ef01dc1f884f8801b173c0068a67021a256a00dc43f0035001e00380e2803f1224156801f093e157421e84c8805b0a641cd802f005a157a1adc0d7023a0eec1e18594809b03cc10d804c847708ec5f543518bce0e542ec42d3862a0b4a1a0c3b706810b8e03c8561018e144c28b849d06a2133a06fc0df00f10b5e187844282cb0afc04f82ff079205920ffc49f05ad06ee1ad81ba82af0d741304089876611d404482e302ae07fa1e2c21707770eec0ba43c3871a16321e0c0f701ea) (ReplayFast.packedGroup 6 0x25401081e1062102562238095086905de1da83c4829f1e943d1876f029e1dfa08dc38502ee0e744a440538a2a014a00bc127002d014e08d8307036e046c17f82fb12261f043aa854f05a6019c029890506330edc16fc38308510b4e08d82ff036e1d543e082fb05062efc4888129114a013448241b782360bfc16982fb04da06dc48983bd0ace0b7c22142d3860e046a0d7c913120a0e543aa891107d606bc169411b824a0c640db830311de046c2b188ec82370c0c17d826d0e8e046c47483b705bd046e18187b107b616742d4828300ce0b9c07a80b702350c66092830307f90b9618c84d506810b8617088af01e61f4216bc56b0f41035e16b81e901b6035a137c2e504dd0f3e1e7837f07c10f9607a838e84ff09fc1f240cf862e033a225c3df074d112618883e08887049417f89108883110429a8526888327c429989dc86bf0cb4303835f069106de0db8125060622e20dbc30705fe23220ccc199036e1eba21fc41b09e110f618b8054887310e421e89ef0176263221ec0c1017e252a21cc9d716c602f44c14437933e295c05e895686730ce4295853114c508be11785c6830b06142e340df81be171a02ac0550b8d094e12985c686830d042e3433b8676171a0e3c1c70b8d0b8e17185c684ef09dc2e340438086171a215c5f50b8d0bc617885c6828b05142e342b5856a171a022c0450b8d07fe0ff85c685bf0b7c2e3413f827e171a174c2e90b8d0a2614485c6885313442e342418482171a20bc47d0b8d105629785c6882711a42e3420f841e171a207c5f70b8d102e60d85c687cb2fcc2e343e39776171a1e7c3cf0b8d0dee1bd85c687070e0c2e3437f86fe171a1dbc3b70b8d0e261c485c686170c2c2e343e187ca171a1efc3e10b8d0f761ef85c6877b0ef42e343b98772171a094c1290b8d0f661ee85c680f301e42e3436b952e0a74164405b80b62f62084ca9b15b604245b9432b86e22b64573832b14dd0016030800485df0f8c2e3403180620daa04bc21703ca025c2bf412188aa0f62013c027024102c605882ee8043097c010414d97520532202c405016a02dc5464405940e03045014403958612ec56343d18a5a01921e2c55506c50e7608289b6812f025c2ce416b873a0c32051c0a302d600da177c9cd16a602cc51e427384e60bba1e1c081111a15c4431439d85ee159c1754391916e22542b588b2870f234c492856b12410d361a689228307060c3f9437d85321d021aec9110ace23221a6c9210ace2342167c2cf11de11d440842ad922a15ac465418995420414571402d8ad6209200fc249003e062424482ad00590c762058730859f11cc23887fc8597049448984771019060e0c18806856715c4159429d853a0b3c165430f8432088c3f8416782ce03e423a837c85eb036406d86f681af1d7c06b82d790f6036439842ab873a03e214dc53304c30f9c21c831d0c79097e18785c684af0aac29f4253876e0a6c2fb422594a629441a68a18843f232c04e87ac81bf037c24e8560835b06b40e781cb0fc106b63fa81c9106d064e30c840e826304c417a41838852064c2f385a90ae2049423e87df04a6060a0c9c429032615c4092847d0fbe094c13085671012087c1c3419383a6104c23e812483070f0c3b84141801617ac0c1412f81ee0f0404f877c8247099c085410182021e9c091823f0ee5048e0d687cf0246064c0e481010f4e10dc0a086ff076a020c097846f08e61f2c0f082d6835b040412187a6824704043d3812304861f3a091c781086e048c23e87ca8247048c2b187cc824704043d3843704660f44121814100f2097c141823f0f9e1bfc3cd87c70ee60ed408181230f02099423e823d0f961e3407381d1002a0f12091c1010f4e10dc0a086ff04861f3c11f877307a2097c3cd8bbb092e06b40e4825704de0892080c35d0f9a10dc08082e90f6504061ae87cd02021f2c28a87cf086e0e443b9808708ee11f423487810f360864091439182021f2c0ee81010f960d743e6843708fa11a41418781015209bc3cd80ff0f8e072c07b8a10820309740ec810086bb2ce412785670f9d006e26a801a869f2efc3f841018ad61f3a061c085013a0bfc08080c2869726e44f4834d13e10cee29d8078818b0f3406242e383ba0b8a11dc1c90475001e00980068647002c27a424591c60c8c040821904b224441e68bbd0b52179c130824507610c8e2e3807909fa16e4488427384e60d341a58acc85df2b04139834f16bd02be1778323095617144c780af13ed0c8e4c88a61015e27e2177c323095a12cc53280af13f508461b282ee8217042c108427988060cec13c897c822f10141c885e28217042c08b41c386ba070a1abc53706ae14844cc4413839e1792206c95b12be02e44a643fb940a0424509404183ea0102108c11704220424086895c863f0c7c1fd8109022625ba1fdca9d14da04344af410b820e043c085896087670204110821d11c50b3e167848487430e8425e841287432b2c2568ac6873b035c06c87e68723030405d89da86af02dc0598944816302c405c80bf133101a6034800485970a744ec82cb13b50d561ab839106a90cb6042858285eb166c2d242e387a20b8a162cbbf00cd046e1b880d902360f6a13bc39d0741070e166872882ef0e144d64151821a29c20a5ca6714da02e44ff4051849e090c028814a8257)) (q (ReplayFast.packedGroup 6 0xc0c04e838b00bf08fc3f5404b97b208fc2f540238096099402f8463009608fc011405f809608fc001812500fe008c03c84130506040c14880a28047000c249812500fe017c056809303a206e45ba8563004502b600181251012158c40340ab801a0c7c05f811a81331014206404b8132000c02540a38806130425e8ae081370e2409f4099871204fc03fc09900fe050a04cc09505de01fc12f83e300f2104c14184fd0132040c148809b047e08cc11e828305860f2c20980a3076a066c0558271027a20ac07e88988157024c24981c307ea26ea051c733055e1ca204dc41305060a4403c8103024a08fc249809306ca0de44dd4099812a1eec209889f05060b0c03c84fd07960964157819110d608bc47a409585de01fc12f812505f6012c04a890301321eec11f84930046202404981d113aa2744259837706ea274c47a8067052a23bc0c280ef0189026612f82650095025612f804b024a01fc2b1874f076a23b43dc825f024a0bec04e838b047e201a03fc25f00be0e2412f805f0506104c14880ff024a118c03a807f034e124a03fc3e304be0494136805f0506104c07f829108c601d41618099012a12cc571807f1439025612f812504da017c141841301fe0a44231807501320b0c50f8ae500ff0dc403f800f05d615ac17b400f88c6051425284a3001e0a34140817b084d01fe45d856b11e901d6032806b80d612e425e8ae880d72b242598ac680cb097c125849280bf09b4025c1250566081c4614031818602741e6810d0275006e07b804b08c625cc25e84ad096625a44bb8975037a259c03c843108ce0e244b880a70036107420f897912da00c44b2404b81ee017c10c896b00f214ec1f180f7071225c41b8805f043225ac12f825108c6150c27e804b046202042e0810080970e24231854309fa25e44b5897304be0c2c28e823107ce020431d82051722177421d83590aa2154c08c897501a6012c14082b480bf118c4b9851d04c101761188081046608ac1c4851d00ba03dc56283711586017c23184fd158e09cc1f38297051e18e44b48193157d017e07b8acd01ee08c4040853d158e1474154826080bb224c3ce821d01c5015e208814c8037106c00d4045860e02140648504807f0b3c165403d851e0f6201bc31d092a0c9c397402f823a08dc1b0402b878201d2014c30b054602b4085402380460b340418750804b0a0c1424023859a202200fc14317c601fc01f40198312044c0a840038032002c010825f0046007c11a84610292000c19080df083a10d41b684170ac2131c03c820909fa106c24182e305860904054816b004a174c22981ac804b28441f28a4680470c441e7401f8006007c26383e2803f118400c800b0006105c010825f0152007c0c58037007a0b8c0cb80b0803f105c190825f003e0dfc5df82770049007e230825f0242133400c800b00060c84120841700420b0c60f802300be00ac01e8045003e0b4a011c41708c202a412f84cd092e006400580030642090401084a901be01e406385130146120c20d84fd004600a401782d90536298a017c223043a058c3c84029861a088c17540238152089a00cc063001708f420b80a900f213f4001846f03c209b412183210482008412f800b01ae00641b6837f07ba0b0c0118029020203d41738bb90b5616b4189838d0cb216641d38201074a01b408f83d106c500a618a80d901b62ee437b402384de036406d83f101361c8200cc321048209b400580e7082e02a4001802100f2090c21f83e30986127c0f0825f082a0f841648095037603c424382b101260aac1668bb306a2072406e833904de02e4152400b8642090413680e7082e02a4001802100f2090c21f83e30986078412f801900ca002c19c82f709b609ba005c41701520c84120826d01ce0084121825f03c2000c1f184c300f210fc00c838f06fe0b0c07a814b1862002c5ef823f00d6062a00cc0a91522282c05c8a9e8007118420b825f099e06dc1bf81ff026e02a402b8357054e05c4017829d000603bc1068290800704dc12f81b700ae07fc26484cf082e02a41ab82a7005e05c4036837f05860db40f0849d0642090401080ab01fe017401181fb01be01e400c80d1081213f403d81dd02fa0e9c00183bd005102ae4d98ad30166284a02bc13704be133c0db837f05860db40f081c50992125c1908241082e008402b80df00f213f413f80ab029e03d41e5816305d62ee409d83150b5e22ec2e588c482c70f2c11185f104aa0c342d781910b0e23cc2c78906829f053c11181dd0ef1053e0f081dd0edd02ae0ca80ab05d6058c1108165029e1e2c12487ae82cb2ee411d83a282c71eb411d883c8157088c1c080ab0476064442540ab8f0e1f0c0b287b880af105c05482c303c2008425480ff03ba015c055815985d60a1c14d8a1c81570864111883104761e7a02bc30f0ff6086c3f640298052047c14e85950306182c1aa805702b207a41b582c9033a269a02bc5b30b6e02ac5d3816300ae2d32169c0a907e6065c113c16b149a293c294806483ff07fc09bc25f099e04dc19941ff8426097c26781b706fe0b0c0f081c50642090420b8021030207fc12780a905a6089c1f982ff02d610da17fc2d901c60e3a169c247046907fe12f8333099d06de12f84cf03c204fe19084488043097c1c4845d06420a0c0ff813f0856) (ReplayFast.packedGroup 6 0x84c29d811f0656165408085a907da0fda027c4630712021c1f184a301a6013a031c025068e018a027cae315ba2b6456a8a6f009e2ada00fc389028a118c00e80cf05020ad41cf82b700e2007a043c0a90712104c00e8025068e044c0a1824f005a286c031c28701ea03dc16b81ac805b0bdc175856b02cd0096016801d004900b60568067005a021c092808704da0f8c24b8103007a0ca40314087810e09b4045819500be0222045c097010f021c11f80d50606027413680c501f220940458062818b021c06a826d018a1dac083825902710316181826d079a02745c18079177e13f439c82af0189035648a826d00f22efc3ab84fd114e0ed412c80f3035608f443740c5847a1cba043c1d1010e08fc1a7408783a2021c04bc23f0ef1021e0e681c5010e2454423823d04da21bc04b8756810f12c4226809d079a16bc2c3817900c7017c011402d815a019c5df81b100c6017c0cc819d03120ab40798053004603540628087049600b43fd40d5849605ca056c243050a02b40928189177e0532056c24d177e017c1278173015a02241eb830511da203c46588a70eae035410a824910dd02263e187b90ef20224382400d803a050a001c003001906be001834c80c7000c031405d800601720ccc003033102ce00180b2835b000c17040538006014a0d3c003070d06760018390832f000c1be419380060d720c8c32104ad062e00183928313000c12241858642071a0c1c00303ed05f6001840082ef000c108417580060a620b9c003076105c600182b880ef000c03b416d80060d9a0b5c00305f9059e00181b282cb000c1b9416380060c020b0c0030649054619082c6829f000c62f41478006051a0a6c0031165052e00184928293000c101413d800620ba09dc003116904de0018892825f000c490412d8006245a095c0030f55049600187d68103000c040412186420e9a08ec0031045046e00187408233000c392410f80061c0a081c0030ecd03f600181e281d3000c09240db8006239206bc3891741034e1c483e8811b09f40464029853e00a201fc003007d02c600e80b0804300840b040cf81d20f8a063c01d0815029e001890a814b000c482407d80062032023c0031149011600187548087000c489403d8006244201cc37b087900de1db833c80670e242a140318712152a017c3890a99003600683b703d21d443b48707060e00cc033837b062e00c41e780d3005e1364021820f05b60a3c0674033803a1dac1ba807907c613f424b80a30eb100c600e837b062e10f4129803d025100be00e876b0e0e00bc0338759079a01e428c84fd055e1cea017c22102e60dd407a802e801b07a400e80e707e600cc06b800d00621d4401b876b0ed20c1c1bb8a9f05de2a8a018c00d03d200cc06b801d07e6039c01884df0776101c00e81e901ae02140738265047e024c41281d1134900c600e80c900ce00c401c8932806304b42ce85a900460c1c54f82ef15460ddc3ed803112290036019892303d2035c47a875f003a249411080e7008a0994006404583a208fc40b400d860e02140228a8b151a2694036822905de012400640338066011c03e823f06dd01f61da81750b460cdc00e8177004613741968906808f00cc00e875d0ac61d6a019c4e101b600740f483f301ce00cc553823f092500ce019823f02cd00ce01984e101920b12019c4e101b600740f483f301ce00cc184812b0192008c0338471116600e61bb837f154500ce1d684e101b600740b6821703ca008c2ab81ef08e2175c381876706b203cc1bb827a803b08cc209810f05060c841c481c7007200cc054842b04be090c209826d00f20a341f18507014e029423184970a9a008c00e802b03660994035402b86420edc0638331058d007603380f7005603d437c83c9025e007201cc033071203f41f140338712118c2a5810305060c841c481c708c6153408c810b007210b42a5826d05ba046c2cd8033008e01f4225411b847e0c841c48119021601c4231854b1732071c2a680390042147412e82430586008c249810902360982084c10906960b4420c411b82320e2413684b3059a0ffa08cc26d047a039a089c413021f0a0c07f410d934e268408789ac820f0744149409b8712026c2a640f193e214a44fa40cd813a0332077cae512ea044c5394019803225ca04dc2330135038e1e580f506ea03240da851f0335037e00181ae819f033c16040dd935604144da40d185760014158408d870609dc1df403b807617cc046407f8a020b9a031c2990e85002e031800b03b201fa031c00b00c503260f583d480ff000c28e822304420ecc2b188628017000c1218221047a1474040856300fe002a063c0bf1436292c0838a08817f0fec08a810f13fd02e62b888cc816703d407b879503a60b82058c4d5081502b6197857116e9017e18583b9079d002e28e800b00060f0a005c00b0632017a03fc07909fa0f8c24b82fb111a1e4c03f888106ea21c4051c3cb013a16045dc85af072e079a03fc79307c6125c5df885b04b221c404e83cd086616bc2c3858f061621aa02fc26d0102039c06b805f07120fcc03f82ef153e0c0c438407f8102017c1c4807e80bf0204051887b00be0dc4141888080bf020402f80d701ce0994547405f83a2017a051c0d701ce21ec1f9888d06ee2a8c03fc26d071e00dc438887b075e))) (q (q (ReplayFast.packedGroup 6 0x8c0bc849702e100660028011177e01e41f182c309fa125c1ba80a2802b005408d8019029200441e6807909fa0abc1238080803b001402f8013058603b400f4019800a004404e8bbf00f20f8c161824f09fa125c1ba80a31772014c18a8013003d0056002800b04aa004424c85a90bce0eac00a801d00410056002800b04aa004424c85a90bce0eac2b3824f04960472008c015003209b412780108033001402285710ac6006439f4021800a003c0cb817502a5007e002800f035e15c42b188d4803b093c12680f8803309b41218758802b001400b80790032007c041800b002a049c1c18013012600fc0a589f313c214c429589f713fa07cc0ea4015801e00140938017003a037c05280a7009a005200ec005002e158c48480e3009a007200fc00500fa158c4084019849a006200ec067177e22a200cc23f002100565df80468023003c00881930085004600285630171003e28e80058022090c0078005002a0094008801900260404064801b847a0e3a007c015001e001438240198046006400a800f000a1c140be835e8033005400287c2802b0094008800f000a0f2c07a8015007a1d5c03c84fd0336241c00c859d0b4616a42e183990472004c011819f047e203a00cc005004a003c3ab80f5079601e427e819b120e0d2400988ec802b009407a83cb000a02742c085af0b5a161c2c2800d0b1e008c0c2801306da01e427e847b01460c0c097401387060612008c143001f09b40028011004a004c12785810b5a161407a800f04da0f2c0028383034e11ec27e80788027001401e826d0025003e002826d001e00f4009c24f0559003e13680050022005415f826d002600941e483bd0852003c17d84990b5e161c00682f8802b0ef421480050616093c04a4013800a0274008c24f0331003e0028025043e1eb417385af0b0e003c18588c0801f009400288cb0792163c006c49707c500161c48025068e118c00a8145078e0f8c2518005084a034c00781f5001a0ef41db801101d62e82006c463002a0f8c251800501a6003c0fa82e9028a107c0288213004a0d1c1c4842501a201e427e841300a60074006815d02f605fc02082b7009e007c03a81630102008402e85c1039e04aa007c015028a00142128423056a003c006801507c600941a3846307120514002842507be0342008c015000a118c1f184a302fe034a006c01507c600941a38463028a001421284a301a60f1c174812102be0044006400f88c600541f184a3000a034c0a2842500f20f1c012834704d6004c006c17f01ad001600a83e300f20f1c0a2800f08c6104c174801d071200941a3800d077a093c214802300c6044c00d80190842106c27d824b02660bc4002802b024209ac0488028805700941a3801507c60e2400683bd085201e41e38413003213ec00e82e9049e018c089813305e200140a2841b0842003c011846304d200a6014810880330054006801b08c600bc0f88389001a0ef42148463002a051401584270546009400782e906e2006c089801d0826093c03180ef003212cc125818a80570e241de8429049e0ba4032401b828a0e24067828102660d0a00ac11308c60054017801d004a026c01580fd02de05ec0c08195049a00c407b801b00de02a40168a1d141a283c2188056806300c41748015003a00ac07e824d00460714231802f0426104c01280331152225c41983c906d2027c0ab8274806700c4174801d005603f41268023082615ac447882901421e52018c2e9003a00ac07e824d0046071420980530062052409d813d008e021404f82bc8063118c00a802f0462020401581c5004a00cc27e8213003a1704154812a80570054231802f046200cc2848413003a00c40b6824d0056020402c805b00c2098406d8aed0aa62ba40a783e280c30054231803309fa00941d4816a80b704f40e5813680b3104c00e8025068e02ca015c02503a6073401580f7105100c6174801508c600cc284802f00a6009402e801f005701ac0a783a0803f104c00e851500c50056089801f09d20cec124800f003a093412780fd02da039c00a402980522b3c08a8a6a805300a408a82f3085e2b42014c10d05a229ca00fc33b003a00b4054801f001e118c1c4803102c202fc0fc802b00ed007e231841305d2014c00e8389004a0d1c144853b015200b400f8c1f08fe089401482b6803f007401680a9051214ec284800f08c6104c1c48025068e007c038813f172e018c0148a1d142a285c5078a211426016425681590432151200fc01d005a02a4144853b09b2118c209818f031a071407e81a102aa068c0ad80af02ca02040df826103fa2932007c3e3003e00941a380791732018400980110736307c23182e9003a0e2402d8145094601ec034809b0286051c12581210a4a12bc127814b001e09aa034c53b07f10146273805080b701e400f8445004a0d1c60f8463003a053c02d802d0492093402880fd0a760a2a02dc01f004a0d1c03c839b009e118c20983891436296452d84b30359013e012834700d22ecc144401f801a021c0a2846308260ba400e8389077a093c21481130046018c02782a3003e2b6402d89b700ca0b44572404f95ba2b8c2178409056e1074210844f15ca2b9c31d855309662e4421d401f82660e241de8429054601b4089801d0826021c12780631436007c03c8025009e) (ReplayFast.packedGroup 5 0x14003800d0032002c4ae4019800a001c0058a95140a0bbc00c4017803a008c114800f000600140808013000e0074121801707e60d1454c4015821e158c12187068027000c00e826d05e900260068008800f0014001801d000e005403c80c709ae0b0c1ba80b10046007c07383b70706004c214803702620a8411f837901e10056011801f000e0c8c0738383002604c400e8229047e0052003cbbf0046007c073837b000e0074070805f026208fc1318014803f09b400e401580060014006818506f20052008c005001a002c271400d803a08f4006801103d90036006837f0022007411e8020801b001400180110202007412182c304da08f40064011803e0edc1c18011030e10a2008c383076e10a41c1801f003a0a8c01b831b04da08f401a400d868a00140018377003a090c008806d0016158c006870680430014001801d04da04041bb801f04860d1417a8aa2803f008c010837f003a007c1db8317004a01cc02a801d079e09b427a81908043003c002800300f2135400e80210706008c28a806707a60dd41368013047e05dc1bc809313e500961518428804708f400e4021803a08f400fc00f04860fca008c003000a01b4008810e803b003c00181d90331006605b8a92802f002c002401580160fba008c00b01950036002837501b2009c1ea4009822e2f6413c4003800a000c03680168007000c00a830b0019000e0028011013a002c004801914920c640018127002202740a1801d05da281a00ec0150006049c116818280330014004800b0032005400181270022027402980c1017a017c0098143003a007c0108a03047a060a010c01118720334161401f8006049c0a18011013a099c00f8a05034a00ea00fc003024e004404e81051426076c0a0401d932e099c1ab40098032000c09380a9176e002400e805f002614e40728143003e030405e802103ae26c408289a48043000c093804b0285007e0018127003a050c5db80090026039402f853900320cfc13383530176012c06e401d802a0036074800d003900660028017801600540018011018603a40c2836d0026017c04e807f019604b200ac00d002a005c01180110606006200bc01700050076001832900210056001801106be12ac1944003802a09b400a83e3092e000c008809d003a046409a825b0b5e172407d823f01f1007600a807909fa000c00883cd03ae08f404082af02922efc16a81690a720702001c3e3000a158c00a801d0486000c11e8730803b125c0088303002a090c00cc07909fa00440c2805f06da028c0334015802a050c002800f0ac615c40088303013a0f341278019112e11342d78587003a)) (q (ReplayFast.packedGroup 4 0x1401c840f08420c5c00583df07c6054400040058006002c177801d0012001c03c82e5018d000e0018101000a0ddc00582ef003a003c1338185001a004c00582ef003a001c1368a8f016a02ec50481df13590036002801d06ee002c1778007001a004c4b0400f800a0ddc00582ef003a0024003826d001a042c0c2804904160042005c00d0016007400a82650041002e0058383003a003400a800b04ce00241bf80790162003c21c400b8006001400a8009001a005c07f8019025204040058377130e2db405e89dc8033005c00a801d00120034133820b0749005e00a8007001a007409180aa802b000c00a8101076e10a400180150706040200ac00500060074003826d002e023c5ec8093001201240068377002a099c0d48019067e044406c84b7021d003e0078003003a090c00d4013845a004a00bc017000e023200bc003003a040400b8265002b0014001801d000e09b4006809901b2005200bc01d04da012a004c35b002e0edc00e800904ce0b7c0028003003a09b4177800b003e0c2c049837913b9007e0018005000e0074136837505860c2c01c809306f20a842204009803a08a4002801d04da003400f82ef004217ac0058008804300140058116803f001400e800704da003419a810b00162efc161814106ea277405d89868033) (ReplayFast.packedGroup 0 0x3000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17490 : (runProg 6 (evenMask 217) (s17490,get4 s17490 0) p17490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h79 h80 h84 h94 h100 h103 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s17490 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5475,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1380,Z7039,Z1380,Z1380⟩,(R u113 Z2516 113),Z3651⟩,⟨⟨Z247,Z5641,Z247,Z247⟩,⟨(R u100 Z1752 100),Z7207,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2764,(R Z4206 u79 79)⟩,⟨⟨(R Z562 u76 76),Z5812,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u8 Z2039 8),Z7498,(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R Z3020 u63 63),(R Z5067 u79 79)⟩,⟨⟨(R u84 Z1032 84),Z6822,(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z2274,Z3320,(R Z5228 u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5503,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u12 Z1429 12),Z7064,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u113 Z2556 113),Z3735⟩,⟨⟨Z320,(R Z5680 u103 103),Z320,Z320⟩,⟨(R u100 Z1856 100),Z7272,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u127 Z2822 127),Z4362⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5847,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z2138,Z7518,Z2138,Z2138⟩,(R u64 Z3057 64),Z5102⟩,⟨⟨Z1133,Z6901,Z1133,Z1133⟩,(R u109 Z2318 109),Z3454,(R Z5256 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5559 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 (R u93 Z1529 93) 94),Z7111,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,(R u113 Z2613 113),Z3800⟩,⟨⟨(R u8 Z372 8),Z5722,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u109 Z1917 109),Z7334,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u64 Z2860 64),Z4506⟩,⟨⟨(R u80 Z819 80),Z6715,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z2185,Z7544,Z2185,Z2185⟩,Z3094,Z5144⟩,⟨⟨(R (R Z1195 u85 85) u95 95),Z6949,(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,(R u109 Z2361 109),Z3506,(R (R Z5288 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5605,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1627 u16 16) u30 30),Z7159,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,(R u100 (R u84 Z2673 84) 100),Z3878⟩,⟨⟨Z503,Z5745,Z503,Z503⟩,⟨Z1972,Z7371,Z1972,Z1972⟩,Z2965,(R Z4644 u103 103)⟩,⟨⟨Z936,Z6757,Z936,Z936⟩,⟨Z2233,Z7660,Z2233,Z2233⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z5179⟩,⟨⟨(R u84 Z1245 84),Z6987,(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u80 Z2476 80),Z3589,Z5424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5479,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1396,Z7046,Z1396,Z1396⟩,Z2522,Z3680⟩,⟨⟨Z267,Z5647,Z267,Z267⟩,⟨(R Z1788 u36 36),Z7224,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2774,(R Z4230 u79 79)⟩,⟨⟨(R u12 Z569 12),(R Z5821 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z2051 u36 36),Z7503,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u127 Z3030 127),Z5088⟩,⟨⟨(R u84 Z1036 84),Z6834,(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R u100 Z2285 100),Z3337,(R Z5233 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1444 84),Z7085,(R u84 Z1444 84),(R u84 Z1444 84)⟩,Z2575,Z3741⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z5685 u103 103),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u100 Z1860 100),Z7290,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2840,(R Z4390 u103 103)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5858,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2154,Z7523,Z2154,Z2154⟩,(R u64 Z3063 64),Z5118⟩,⟨⟨Z1137,Z6907,Z1137,Z1137⟩,(R u45 Z2332 45),Z3460,(R Z5262 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5564 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z7120,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u113 Z2617 113),Z3830⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5728 u103 103),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1928,Z7338,Z1928,Z1928⟩,(R Z2887 u128 128),Z4534⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z6724,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨Z2191,Z7567,Z2191,Z2191⟩,Z3102,Z5158⟩,⟨⟨(R u8 Z1204 8),Z6954,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u45 Z2393 45),Z3540,(R Z5293 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5621,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7177,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2713 113),Z3889⟩,⟨⟨(R Z509 u76 76),(R Z5789 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1978,Z7383,Z1978,Z1978⟩,Z2984,Z4686⟩,⟨⟨(R u84 Z967 84),Z6767,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z2239,Z7689,Z2239,Z2239⟩,(R u64 Z3278 64),Z5188⟩,⟨⟨Z1307,Z7003,Z1307,Z1307⟩,(R u49 Z2491 49),Z3615,Z5439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5486 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1410 u89 89),Z7056,(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u49 Z2526 49),Z3691⟩,⟨⟨(R Z296 u72 72),Z5657,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u100 Z1846 100),Z7235,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2783,(R Z4246 u79 79)⟩,⟨⟨(R u12 Z579 12),(R Z5832 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z2080 u72 72) u103 103),Z7509,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u127 Z3037 127),Z5093⟩,⟨⟨(R u84 Z1041 84),Z6870,(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u45 Z2302 45),Z3393,(R Z5244 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5529,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1454 84),Z7089,(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u49 Z2579 49),Z3763⟩,⟨⟨(R u8 Z356 8),Z5698,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u100 Z1865 100),Z7310,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u64 Z2849 64),Z4414⟩,⟨⟨(R u80 Z708 80),Z5866,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z2172,Z7532,Z2172,Z2172⟩,(R u64 Z3069 64),Z5125⟩,⟨⟨Z1153,Z6920,Z1153,Z1153⟩,(R u45 Z2337 45),Z3465,(R (R Z5277 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1554 29),Z7137,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2653 u20 20) u36 36),Z3857⟩,⟨⟨(R u65 Z447 65),Z5734,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1943,Z7344,Z1943,Z1943⟩,Z2893,(R Z4592 u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6737,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2209,Z7634,Z2209,Z2209⟩,Z3158,Z5163⟩,⟨⟨(R u8 Z1217 8),Z6975,(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u127 (R u109 Z2411 109) 127),Z3547,(R Z5299 u79 79)⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R Z5630 u103 103),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7182,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2748,Z4146⟩,⟨⟨(R u12 Z515 12),Z5798,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1995,Z7490,Z1995,Z1995⟩,Z2993,Z4722⟩,⟨⟨(R u84 Z1021 84),Z6772,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u12 Z2246 12),Z7718,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u64 Z3282 64),(R Z5213 u79 79)⟩,⟨⟨(R u94 Z1345 94),Z7016,(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u113 Z2507 113),Z3620,Z5451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5495,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u12 Z1419 12),Z7060,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2551 113),Z3716⟩,⟨⟨(R u8 Z303 8),Z5673,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u100 Z1852 100),Z7245,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2791,Z4334⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5840,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u109 Z2115 109),Z7514,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 Z3044 127),Z5097⟩,⟨⟨Z1108,Z6890,Z1108,Z1108⟩,(R u45 Z2312 45),Z3434,(R (R Z5250 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5536,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1474 29),Z7099,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2590 49),Z3794⟩,⟨⟨(R u8 Z363 8),(R Z5717 u103 103),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u100 Z1869 100),Z7314,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u64 Z2855 64),Z4462⟩,⟨⟨(R Z745 u16 16),Z6369,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z2181,Z7540,Z2181,Z2181⟩,Z3080,Z5135⟩,⟨⟨Z1167,Z6926,Z1167,Z1167⟩,(R u109 Z2357 109),Z3496,(R Z5282 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5595,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1565 29),Z7152,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u84 Z2667 84),Z3874⟩,⟨⟨(R u12 Z472 12),Z5740,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1960,Z7355,Z1960,Z1960⟩,Z2946,(R Z4630 u103 103)⟩,⟨⟨(R Z907 u20 20),Z6748,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2223,Z7644,Z2223,Z2223⟩,(R (R Z3205 u125 125) u128 128),(R Z5170 u103 103)⟩,⟨⟨(R u84 Z1234 84),Z6982,(R u84 Z1234 84),(R u84 Z1234 84)⟩,(R Z2457 u16 16),Z3572,(R Z5308 u79 79)⟩⟩,⟨⟨⟨Z218,Z5635,Z218,Z218⟩,⟨(R Z1735 u36 36),Z7203,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2758,Z4178⟩,⟨⟨Z531,Z5804,Z531,Z531⟩,⟨Z2001,Z7494,Z2001,Z2001⟩,Z2997,(R Z5061 u79 79)⟩,⟨⟨(R u84 Z1025 84),Z6776,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R Z2263 u36 36),(R u64 (R Z3288 u63 63) 64),(R Z5219 u79 79)⟩,⟨⟨(R u94 Z1352 94),Z7023,(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u113 Z2511 113),Z3641,Z5460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5476,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1381,Z7041,Z1381,Z1381⟩,(R u113 Z2517 113),Z3675⟩,⟨⟨(R u8 Z261 8),Z5643,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1763,Z7208,Z1763,Z1763⟩,Z2771,(R Z4210 u79 79)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z5814,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u8 Z2040 8),Z7499,(R u8 Z2040 8),(R u8 Z2040 8)⟩,(R Z3021 u63 63),(R Z5069 u79 79)⟩,⟨⟨(R u84 Z1033 84),Z6826,(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R u100 Z2279 100),Z3328,(R Z5229 u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5504,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u12 Z1432 12),Z7082,(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u113 Z2557 113),Z3737⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5681 u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u100 Z1857 100),Z7275,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u127 Z2828 127),Z4370⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5848,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z2145,Z7519,Z2145,Z2145⟩,Z3060,Z5109⟩,⟨⟨Z1134,Z6903,Z1134,Z1134⟩,(R u109 Z2319 109),Z3455,(R Z5259 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5560 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z7113,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u113 Z2614 113),Z3808⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5723,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1920 u103 103),Z7335,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2867,Z4518⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z6719,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨Z2186,Z7546,Z2186,Z2186⟩,(R Z3099 u128 128),Z5145⟩,⟨⟨(R (R Z1196 u85 85) u95 95),Z6950,(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,(R u109 Z2363 109),Z3531,(R (R Z5289 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5606,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 (R u80 Z1644 80) 94),Z7160,(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,(R u100 (R u84 Z2674 84) 100),Z3879⟩,⟨⟨(R Z506 u76 76),Z5747,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1973,Z7377,Z1973,Z1973⟩,Z2975,Z4660⟩,⟨⟨(R Z958 u20 20),Z6759,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z2235,Z7664,Z2235,Z2235⟩,(R u64 Z3275 64),Z5180⟩,⟨⟨(R Z1251 u72 72),Z6993,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u80 Z2479 80),Z3595,Z5427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5482 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1406,Z7050,Z1406,Z1406⟩,(R u49 Z2523 49),Z3684⟩,⟨⟨Z293,Z5648,Z293,Z293⟩,⟨(R Z1789 u36 36),Z7227,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2776,(R Z4234 u79 79)⟩,⟨⟨(R u12 Z573 12),(R Z5824 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u100 Z2067 100),Z7504,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u127 Z3031 127),Z5089⟩,⟨⟨(R u84 Z1037 84),Z6856,(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R Z2291 u76 76),Z3339,(R Z5236 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5523,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1448 84),Z7086,(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u49 Z2576 49),Z3756⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5689,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u100 Z1862 100),Z7307,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u64 Z2842 64),Z4398⟩,⟨⟨(R Z693 u16 16),Z5860,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2156,Z7524,Z2156,Z2156⟩,(R u64 Z3064 64),Z5120⟩,⟨⟨Z1140,Z6909,Z1140,Z1140⟩,(R u45 Z2334 45),Z3462,(R Z5264 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5569,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z7121,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,Z2628,Z3850⟩,⟨⟨Z406,(R Z5729 u103 103),Z406,Z406⟩,⟨Z1936,Z7339,Z1936,Z1936⟩,(R Z2890 u128 128),Z4538⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6728,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z2197,Z7570,Z2197,Z2197⟩,(R Z3103 u128 128),Z5159⟩,⟨⟨(R u8 Z1209 8),Z6956,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u45 Z2395 45),Z3542,(R Z5294 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5623,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7178,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2719 113),Z3890⟩,⟨⟨Z510,(R Z5790 u103 103),Z510,Z510⟩,⟨Z1982,Z7384,Z1982,Z1982⟩,Z2986,Z4710⟩,⟨⟨(R u84 Z971 84),Z6768,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2240,Z7692,Z2240,Z2240⟩,(R u64 Z3279 64),Z5190⟩,⟨⟨Z1321,Z7009,Z1321,Z1321⟩,(R u49 Z2492 49),Z3616,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1413,Z7057,Z1413,Z1413⟩,(R u49 Z2530 49),Z3708⟩,⟨⟨(R Z297 u72 72),Z5659,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u100 Z1848 100),Z7240,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2784,Z4314⟩,⟨⟨(R u12 Z580 12),(R Z5833 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z2083,Z7510,Z2083,Z2083⟩,(R u127 Z3038 127),(R Z5094 u103 103)⟩,⟨⟨(R u29 Z1044 29),Z6874,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2303 45),Z3395,(R Z5245 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5530,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1457 84),Z7091,(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u49 Z2587 49),Z3767⟩,⟨⟨(R u8 Z357 8),Z5702,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u100 Z1866 100),Z7311,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u64 Z2851 64),Z4422⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z5869,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,⟨Z2176,Z7533,Z2176,Z2176⟩,(R u64 Z3070 64),Z5129⟩,⟨⟨Z1154,Z6921,Z1154,Z1154⟩,(R u45 Z2338 45),Z3488,(R Z5278 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5584,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1555 29),Z7145,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2654 u20 20) u36 36),Z3861⟩,⟨⟨Z459,Z5735,Z459,Z459⟩,⟨Z1946,Z7345,Z1946,Z1946⟩,(R u49 Z2895 49),Z4608⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6740,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2212,Z7635,Z2212,Z2212⟩,(R u64 Z3169 64),(R Z5166 u103 103)⟩,⟨⟨(R u8 Z1221 8),Z6976,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u127 (R u109 Z2420 109) 127),Z3564,(R Z5300 u79 79)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5632,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7183,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2749,Z4154⟩,⟨⟨(R u12 Z518 12),Z5799,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1996,Z7491,Z1996,Z1996⟩,Z2994,(R Z5058 u79 79)⟩,⟨⟨(R u84 Z1022 84),Z6773,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u12 Z2249 12),Z7748,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u64 Z3283 64),(R Z5215 u79 79)⟩,⟨⟨(R u94 Z1346 94),Z7017,(R u94 Z1346 94),(R u94 Z1346 94)⟩,(R u113 Z2508 113),Z3632,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u12 Z1423 12),Z7061,(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u113 Z2553 113),Z3719⟩,⟨⟨(R u8 Z308 8),Z5674,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u100 Z1853 100),Z7251,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2797,Z4350⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5841,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u109 Z2116 109),Z7515,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3049,Z5098⟩,⟨⟨Z1111,Z6893,Z1111,Z1111⟩,(R u109 Z2313 109),Z3437,(R Z5251 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5538,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u29 Z1483 29) u30 30),Z7101,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u49 Z2591 49),Z3795⟩,⟨⟨(R u8 Z365 8),Z5718,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u100 Z1870 100),Z7318,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u64 Z2857 64),Z4470⟩,⟨⟨(R Z746 u16 16),Z6371,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2182,Z7541,Z2182,Z2182⟩,Z3082,Z5136⟩,⟨⟨Z1172,Z6927,Z1172,Z1172⟩,(R u109 Z2358 109),Z3498,(R Z5283 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5596,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1567 29),Z7153,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u84 Z2669 84),Z3875⟩,⟨⟨(R u12 Z475 12),Z5741,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1962,Z7356,Z1962,Z1962⟩,Z2958,(R Z4636 u103 103)⟩,⟨⟨(R u84 Z920 84),Z6752,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z2224,Z7652,Z2224,Z2224⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z5174⟩,⟨⟨(R u84 Z1238 84),Z6984,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u80 Z2468 80),Z3575,(R Z5310 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5636,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1736 u36 36),Z7204,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2760,Z4184⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5805,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z2030,Z7495,Z2030,Z2030⟩,Z2998,(R Z5064 u79 79)⟩,⟨⟨(R u84 Z1026 84),Z6798,(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z2269,(R u64 (R Z3289 u63 63) 64),(R Z5220 u79 79)⟩,⟨⟨Z1360,Z7027,Z1360,Z1360⟩,(R u113 Z2512 113),Z3642,Z5461⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5477,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1383,Z7042,Z1383,Z1383⟩,(R u113 Z2519 113),Z3677⟩,⟨⟨(R u8 Z262 8),Z5644,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1765,Z7209,Z1765,Z1765⟩,Z2772,(R (R Z4222 u79 79) u103 103)⟩,⟨⟨(R u12 Z567 12),(R Z5819 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u8 Z2045 8),Z7501,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z3023,(R Z5070 u79 79)⟩,⟨⟨(R u84 Z1034 84),Z6831,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2280,Z3333,(R Z5231 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1435 u20 20),Z7083,(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u113 Z2558 113),Z3738⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z5683 u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u100 Z1858 100),Z7278,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u127 Z2831 127),Z4374⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5850,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z2150,Z7520,Z2150,Z2150⟩,Z3061,Z5111⟩,⟨⟨(R u94 Z1135 94),Z6905,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u109 Z2322 109),Z3456,(R (R Z5260 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5562 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z7114,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u113 Z2615 113),Z3811⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5725 u103 103),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1924,Z7336,Z1924,Z1924⟩,Z2869,(R Z4522 u103 103)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z6720,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨Z2188,Z7547,Z2188,Z2188⟩,(R Z3100 u128 128),Z5146⟩,⟨⟨Z1201,Z6951,Z1201,Z1201⟩,(R u109 Z2364 109),Z3533,(R (R Z5290 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u80 Z1646 80) 94),Z7163,(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,Z2705,Z3881⟩,⟨⟨(R Z507 u76 76),Z5748,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1974,Z7378,Z1974,Z1974⟩,Z2978,Z4668⟩,⟨⟨(R Z959 u20 20),Z6765,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2236,Z7671,Z2236,Z2236⟩,(R u64 Z3276 64),Z5181⟩,⟨⟨(R u29 Z1255 29),Z6996,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2482 u128 128),Z3613,Z5434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5484 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1407 u89 89) u95 95),Z7054,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u49 Z2524 49),Z3686⟩,⟨⟨(R Z294 u72 72),Z5650,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1817 u103 103),Z7230,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2781,(R Z4238 u79 79)⟩,⟨⟨(R u12 Z574 12),(R Z5825 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z2070,Z7505,Z2070,Z2070⟩,(R u127 Z3032 127),Z5090⟩,⟨⟨(R u84 Z1039 84),Z6860,(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u45 Z2298 45),Z3341,(R Z5240 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5526,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1450 84),Z7087,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u49 Z2577 49),Z3758⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5690,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u100 Z1863 100),Z7308,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u64 Z2845 64),Z4402⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5863,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2158,Z7525,Z2158,Z2158⟩,(R u64 Z3065 64),Z5123⟩,⟨⟨Z1148,Z6910,Z1148,Z1148⟩,(R u45 Z2335 45),Z3463,(R Z5265 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5573,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z7122,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R (R Z2651 u20 20) u36 36),Z3854⟩,⟨⟨(R u65 Z434 65),(R Z5730 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1937,Z7341,Z1937,Z1937⟩,(R Z2891 u128 128),Z4542⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6731,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2198,Z7578,Z2198,Z2198⟩,(R Z3104 u128 128),Z5161⟩,⟨⟨(R u8 Z1211 8),Z6971,(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u45 Z2397 45),Z3543,(R Z5295 u79 79)⟩⟩,⟨⟨⟨Z141,(R Z5628 u103 103),Z141,Z141⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7180,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2731 u85 85) u125 125),(R Z4124 u79 79)⟩,⟨⟨(R Z511 u76 76),(R Z5793 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1984,Z7385,Z1984,Z1984⟩,Z2988,Z4714⟩,⟨⟨Z988,Z6769,Z988,Z988⟩,⟨Z2242,Z7705,Z2242,Z2242⟩,(R u64 Z3280 64),(R Z5208 u79 79)⟩,⟨⟨(R Z1329 u30 30),Z7011,(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u49 Z2505 49),Z3617,Z5443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5490,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1414,Z7058,Z1414,Z1414⟩,(R u49 Z2532 49),Z3710⟩,⟨⟨(R Z299 u72 72),Z5660,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u100 Z1850 100),Z7241,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2786,Z4318⟩,⟨⟨(R u12 Z581 12),(R Z5835 u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u45 Z2084 45),Z7512,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3042 127),Z5095⟩,⟨⟨Z1095,Z6887,Z1095,Z1095⟩,(R u45 Z2304 45),Z3432,(R Z5247 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5534 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1462 u76 76),Z7092,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u49 Z2588 49),Z3773⟩,⟨⟨(R u8 Z359 8),Z5703,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u100 Z1867 100),Z7312,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2852,Z4426⟩,⟨⟨(R u80 Z710 80),Z6113,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z2177,Z7534,Z2177,Z2177⟩,(R u64 Z3071 64),Z5132⟩,⟨⟨Z1155,Z6924,Z1155,Z1155⟩,(R u45 Z2339 45),Z3489,(R Z5279 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5587,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1556 29),Z7147,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u84 Z2661 84),Z3866⟩,⟨⟨(R u12 Z463 12),Z5736,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1948,Z7346,Z1948,Z1948⟩,(R u113 Z2921 113),Z4612⟩,⟨⟨Z883,Z6741,Z883,Z883⟩,⟨Z2213,Z7636,Z2213,Z2213⟩,(R u64 Z3170 64),(R Z5168 u103 103)⟩,⟨⟨(R Z1223 u20 20),Z6977,(R Z1223 u20 20),(R Z1223 u20 20)⟩,Z2435,Z3566,(R Z5301 u79 79)⟩⟩,⟨⟨⟨Z194,Z5633,Z194,Z194⟩,⟨Z1712,Z7185,Z1712,Z1712⟩,Z2750,(R Z4160 u103 103)⟩,⟨⟨(R u12 Z519 12),Z5800,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1999,Z7492,Z1999,Z1999⟩,Z2995,(R Z5059 u79 79)⟩,⟨⟨(R u84 Z1023 84),Z6774,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u12 Z2252 12),(R u64 Z3284 64),(R Z5216 u79 79)⟩,⟨⟨Z1347,Z7019,Z1347,Z1347⟩,(R u113 Z2509 113),Z3633,Z5457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5497,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u12 Z1425 12),Z7062,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u113 Z2554 113),Z3729⟩,⟨⟨(R u8 Z309 8),Z5676,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u100 Z1854 100),Z7265,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z2815 127),Z4354⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5844,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z2133,Z7516,Z2133,Z2133⟩,Z3052,Z5099⟩,⟨⟨Z1114,Z6894,Z1114,Z1114⟩,(R u109 Z2314 109),Z3451,(R Z5254 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5539,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z7107,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u113 Z2603 113),Z3797⟩,⟨⟨(R u8 Z366 8),Z5719,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1871,Z7332,Z1871,Z1871⟩,(R u64 Z2858 64),(R Z4482 u103 103)⟩,⟨⟨(R Z747 u16 16),Z6713,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2183,Z7542,Z2183,Z2183⟩,Z3087,Z5139⟩,⟨⟨Z1181,Z6946,Z1181,Z1181⟩,(R u109 Z2359 109),Z3500,(R (R Z5285 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5601,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1606,Z7155,Z1606,Z1606⟩,(R u100 Z2671 100),Z3876⟩,⟨⟨Z478,Z5743,Z478,Z478⟩,⟨Z1967,Z7363,Z1967,Z1967⟩,Z2959,(R Z4638 u103 103)⟩,⟨⟨(R u84 Z922 84),Z6753,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z2225,Z7653,Z2225,Z2225⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z5175⟩,⟨⟨(R u84 Z1240 84),Z6985,(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u80 Z2470 80),Z3578,Z5420⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5639,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u100 Z1749 100),Z7205,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2762,(R Z4198 u79 79)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5807,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z2033,Z7496,Z2033,Z2033⟩,Z2999,(R (R Z5065 u79 79) u103 103)⟩,⟨⟨(R u84 Z1027 84),Z6818,(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u100 Z2270 100),Z3317,(R Z5223 u79 79)⟩,⟨⟨Z1368,Z7028,Z1368,Z1368⟩,(R u113 Z2514 113),Z3644,(R Z5473 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5478,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1394,Z7045,Z1394,Z1394⟩,(R u113 Z2521 113),Z3679⟩,⟨⟨(R u8 Z263 8),Z5645,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1786 u36 36),Z7213,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2773,(R Z4226 u79 79)⟩,⟨⟨(R u12 Z568 12),(R Z5820 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u8 Z2046 8),Z7502,(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u127 Z3026 127),(R Z5071 u79 79)⟩,⟨⟨(R u84 Z1035 84),Z6832,(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u100 Z2282 100),Z3335,(R Z5232 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5518,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1441 84),Z7084,(R u84 Z1441 84),(R u84 Z1441 84)⟩,Z2574,Z3739⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5684 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u100 Z1859 100),Z7284,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2836 u103 103),Z4378⟩,⟨⟨Z671,Z5857,Z671,Z671⟩,⟨Z2151,Z7522,Z2151,Z2151⟩,Z3062,Z5112⟩,⟨⟨(R u94 Z1136 94),Z6906,(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3458,(R Z5261 u79 79)⟩⟩,⟨⟨⟨Z88,(R Z5563 u103 103),Z88,Z88⟩,⟨(R u94 (R u93 Z1532 93) 94),Z7115,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u113 Z2616 113),Z3823⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5726 u103 103),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1925,Z7337,Z1925,Z1925⟩,Z2870,Z4530⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z6723,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨Z2189,Z7555,Z2189,Z2189⟩,(R Z3101 u128 128),(R Z5157 u103 103)⟩,⟨⟨Z1203,Z6952,Z1203,Z1203⟩,(R u45 Z2386 45),Z3536,(R Z5292 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u80 Z1649 80),Z7176,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2708 113),Z3888⟩,⟨⟨(R Z508 u76 76),Z5750,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1976,Z7380,Z1976,Z1976⟩,Z2983,Z4678⟩,⟨⟨(R Z960 u20 20),Z6766,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2237,Z7679,Z2237,Z2237⟩,(R u64 Z3277 64),Z5187⟩,⟨⟨(R u29 Z1267 29),Z7001,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u49 Z2490 49),Z3614,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5485 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1408 u89 89) u95 95),Z7055,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u49 Z2525 49),Z3688⟩,⟨⟨(R Z295 u72 72),(R Z5655 u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u100 Z1845 100),Z7231,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2782,(R Z4242 u79 79)⟩,⟨⟨(R u12 Z575 12),(R Z5826 u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u100 Z2073 100),Z7506,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3035,Z5091⟩,⟨⟨(R u84 Z1040 84),Z6869,(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u45 Z2299 45),Z3366,(R Z5243 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1452,Z7088,Z1452,Z1452⟩,(R u49 Z2578 49),Z3759⟩,⟨⟨(R u8 Z354 8),Z5694,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u100 Z1864 100),Z7309,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2847,Z4410⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5864,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2159,Z7531,Z2159,Z2159⟩,Z3066,Z5124⟩,⟨⟨Z1149,Z6912,Z1149,Z1149⟩,(R u45 Z2336 45),Z3464,(R Z5266 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5574,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 (R u93 Z1536 93) 94),Z7125,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R (R Z2652 u20 20) u36 36),Z3856⟩,⟨⟨(R u65 Z441 65),Z5732,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1940,Z7343,Z1940,Z1940⟩,(R Z2892 u128 128),Z4546⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6736,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2199,Z7633,Z2199,Z2199⟩,(R u45 (R u29 Z3115 29) 45),Z5162⟩,⟨⟨(R u8 Z1215 8),Z6974,(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u109 Z2409 109),Z3545,(R Z5296 u79 79)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z5629 u103 103),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7181,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2734,Z4130⟩,⟨⟨Z512,(R Z5794 u103 103),Z512,Z512⟩,⟨Z1987,Z7489,Z1987,Z1987⟩,Z2989,Z4716⟩,⟨⟨(R u84 Z1020 84),Z6771,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2245,Z7707,Z2245,Z2245⟩,(R u64 Z3281 64),(R Z5211 u79 79)⟩,⟨⟨(R Z1330 u30 30),Z7013,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u113 Z2506 113),Z3618,Z5450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5492,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u12 Z1416 12),Z7059,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2550 113),Z3715⟩,⟨⟨Z300,Z5661,Z300,Z300⟩,⟨(R u100 Z1851 100),Z7243,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2787,Z4326⟩,⟨⟨(R u12 Z585 12),Z5839,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u109 Z2110 109),Z7513,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 Z3043 127),Z5096⟩,⟨⟨Z1107,Z6889,Z1107,Z1107⟩,(R u45 Z2306 45),Z3433,(R Z5249 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5535,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1473 29),Z7093,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2589 49),Z3793⟩,⟨⟨(R u8 Z360 8),Z5705,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u100 Z1868 100),Z7313,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u64 Z2854 64),Z4454⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z6115,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨Z2178,Z7539,Z2178,Z2178⟩,Z3072,Z5134⟩,⟨⟨Z1160,Z6925,Z1160,Z1160⟩,(R u109 Z2356 109),Z3495,(R Z5281 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5594,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1564 29),Z7149,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u100 Z2666 100),Z3868⟩,⟨⟨(R u12 Z471 12),Z5739,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1954,Z7348,Z1954,Z1954⟩,(R u113 Z2933 113),Z4616⟩,⟨⟨(R Z906 u20 20),Z6745,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2214,Z7638,Z2214,Z2214⟩,(R Z3183 u30 30),(R Z5169 u103 103)⟩,⟨⟨(R u84 Z1232 84),Z6979,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u64 Z2452 64),Z3569,(R Z5307 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5634,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1733 u36 36),Z7202,(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2754,Z4176⟩,⟨⟨(R u12 Z522 12),Z5803,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z2000,Z7493,Z2000,Z2000⟩,Z2996,(R Z5060 u79 79)⟩,⟨⟨(R u84 Z1024 84),Z6775,(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u12 Z2258 12),(R u64 (R Z3285 u63 63) 64),(R Z5218 u79 79)⟩,⟨⟨Z1349,Z7022,Z1349,Z1349⟩,(R u113 Z2510 113),Z3639,Z5458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5499,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1426,Z7063,Z1426,Z1426⟩,(R u113 Z2555 113),Z3733⟩,⟨⟨(R u8 Z310 8),Z5678,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u100 Z1855 100),Z7269,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u127 Z2818 127),Z4358⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5845,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z2136,Z7517,Z2136,Z2136⟩,Z3056,Z5100⟩,⟨⟨(R Z1119 u30 30),Z6898,(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R u109 Z2315 109),Z3452,(R Z5255 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5553,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z7110,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u113 Z2612 113),Z3799⟩,⟨⟨(R u8 Z369 8),Z5721,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u45 Z1873 45),Z7333,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2859,Z4490⟩,⟨⟨(R Z748 u16 16),Z6714,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2184,Z7543,Z2184,Z2184⟩,Z3088,(R Z5140 u103 103)⟩,⟨⟨Z1184,Z6948,Z1184,Z1184⟩,(R u109 Z2360 109),Z3505,(R (R Z5286 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5604,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u64 Z1624 64),Z7158,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u84 Z2672 84),Z3877⟩,⟨⟨Z492,Z5744,Z492,Z492⟩,⟨Z1969,Z7370,Z1969,Z1969⟩,Z2962,(R Z4642 u103 103)⟩,⟨⟨Z934,Z6756,Z934,Z934⟩,⟨Z2230,Z7658,Z2230,Z2230⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z5176⟩,⟨⟨Z1242,Z6986,Z1242,Z1242⟩,(R u80 Z2474 80),Z3585,Z5422⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5640,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u100 Z1750 100),Z7206,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2763,(R Z4202 u79 79)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z5811,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u8 Z2034 8),Z7497,(R u8 Z2034 8),(R u8 Z2034 8)⟩,Z3009,(R Z5066 u79 79)⟩,⟨⟨(R u84 Z1029 84),Z6821,(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u100 Z2273 100),Z3319,(R Z5224 u79 79)⟩,⟨⟨Z1369,Z7037,Z1369,Z1369⟩,(R u113 Z2515 113),Z3649,Z5474⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17490 ok17490)
