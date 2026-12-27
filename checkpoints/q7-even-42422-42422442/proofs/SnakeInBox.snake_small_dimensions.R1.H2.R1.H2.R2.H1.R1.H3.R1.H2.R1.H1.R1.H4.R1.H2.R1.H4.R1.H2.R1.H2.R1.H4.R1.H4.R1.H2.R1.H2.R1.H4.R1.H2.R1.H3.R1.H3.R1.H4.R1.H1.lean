import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s31988 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 1117004869317623884) (lf 128104447385737) (lf 128104447385737)) (node (lf 1958097) (lf 138005084799064) (lf 1958097) (lf 1958097)) (node (lf 1648386740300103782) (lf 8781713156148537688168) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 2885804043) (lf 1409187) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460773) (lf 139651399532616) (lf 134702859460773) (lf 134702859460773)) (node (lf 16577650899) (lf 140746615881736) (lf 16577650899) (lf 16577650899)) (lf 69827109511223)) (node (node (lf 99516339626131) (lf 1144052852273938499) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056347) (lf 738675560435449868) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 9076861015148939018260) (lf 8523620447) (lf 8523620447)) (lf 2056427)) (node (node (lf 8117414155484147122316) (lf 9150503881753393463326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745221) (lf 1130504672680280102) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 9002947957855609290808) (lf 16443547845) (lf 16443547845)) (lf 3490077))) (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 13691633740) (lf 130303739125901) (lf 130303739125901)) (node (lf 663629) (lf 1130537662727225452) (lf 663629) (lf 663629)) (lf 893033)) (node (node (lf 112711552966797) (lf 1116991674574110772) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669491) (lf 136354475212896) (lf 135802102669491) (lf 135802102669491)) (node (lf 103972048137830297584173128) (lf 1153022669072302092) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 140204310421719)) (node (node (lf 30238650327047) (lf 98966515908636) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341855) (lf 882790748645785614) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 9076861016248450646038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902529118)) (node (node (lf 319523) (lf 1135006073419169844) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 1130531062167699512) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958119) (lf 8560226106682844512324) (lf 1958119) (lf 1958119)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3342711) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260774) (lf 112162266251316) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 7674485120582419595272) (lf 14430134419) (lf 14430134419)) (lf 68727329300533)) (node (node (lf 783713206178758790) (lf 14362001475) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524279136309) (lf 9372062998708729348180) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827019) (lf 1153055654421626892) (lf 1827019) (lf 1827019)) (lf 66528440393785)) (node (node (lf 100615985488019) (lf 138548935098396) (lf 100615985488019) (lf 100615985488019)) (node (lf 97926681115943860034904130) (lf 1130511268542185492) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827427) (lf 1153035864822644772) (lf 827427) (lf 827427)) (lf 1157564759124410592)) (node (node (lf 99517145063557) (lf 1117002670025932872) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551710789) (lf 1130533261996294212) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129425576) (lf 1153056757691367492) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412501) (lf 112162400469046) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 8707691939896383438856) (lf 134704470204565) (lf 134704470204565)) (lf 136905641205941)) (node (node (lf 12013723795) (lf 954875276826345539) (lf 12013723795) (lf 12013723795)) (node (lf 1007677) (lf 1130517864806744072) (lf 1007677) (lf 1007677)) (node (lf 6241820701) (lf 1153052356020912142) (lf 6241820701) (lf 6241820701)) (lf 141303956299961)) (node (node (lf 1515657) (lf 11275583518) (lf 1515657) (lf 1515657)) (node (lf 1026932878649892996) (lf 140747891458070) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852597349) (lf 1153035864956862502) (lf 7852597349) (lf 7852597349)) (lf 3211529)) (node (node (lf 127005338443943) (lf 1135006073687605300) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724033677) (lf 1071971070926241872) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 1153052360450097232) (lf 8389501005) (lf 8389501005)) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 1144050656337707128) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663119) (lf 17181139032) (lf 1663119) (lf 1663119)) (node (lf 17114718439) (lf 1153055660595642472) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 136350985551939) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 136353133035596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650839) (lf 9076861008551869251592) (lf 16577650839) (lf 16577650839)) (lf 69826975031351)) (node (node (lf 14295474325) (lf 810742501396086812) (lf 14295474325) (lf 14295474325)) (node (lf 8389107765) (lf 137998105247756) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 7674593214670058078230) (lf 8523603999) (lf 8523603999)) (lf 14020088513050138345532)) (node (node (lf 10551960982613777399830) (lf 1409192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933703852041) (lf 137999850078246) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 1098979471933505592) (lf 1892455) (lf 1892455)) (lf 3440927))) (node (node (node (lf 1409392645) (lf 3244399) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 16644423800) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 794705) (lf 1130537662861443182) (lf 794705) (lf 794705)) (lf 7986913395)) (node (node (lf 918828892453707914) (lf 12214362166) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 100617327796375) (lf 139654620758136) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 936825694213242892) (lf 778333) (lf 778333)) (lf 140204310323383)) (node (node (lf 10256777044239291965458) (lf 9371756723147742019612) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819226783) (lf 1130531059349127182) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457315920) (lf 7674593222366639472676) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358953199)) (node (node (lf 1368227) (lf 1116992774421282870) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 1130538758749208632) (lf 1663051) (lf 1663051)) (node (lf 1892519) (lf 9076734940747651481668) (lf 1892519) (lf 1892519)) (lf 3326251))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959233624260750) (lf 136351522422836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 8781289765007005958152) (lf 64327403610181) (lf 64327403610181)) (lf 112434528969722038816768052)) (node (node (lf 122889) (lf 16643981379) (lf 122889) (lf 122889)) (node (lf 101717107974313) (lf 698136016694919176) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056403) (lf 1153022669206519822) (lf 2056403) (lf 2056403)) (lf 66528306077785)) (node (node (lf 118209782210711) (lf 9150503880653881835548) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681115943859833552900) (lf 1130531059751780372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1153049058962374692) (lf 1892581) (lf 1892581)) (lf 3162371)) (node (node (lf 125906229436549) (lf 1117009267095699540) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162573) (lf 1130538759554515012) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020815994978472) (lf 1098992666073038928) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342661))) (node (node (node (lf 1368199) (lf 10603749406) (lf 1368199) (lf 1368199)) (node (lf 64325255864341) (lf 136351656640566) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 8560172030501967134728) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139104664330421)) (node (node (lf 1220629) (lf 1135019264605519939) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 1130531058946473992) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 7674674278363839266836) (lf 15101305045) (lf 15101305045)) (lf 136905641238713)) (node (node (lf 1286299) (lf 11544018974) (lf 1286299) (lf 1286299)) (node (lf 1892553) (lf 1130511269615927332) (lf 1892553) (lf 1892553)) (node (lf 7315693637) (lf 9076861025044543668262) (lf 7315693637) (lf 7315693637)) (lf 3195157)) (node (node (lf 127005875364007) (lf 1135007173199233078) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629957) (lf 1107999867945271376) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 1062977062656868440) (lf 139104127590605) (lf 139104127590605)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 1342130965958639626) (lf 1116991675312308276) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1958031) (lf 1130533264412213352) (lf 1958031) (lf 1958031)) (node (lf 1144045712696983726) (lf 9076897092324469669996) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1946263563) (lf 1425571) (lf 1946263563) (lf 1946263563)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1153056753664835592) (lf 66526426882133) (lf 66526426882133)) (lf 136905775538391)) (node (node (lf 99516339626117) (lf 1116987276057837596) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091061) (lf 1071941932861472780) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 1153029266813255702) (lf 1827031) (lf 1827031)) (lf 141304224653501)) (node (node (lf 14966579351) (lf 1425576) (lf 14966579351) (lf 14966579351)) (node (lf 12101460473106039078920) (lf 1130537658029604902) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7986864231) (lf 9003056044246666379320) (lf 7986864231) (lf 7986864231)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 954873083842953288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 140754334679156) (lf 123709085556937) (lf 123709085556937)) (lf 16577880275)) (node (node (lf 2080497671) (lf 13423108168) (lf 2080497671) (lf 2080497671)) (node (lf 135801968320663) (lf 9372081006510169096264) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 9076734909961325903884) (lf 680011) (lf 680011)) (lf 9372063017957968363702)) (node (node (lf 12282159251) (lf 9150404801462079504412) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 1130534357884059662) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 7674728330355460833316) (lf 15101305041) (lf 15101305041)) (lf 9445881521099197104318)) (node (node (lf 1315079680977813508) (lf 14362673238) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1679563) (lf 1130517868833275972) (lf 1679563) (lf 1679563)) (node (lf 136904835915977) (lf 1107993268392230980) (lf 136904835915977) (lf 136904835915977)) (lf 3211577))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 8265042163909842763828) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 8707538817509052563464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641320629)) (node (node (lf 5435924489) (lf 17046986878) (lf 5435924489) (lf 5435924489)) (node (lf 136901614297257) (lf 738675560167014408) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956932425629850) (lf 8560226076996030562318) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13872496543863466164312)) (node (node (lf 10134659209) (lf 9150539909450900865052) (lf 10134659209) (lf 10134659209)) (node (lf 125908377215173) (lf 1130504671606538262) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 7674674288259443916838) (lf 1925351) (lf 1925351)) (lf 3293443)) (node (node (lf 8412526040113556504708) (lf 1425580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827885064449117683724) (lf 140754334285892) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 8781695128555888640080) (lf 16040960235) (lf 16040960235)) (lf 3244363))) (node (node (node (lf 13490004103) (lf 1116979577060089886) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337364) (lf 9150503894947532996662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587159) (lf 936823495189987336) (lf 48934106587159) (lf 48934106587159)) (lf 9298276040563618382004)) (node (node (lf 46731190509573) (lf 1144030862041055299) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564843) (lf 1130534357481406472) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 936830092259754004) (lf 14832804045) (lf 14832804045)) (lf 1121531563521933496)) (node (node (lf 1286173) (lf 109961766567966) (lf 1286173) (lf 1286173)) (node (lf 1892567) (lf 90170356072484) (lf 1892567) (lf 1892567)) (node (lf 6778560549) (lf 7674728341350577111096) (lf 6778560549) (lf 6778560549)) (lf 3227927)) (node (node (lf 101716168335525) (lf 14362706006) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132676) (lf 127553751547992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598604) (lf 140753058463832) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3178841)))) (node (node (node (node (lf 1204363) (lf 3228003) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 954863188238303286) (lf 11745452171) (lf 11745452171)) (node (lf 5436448841) (lf 140753058881640) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 1153056760912593012) (lf 7449944145) (lf 7449944145))) (node (node (lf 112711552835723) (lf 819754099167117364) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508503) (lf 123159664394326) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 1153011673955860492) (lf 53332287332425) (lf 53332287332425)) (lf 140204444672183)) (node (node (lf 7822230220957683957892) (lf 954858788983832604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1135011022027194524) (lf 1130485979371716622) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1826975) (lf 1153035863883120662) (lf 1826975) (lf 1826975)) (lf 9445872513900345000124)) (node (node (lf 1843359) (lf 12080971828) (lf 1843359) (lf 1843359)) (node (lf 15638077641) (lf 1130511270958104632) (lf 15638077641) (lf 15638077641)) (node (lf 16577798375) (lf 1153052358839484472) (lf 16577798375) (lf 16577798375)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3162487) (lf 11074084997) (lf 11074084997)) (node (lf 105015105872015) (lf 1144050656471924856) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 8707493781512778776584) (lf 14430150867) (lf 14430150867)) (lf 2007157)) (node (node (lf 96217938911367) (lf 13690830915) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 9371900864724097204300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 8707908114877520871436) (lf 1810635) (lf 1810635)) (lf 9372058511608756486326)) (node (node (lf 14429708439) (lf 116558702215196) (lf 14429708439) (lf 14429708439)) (node (lf 46734412161093) (lf 1130493676355878932) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 8707800041680603316260) (lf 843877) (lf 843877)) (lf 141304358969569)) (node (node (lf 10773348927598900822020) (lf 17047027838) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663115) (lf 138001863344196) (lf 1663115) (lf 1663115)) (node (lf 136904835899561) (lf 9076861041537218084932) (lf 136904835899561) (lf 136904835899561)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 8265096207105371308084) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 1153011673687425032) (lf 134704470319301) (lf 134704470319301)) (lf 139104933028069)) (node (node (lf 1543675923) (lf 1117002666804314179) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 1130504670667014152) (lf 16711622837) (lf 16711622837)) (node (lf 8389402717) (lf 140747018534926) (lf 8389402717) (lf 8389402717)) (lf 141303956300021)) (node (node (lf 12416376969) (lf 9371909845535072895004) (lf 12416376969) (lf 12416376969)) (node (lf 125907840311429) (lf 1130531059885998102) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 936839987864404006) (lf 1925283) (lf 1925283)) (lf 3449251)) (node (node (lf 1324114368157466630) (lf 918833291573428276) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871749) (lf 1044949473161969744) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 8781713142954398154832) (lf 1941613) (lf 1941613)) (lf 3457357))) (node (node (node (lf 13490266249) (lf 100066833752118) (lf 13490266249) (lf 13490266249)) (node (lf 101716973625493) (lf 117661166649416) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315822162) (lf 9076734907762302648328) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2023543)) (node (node (lf 10182981059645083369476) (lf 1135030259721961539) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466523) (lf 140747891343368) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 1153035863748902932) (lf 14832738461) (lf 14832738461)) (lf 1040507)) (node (node (lf 10478164998020038606860) (lf 123155906297886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1646665) (lf 1130534359360454692) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 936849883469054008) (lf 15638241445) (lf 15638241445)) (lf 3375389)) (node (node (lf 128105521160359) (lf 17047060606) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854107422429315212) (lf 130852286480472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 140753461166168) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 128105521160329) (lf 1135019267827138636) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712271) (lf 135250333057112) (lf 1712271) (lf 1712271)) (node (lf 17114718443) (lf 9003074085033454960744) (lf 17114718443) (lf 17114718443))) (node (node (lf 5033287691) (lf 1409091) (lf 5033287691) (lf 5033287691)) (node (lf 134702322458773) (lf 116561923440716) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134423) (lf 8707908112678497615880) (lf 14430134423) (lf 14430134423)) (lf 66528440148023)) (node (node (lf 117108525670547) (lf 86871887822876) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150015983770) (lf 882790748511567884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 1153055654958497812) (lf 6510338079) (lf 6510338079)) (lf 2072701)) (node (node (lf 1302559) (lf 9371909846634584522782) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 1130511269750145062) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 9076734934150581715000) (lf 16443547813) (lf 16443547813)) (lf 3522845))) (node (node (node (lf 1409359877) (lf 3260777) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 14228504660) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 1108015261108060268) (lf 6510223433) (lf 6510223433)) (lf 893009)) (node (node (lf 774704907278172292) (lf 1135006070465912884) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802505339063) (lf 138553498501216) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987498068) (lf 7674728317161321299980) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 140204310421687)) (node (node (lf 47830836371463) (lf 7822230220953321111580) (lf 47830836371463) (lf 47830836371463)) (node (lf 12819292335) (lf 936833944174329870) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 1153051257046138902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902529086)) (node (node (lf 352291) (lf 12215189558) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 1130533261190987832) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 8707800059272789360708) (lf 16040911015) (lf 16040911015)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 1071952929991475342) (lf 116560312827956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 639585919782993928) (lf 16309182611) (lf 16309182611)) (lf 68727329169461)) (node (node (lf 1006739465) (lf 15033720928) (lf 1006739465) (lf 1006739465)) (node (lf 1405189058262908980) (lf 9150593984532266614870) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 2056415) (lf 1153003977508569102) (lf 2056415) (lf 2056415)) (lf 66528440295513)) (node (node (lf 118208171532435) (lf 139648446742556) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926090784102505085681668) (lf 936833944576983060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 1062939679261392932) (lf 942183) (lf 942183)) (lf 141304291885280)) (node (node (lf 125906229469349) (lf 1135017068535447624) (lf 125906229469349) (lf 125906229469349)) (node (lf 42336231399437) (lf 1071964473856475204) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 1044949469739286608) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3195205))) (node (node (node (lf 1171591) (lf 10940022812) (lf 1171591) (lf 1171591)) (node (lf 33538930286613) (lf 116560447045686) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269653364932) (lf 1153022668803866632) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905641074869)) (node (node (lf 14161207443) (lf 963882476215304259) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558540946620442) (lf 85221278679048) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1153056754067488782) (lf 8389369933) (lf 8389369933)) (lf 136905775456441)) (node (node (lf 101165137297544) (lf 900812295054622750) (lf 101165137297544) (lf 101165137297544)) (node (lf 1026937276696404100) (lf 140754333909014) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047258181) (lf 1062940778773020710) (lf 7047258181) (lf 7047258181)) (lf 3293449)) (node (node (lf 100616656707719) (lf 1144013272942362676) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306960662733) (lf 1130534362313244752) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127639757) (lf 9076897076931306881104) (lf 139104127639757) (lf 139104127639757)) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 8560118005452542083208) (lf 1144052855360962684) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040681615) (lf 17180876888) (lf 16040681615) (lf 16040681615)) (node (lf 140203773452463) (lf 1153056760107286632) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11476787339) (lf 138550008840259) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 138552156323916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 1153051256106614792) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 113039213253971786519593014)) (node (node (lf 12147925125) (lf 819749700650844188) (lf 12147925125) (lf 12147925125)) (node (lf 8389107741) (lf 1044920335097200652) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 7674674279463350894614) (lf 15101321431) (lf 15101321431)) (lf 114852565098911132447113276)) (node (node (lf 10551960982613777399822) (lf 109962706878536) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874249) (lf 1130531060959739942) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1107986671322464312) (lf 7449944167) (lf 7449944167)) (lf 3473695))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 16912859260) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432137) (lf 1130538762373087342) (lf 14027432137) (lf 14027432137)) (lf 16577896691)) (node (node (lf 918828892453707908) (lf 900819991971561526) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968418983) (lf 139654889193596) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 8560226075896518934540) (lf 761939) (lf 761939)) (lf 140204310192311)) (node (node (lf 10256777044238822162438) (lf 100066027552796) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325167) (lf 1062934733740933134) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401323098192) (lf 1153012775078117412) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 9445881521099734106334)) (node (node (lf 1400995) (lf 13423149128) (lf 1400995) (lf 1400995)) (node (lf 7181279307) (lf 140749837656120) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 1153035866970128452) (lf 1908841) (lf 1908841)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1152999579059339272) (lf 48933972254741) (lf 48933972254741)) (lf 112434676557187076642734132)) (node (node (lf 5435940873) (lf 16912449571) (lf 5435940873) (lf 5435940873)) (node (lf 12416639157) (lf 698139315229851656) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 7674728318260832927758) (lf 1728667) (lf 1728667)) (lf 66528306077753)) (node (node (lf 118209782145159) (lf 9298077833243826683932) (lf 118209782145159) (lf 118209782145159)) (node (lf 117111747322053) (lf 1130537656821645332) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 9076861023945032040484) (lf 1925349) (lf 1925349)) (lf 3187075)) (node (node (lf 6641602578041397330052) (lf 1135023665605214292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928551661581) (lf 140750642249755) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1107999865461997648) (lf 7449976939) (lf 7449976939)) (lf 3408201))) (node (node (node (lf 1122313) (lf 900806791725080606) (lf 1122313) (lf 1122313)) (node (lf 64325524299797) (lf 138550679928886) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002017000365523092) (lf 8707745983091911983112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134705544077493)) (node (node (lf 29139004465171) (lf 1144026463994478659) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548443) (lf 1062934733338279944) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1153022669609173012) (lf 15101305037) (lf 15101305037)) (lf 141303956185273)) (node (node (lf 1302683) (lf 11678236702) (lf 1302683) (lf 1302683)) (node (lf 1646727) (lf 936838887815544859) (lf 1646727) (lf 1646727)) (node (lf 7315693605) (lf 1153051258119880742) (lf 7315693605) (lf 7315693605)) (lf 3277077)) (node (node (lf 8486285992611741450374) (lf 13423181896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793800333) (lf 1107999865797787728) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 1071984262045827160) (lf 139104127590573) (lf 139104127590573)) (lf 3473751)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 12215238710) (lf 11745468587) (lf 11745468587)) (node (lf 16040845455) (lf 1130534363923857512) (lf 16040845455) (lf 16040845455)) (node (lf 7449976937) (lf 1153055660864077932) (lf 7449976937) (lf 7449976937))) (node (node (lf 5167620109) (lf 1425475) (lf 5167620109) (lf 5167620109)) (node (lf 65425170178103) (lf 136353669906516) (lf 65425170178103) (lf 65425170178103)) (node (lf 53332287348809) (lf 7674485122781442850828) (lf 53332287348809) (lf 53332287348809)) (lf 136905775538359)) (node (node (lf 117108525670533) (lf 1144008873822109724) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 1130534357749841932) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 936831191771381782) (lf 17114587351) (lf 17114587351)) (lf 139104664527069)) (node (node (lf 14966579343) (lf 109962841096264) (lf 14966579343) (lf 14966579343)) (node (lf 14027399365) (lf 1130538757541249062) (lf 14027399365) (lf 14027399365)) (node (lf 7449927719) (lf 9076843020541638803512) (lf 7449927719) (lf 7449927719)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3195253) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763625100) (lf 1117002670428586056) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123159329734856) (lf 140754334695542) (lf 123159329734856) (lf 123159329734856)) (lf 16577880243)) (node (node (lf 96217938911371) (lf 13422362691) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010591510958326464662) (lf 8265096220299510841420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 1153035863212032012) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372063017957968232630)) (node (node (lf 14429642899) (lf 9371765730346996776988) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 1098963530759962638) (lf 614467) (lf 614467)) (node (lf 17248821469) (lf 1153029267752779812) (lf 17248821469) (lf 17248821469)) (lf 9408965512754617893054)) (node (node (lf 1315106070263537698) (lf 15033761888) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15772262603) (lf 107758045659163) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915945) (lf 140750642413636) (lf 136904835915945) (lf 136904835915945)) (lf 3277113))) (node (node (node (lf 1543626759) (lf 3506557) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 9150485879449511854132) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 1153003977105915912) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576213)) (node (node (lf 663565) (lf 17046683715) (lf 663565) (lf 663565)) (node (lf 16711622839) (lf 1130493675550572552) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 9076734911060837531662) (lf 1810525) (lf 1810525)) (lf 13872496543863466164280)) (node (node (lf 12416376981) (lf 9298113862040845713436) (lf 12416376981) (lf 12416376981)) (node (lf 117111478853765) (lf 1130511268676403222) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 1153022670817132582) (lf 1990887) (lf 1990887)) (lf 3326211)) (node (node (lf 1368103) (lf 136351120195704) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 114359611883600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 9003056057440805912656) (lf 15906726091) (lf 15906726091)) (lf 3342667))) (node (node (node (lf 11342520453) (lf 1134993975838007326) (lf 11342520453) (lf 11342520453)) (node (lf 99517816152213) (lf 9150548930943806783542) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 8560226073697495678984) (lf 52232775720983) (lf 52232775720983)) (lf 9150688575524852891828)) (node (node (lf 46732801187861) (lf 1008923970718318659) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564827) (lf 1098963530357309448) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 8560226080294565445652) (lf 16980353237) (lf 16980353237)) (lf 1153058410315186360)) (node (node (lf 10478020865789331144716) (lf 112160789856286) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1761415) (lf 137999715860516) (lf 1761415) (lf 1761415)) (node (lf 15906709733) (lf 8560172056890246201400) (lf 15906709733) (lf 15906709733)) (lf 3277079)) (node (node (lf 92919941079177) (lf 15033794656) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 127551604064344) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598572) (lf 1071986461069115480) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211609)))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 963870387493060662) (lf 15772016811) (lf 15772016811)) (node (lf 5436448841) (lf 140754334580840) (lf 5436448841) (lf 5436448841)) (lf 909417)) (node (node (lf 95118293049477) (lf 12080144436) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 136353804124246) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 7231952416195958210572) (lf 66526963769429) (lf 66526963769429)) (lf 136905775440087)) (node (node (lf 1237015) (lf 1116988375569465372) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 738675560569667598) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 1107967979624792086) (lf 17114587295) (lf 17114587295)) (lf 9445872513899808129212)) (node (node (lf 1843357) (lf 900818892795478068) (lf 1843357) (lf 1843357)) (node (lf 14027399305) (lf 936849887965347896) (lf 14027399305) (lf 14027399305)) (node (lf 1908967) (lf 9076897063737167347768) (lf 1908967) (lf 1908967)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 131404458746023) (lf 100067638165556) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309199059) (lf 1152998479547695112) (lf 16309199059) (lf 16309199059)) (lf 68727597867093)) (node (node (lf 10671480967) (lf 14227767363) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651826838) (lf 9372081008709192351820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 1153049057351761932) (lf 2056413) (lf 2056413)) (lf 2039929)) (node (node (lf 12282159239) (lf 117658213859356) (lf 12282159239) (lf 12282159239)) (node (lf 42336097181701) (lf 1130494775867523092) (lf 42336097181701) (lf 42336097181701)) (node (lf 876645) (lf 8781587017975575740452) (lf 876645) (lf 876645)) (lf 141304224751841)) (node (node (lf 99517413531813) (lf 954873083440300104) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772246155) (lf 1044942876092203076) (lf 15772246155) (lf 15772246155)) (node (lf 128108474212521) (lf 1153051260133146692) (lf 128108474212521) (lf 128108474212521)) (lf 3522875))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 16308920467) (lf 9150539922645040398388) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 8707610875103090622472) (lf 117112149942421) (lf 117112149942421)) (lf 139104933028053)) (node (node (lf 10134659219) (lf 1135017065582231619) (lf 10134659219) (lf 10134659219)) (node (lf 16711622825) (lf 882790748243132424) (lf 16711622825) (lf 16711622825)) (node (lf 6510321693) (lf 8707908115977032499214) (lf 6510321693) (lf 6510321693)) (lf 136905775554793)) (node (node (lf 1220745) (lf 9298275991627431346204) (lf 1220745) (lf 1220745)) (node (lf 125908377182341) (lf 1130533258909286422) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 8560226090190170095654) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 10847144912192639614982) (lf 954862088592457780) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 1130531063778312272) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501035) (lf 9003074071839315427408) (lf 8389501035) (lf 8389501035)) (lf 3490125))) (node (node (node (lf 900812293645844612) (lf 1376419) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025317) (lf 123158724870216) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996333166656897046) (lf 1153035862943596552) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 69827109511283)) (node (node (lf 10537312403) (lf 1144037459110920259) (lf 10537312403) (lf 10537312403)) (node (lf 2056371) (lf 140754333794312) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 140747421188116) (lf 16980353181) (lf 16980353181)) (lf 2072827)) (node (node (lf 85837127663780156267462668) (lf 136350046027806) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933703852101) (lf 1130537657895387172) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 8560226100085774745656) (lf 16443613413) (lf 16443613413)) (lf 3391773)) (node (node (lf 128104447402121) (lf 918844286689706056) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 130850138996824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 1108019656671527000) (lf 1957999) (lf 1957999)) (lf 3359067))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 828755251310133384) (lf 1144026467081896012) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040730767) (lf 135248185573464) (lf 16040730767) (lf 16040730767)) (node (lf 140203773485231) (lf 9076861061328427384936) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9597722763) (lf 116559776604244) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 117661435084876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 1153049057083326472) (lf 135804116164759) (lf 135804116164759)) (lf 69826975260759)) (node (node (lf 10537312389) (lf 94569275555868) (lf 10537312389) (lf 10537312389)) (node (lf 1548349) (lf 936833944040112140) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 7674584207470803320854) (lf 8523604055) (lf 8523604055)) (lf 14020088513050675347548)) (node (node (lf 10551816850382935736334) (lf 9372062969021915398174) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729259970569) (lf 936839992360697894) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1153035866164822072) (lf 15369543845) (lf 15369543845)) (lf 3359007))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 14362722390) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 1130538762238869612) (lf 6510223433) (lf 6510223433)) (lf 860241)) (node (node (lf 918820095354028164) (lf 12214255651) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107859607) (lf 139653010145376) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900403601495457864) (lf 882782498684698636) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 135805995245751)) (node (node (lf 47832447049751) (lf 9150395794262824747036) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 85221681332238) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 1153052356557783062) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902398014)) (node (node (lf 417827) (lf 900819992307105846) (lf 417827) (lf 417827)) (node (lf 128107132035209) (lf 1130534360702631992) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023655) (lf 8781587035567761784900) (lf 2023655) (lf 2023655)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 117659824472116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771796639890) (lf 8559928836122088685576) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 112434676557187077582389300)) (node (node (lf 122893) (lf 15033172035) (lf 122893) (lf 122893)) (node (lf 171531867463734) (lf 9372062999808240975958) (lf 171531867463734) (lf 171531867463734)) (node (lf 1826971) (lf 7674584203072756809742) (lf 1826971) (lf 1826971)) (lf 66528440295481)) (node (node (lf 118209782145171) (lf 9371846795140289593372) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681079912863791333380) (lf 85222083985428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 140748494929956) (lf 843843) (lf 843843)) (lf 141304291852512)) (node (node (lf 99517413499013) (lf 1144024267790205000) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162629) (lf 1130534361507938372) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 1062963868517204048) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 7674728314962298044424) (lf 990909030104334484) (lf 990909030104334484)) (lf 139104664461525)) (node (node (lf 14161436819) (lf 1008918473160097859) (lf 14161436819) (lf 14161436819)) (node (lf 1564861) (lf 137997836812296) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 7674584206371291693076) (lf 6241755165) (lf 6241755165)) (lf 141303956283625)) (node (node (lf 237595) (lf 918826693564137502) (lf 237595) (lf 237595)) (node (lf 1026937276964839556) (lf 1130504672546062372) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047258149) (lf 140748629147686) (lf 7047258149) (lf 7047258149)) (lf 3326217)) (node (node (lf 127005875314855) (lf 12215222326) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510062301325) (lf 1130537660848177232) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639725) (lf 1153055658985029712) (lf 139104127639725) (lf 139104127639725)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468488) (lf 12081020980) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1958111) (lf 17181925464) (lf 1958111) (lf 1958111)) (node (lf 16040911023) (lf 9076870070726705397868) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 139649520484419) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 139651667968076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 1153052355618258952) (lf 53332287348821) (lf 53332287348821)) (lf 113038991888536552793096246)) (node (node (lf 14295408773) (lf 11544002588) (lf 14295408773) (lf 14295408773)) (node (lf 12685058221) (lf 1130531059214909452) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 1153022669743390742) (lf 1843423) (lf 1843423)) (lf 141304224719085)) (node (node (lf 86441664369572064459407374) (lf 112161730134092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57730333745161) (lf 1130533259983028262) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 140749837107256) (lf 7986815079) (lf 7986815079)) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 17047076990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 140754334629998) (lf 15101206733) (lf 15101206733)) (lf 16443662547)) (node (node (lf 1171471) (lf 1135007169977540662) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 9150539933640156676168) (lf 135801968418967) (lf 135801968418967)) (node (lf 761931) (lf 8707800028486463782924) (lf 761931) (lf 761931)) (lf 135805189939383)) (node (node (lf 10256777044239291965446) (lf 7822239228152575868956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325151) (lf 1130533258372415502) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 7674674287159932289060) (lf 141302345490641) (lf 141302345490641)) (lf 9445881521099734106302)) (node (node (lf 1466531) (lf 13691584588) (lf 1466531) (lf 1466531)) (node (lf 5167996939) (lf 140754334187576) (lf 5167996939) (lf 5167996939)) (node (lf 8121032777) (lf 1044942872669519940) (lf 8121032777) (lf 8121032777)) (lf 3424567))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 139650057355316) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 8707529810309797806088) (lf 64327403610133) (lf 64327403610133)) (lf 139104933028083)) (node (node (lf 663567) (lf 16912769148) (lf 663567) (lf 663567)) (node (lf 136901614297269) (lf 1130484879457419272) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056395) (lf 1153029266276384782) (lf 2056395) (lf 2056395)) (lf 66528305946681)) (node (node (lf 7896026205551422750854) (lf 9371864809538799108124) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840344261) (lf 140754333892628) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1153051257985663012) (lf 1990885) (lf 1990885)) (lf 3260675)) (node (node (lf 8412490009117514285188) (lf 1117015864165466208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947140) (lf 140750642962500) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960523) (lf 140751447720016) (lf 7449960523) (lf 7449960523)) (lf 3424585))) (node (node (node (lf 1188989884648439812) (lf 954849988058832926) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987297813) (lf 139650191573046) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 9002893888271801679880) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9298276040563618513108)) (node (node (lf 46731190509587) (lf 1008922871206674499) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056381) (lf 1130533257969762312) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 7674728321559367811092) (lf 16980386013) (lf 16980386013)) (lf 1153058410315284712)) (node (node (lf 1269907) (lf 98966650126366) (lf 1269907) (lf 1269907)) (node (lf 15503909065) (lf 936838892849070116) (lf 15503909065) (lf 15503909065)) (node (lf 7852564549) (lf 1153052357631524902) (lf 7852564549) (lf 7852564549)) (lf 3326229)) (node (node (lf 8486322021408760414342) (lf 13691617356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886822541) (lf 140751448268880) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 1099005860212703320) (lf 130307497500845) (lf 130307497500845)) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 900819992709759030) (lf 11611234443) (lf 11611234443)) (node (lf 1071978771065159822) (lf 1130537662458789992) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7449976913) (lf 1153055660998295662) (lf 7449976913) (lf 7449976913))) (node (node (lf 42333143932933) (lf 112161863598147) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339772698647) (lf 138552693194836) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 1153002877862707212) (lf 66526963769431) (lf 66526963769431)) (lf 140204444672231)) (node (node (lf 117110136348821) (lf 11678220316) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091053) (lf 1098963530625744908) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 8560226081394077073430) (lf 14967038111) (lf 14967038111)) (lf 9445872513900345131228)) (node (node (lf 8191210140077751713934) (lf 116559910862932) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15638012101) (lf 140748629696550) (lf 15638012101) (lf 15638012101)) (node (lf 7986798631) (lf 9076861034940148318264) (lf 7986798631) (lf 7986798631)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 1144026467216113740) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 5239505895649074839560) (lf 1728595) (lf 1728595)) (lf 16309182643)) (node (node (lf 10671480971) (lf 13690830883) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925158) (lf 9150539935839179931724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 1062926485121859596) (lf 1827037) (lf 1827037)) (lf 9150697582724241866934)) (node (node (lf 10671546503) (lf 109961632350236) (lf 10671546503) (lf 10671546503)) (node (lf 680003) (lf 140747891392526) (lf 680003) (lf 680003)) (node (lf 17248821457) (lf 936838888352776228) (lf 17248821457) (lf 17248821457)) (lf 141304359002361)) (node (node (lf 1315106069256880132) (lf 16644374648) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758980235) (lf 107762542116932) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 8707908145663846449220) (lf 128108608430249) (lf 128108608430249)) (lf 3309881))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 9371846808334429126708) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 7674584199774221926408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576181)) (node (node (lf 663561) (lf 918844280247222339) (lf 663561) (lf 663561)) (node (lf 12416622761) (lf 1130494775062216712) (lf 12416622761) (lf 12416622761)) (node (lf 6510321749) (lf 1153035863346249742) (lf 6510321749) (lf 6510321749)) (lf 13872496543863466033208)) (node (node (lf 1237129) (lf 9371900838335818137628) (lf 1237129) (lf 1237129)) (node (lf 125908377247941) (lf 1130517865746268182) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 7674728331454972461094) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 1324087979878400006) (lf 12081004596) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 100344827939109294114897932) (lf 114357464399952) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 9076843033735778336848) (lf 16040943819) (lf 16040943819)) (lf 3375437))) (node (node (node (lf 13490004101) (lf 1144001175226966046) (lf 13490004101) (lf 13490004101)) (node (lf 134702322573477) (lf 112163608428616) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 8707800026287440527368) (lf 65426915254295) (lf 65426915254295)) (lf 9298262528114529304756)) (node (node (lf 46732801122309) (lf 1117010363385823299) (lf 46732801122309) (lf 46732801122309)) (node (lf 2056383) (lf 1130537656016338952) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 9002947938064399990804) (lf 14832803997) (lf 14832803997)) (lf 1153058410180968632)) (node (node (lf 10478164980977407000588) (lf 116558836432926) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1892487) (lf 1130531060825522212) (lf 1892487) (lf 1892487)) (node (lf 16443580645) (lf 8707746009480191049784) (lf 16443580645) (lf 16443580645)) (lf 3293463)) (node (node (lf 128104447402149) (lf 16644407416) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 138004279394392) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 1108015258624950360) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3277145)))) (node (node (node (node (lf 729663413244969092) (lf 3342691) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15771984011) (lf 1008906383766847542) (lf 15771984011) (lf 15771984011)) (node (lf 6510223437) (lf 1071986464089030764) (lf 6510223437) (lf 6510223437)) (lf 909393)) (node (node (lf 112710479093893) (lf 900818892459933748) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855654) (lf 138552827412566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865737) (lf 7674674273965792755724) (lf 66526426865737) (lf 66526426865737)) (lf 136905775440055)) (node (node (lf 30238650327059) (lf 1135002774078980124) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228309023) (lf 828747553117241358) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 140747555405846) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 15033680028) (lf 954862088324022324) (lf 15033680028) (lf 15033680028)) (node (lf 15638012041) (lf 1130517868027969592) (lf 15638012041) (lf 15638012041)) (node (lf 15638257831) (lf 1153055657374416952) (lf 15638257831) (lf 15638257831)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3277175) (lf 10000375941) (lf 10000375941)) (node (lf 131403384938639) (lf 8264961099116549947444) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 6789041405042750504968) (lf 14295916691) (lf 14295916691)) (lf 68727597867061)) (node (node (lf 11745222791) (lf 14362001443) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 9371909876321398472788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 9076861010750892507148) (lf 1810587) (lf 1810587)) (lf 66528440393833)) (node (node (lf 14429642887) (lf 123155772080156) (lf 14429642887) (lf 14429642887)) (node (lf 55531042086981) (lf 1130504671472320532) (lf 55531042086981) (lf 55531042086981)) (node (lf 942181) (lf 9002947946860493013028) (lf 942181) (lf 942181)) (lf 1157564759124410592)) (node (node (lf 95119098552453) (lf 963880282695057480) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 1130531062973005892) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 1153052359644790852) (lf 136904835670185) (lf 136904835670185)) (lf 3350935))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (node (lf 8929043885775664726162) (lf 8265105214304626065460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 1153012773199069192) (lf 134705007206597) (lf 134705007206597)) (lf 139104933028021)) (node (node (lf 12013707411) (lf 1144024267454660680) (lf 12013707411) (lf 12013707411)) (node (lf 1116994424628740264) (lf 1130511267736879112) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6241820749) (lf 9076861011850404134926) (lf 6241820749) (lf 6241820749)) (lf 136905775554745)) (node (node (lf 1515669) (lf 9372062967922403770396) (lf 1515669) (lf 1515669)) (node (lf 1026937276964864197) (lf 1130537656955863062) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1089999768121016482) (lf 9002947947960004640806) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3383707)) (node (node (lf 100617059377319) (lf 1008905284121002036) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510062301381) (lf 1062963871671484496) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792478797) (lf 9076861048134287851600) (lf 68726792478797) (lf 68726792478797)) (lf 3391829))) (node (node (node (lf 1138699) (lf 109962438402120) (lf 1138699) (lf 1138699)) (node (lf 134702591025301) (lf 136352864600136) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1044909887320686600) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69827109511271)) (node (node (lf 12147925139) (lf 1135043453861691459) (lf 12147925139) (lf 12147925139)) (node (lf 1400987) (lf 698136016963354636) (lf 1400987) (lf 1400987)) (node (lf 9298167940976408625308) (lf 8707908119275567382548) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2089211)) (node (node (lf 10537312397) (lf 138549069316126) (lf 10537312397) (lf 10537312397)) (node (lf 57729796874309) (lf 140748495478820) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 8707800052675719594040) (lf 15906676933) (lf 15906676933)) (lf 3440925)) (node (node (lf 101716168319113) (lf 1117002670294368328) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712331) (lf 138004682096728) (lf 1712331) (lf 1712331)) (node (lf 8523735147) (lf 140753863868504) (lf 8523735147) (lf 8523735147)) (lf 3391835))))) (node (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 1044936279962468516) (lf 1135023665873649748) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1958091) (lf 138005219033176) (lf 1958091) (lf 1958091)) (node (lf 16040943791) (lf 9076897090125446414440) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 117659287601219) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 123158993305676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577716439) (lf 9003074032256896827400) (lf 16577716439) (lf 16577716439)) (lf 69826975162455)) (node (node (lf 12147990677) (lf 11275567132) (lf 12147990677) (lf 12147990677)) (node (lf 4094074909) (lf 85221547114508) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1153011674626949142) (lf 6376054815) (lf 6376054815)) (lf 14020088513050675216444)) (node (node (lf 10551960965571011592206) (lf 98967590600756) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57730333810761) (lf 91269867700262) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 1044936275599753272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408159))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884109) (lf 15033811040) (lf 130304812884109) (lf 130304812884109)) (node (lf 663625) (lf 140754334613612) (lf 663625) (lf 663625)) (lf 1657385143260479568)) (node (node (lf 918828891447050372) (lf 12215148598) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669479) (lf 138555109113976) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987481672) (lf 1153029266142167052) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 140204310323415)) (node (node (lf 10256777031044682629126) (lf 9297969746852769595420) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114325175) (lf 1044920335231418382) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 1153055655092715542) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884496544365527102)) (node (node (lf 1351843) (lf 963870387090407478) (lf 1351843) (lf 1351843)) (node (lf 1044949476249731208) (lf 1130537659237564472) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577781927) (lf 9002947964452679057476) (lf 16577781927) (lf 16577781927)) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 123157382692916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 8707502788712033533960) (lf 1744981) (lf 1744981)) (lf 112434676557187077582258228)) (node (node (lf 5435940877) (lf 16644333688) (lf 5435940877) (lf 5435940877)) (node (lf 171531867463732) (lf 698134917183275016) (lf 171531867463732) (lf 171531867463732)) (node (lf 1728715) (lf 7674674275065304383502) (lf 1728715) (lf 1728715)) (lf 66528440164409)) (node (node (lf 100615985488007) (lf 7822338307344378200092) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926681115941660810297348) (lf 137998642118676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 8707908128071660404772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304157634784)) (node (node (lf 125906229502117) (lf 1008918477992099916) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 1130537660042870852) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129196200) (lf 1071971067906162768) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3293509))) (node (node (node (lf 1237127) (lf 10940039198) (lf 1237127) (lf 1237127)) (node (lf 64325255864357) (lf 123157516910646) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 882780299661443080) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139104664461493)) (node (node (lf 7748434236364146507923) (lf 1117004865827602499) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 1044920334828765192) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 738671708655091732) (lf 8389369885) (lf 8389369885)) (lf 141303956283577)) (node (node (lf 253979) (lf 1134999475678314526) (lf 253979) (lf 253979)) (node (lf 1761481) (lf 882795697320525860) (lf 1761481) (lf 1761481)) (node (lf 7852630117) (lf 8707908129171172032550) (lf 7852630117) (lf 7852630117)) (lf 3457297)) (node (node (lf 100617059360903) (lf 918834391085056054) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306155323533) (lf 1107999865461932059) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 1153056758496673872) (lf 130307900154029) (lf 130307900154029)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 1044936279962452104) (lf 954862088726675508) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1826959) (lf 1062977065811017832) (lf 1826959) (lf 1826959)) (node (lf 17114718383) (lf 1153052362329145452) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 1425443) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 117661971955796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 1153055654153191432) (lf 48934106603593) (lf 48934106603593)) (lf 140204444672243)) (node (node (lf 14295670933) (lf 918828892453175324) (lf 14295670933) (lf 14295670933)) (node (lf 12685058205) (lf 1062934733606715404) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 7674728322658879438870) (lf 17114603743) (lf 17114603743)) (lf 141304224653533)) (node (node (lf 10671546511) (lf 116559776645204) (lf 10671546511) (lf 10671546511)) (node (lf 12101532535098593321028) (lf 1130534359494672422) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7047274535) (lf 8707908139066776682552) (lf 7047274535) (lf 7047274535)) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674252) (lf 918844286823923784) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206729) (lf 140753864188020) (lf 15101206729) (lf 15101206729)) (lf 16443662515)) (node (node (lf 2080497675) (lf 13422362659) (lf 2080497675) (lf 2080497675)) (node (lf 135802505322663) (lf 9371900862525073948744) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 9002947933666353479692) (lf 778323) (lf 778323)) (lf 9372063017957968363734)) (node (node (lf 10671546515) (lf 7896026204447548293148) (lf 10671546515) (lf 10671546515)) (node (lf 1144019320927797406) (lf 1071941932995690510) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17248821471) (lf 1153022670682914852) (lf 17248821471) (lf 17248821471)) (lf 9445881521099733975230)) (node (node (lf 1351717) (lf 14228455508) (lf 1351717) (lf 1351717)) (node (lf 12175328511995280900106) (lf 936856485035114564) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13282196222757368004680) (lf 1062957271447437380) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178809))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 3557187603) (lf 7822320306140008218676) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 1153002877594271752) (lf 64327135043605) (lf 64327135043605)) (lf 136905641320661)) (node (node (lf 106505) (lf 16912449603) (lf 106505) (lf 106505)) (node (lf 12416639145) (lf 1130485978969063432) (lf 12416639145) (lf 12416639145)) (node (lf 1663131) (lf 936826793724870670) (lf 1663131) (lf 1663131)) (lf 66527500640313)) (node (node (lf 1237141) (lf 8265096193911231774748) (lf 1237141) (lf 1237141)) (node (lf 112713432342661) (lf 1130494776001740822) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 1153052357497307172) (lf 1876131) (lf 1876131)) (lf 3285391)) (node (node (lf 8412526037914533249156) (lf 1135043456814514296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344237589254090412032012) (lf 140750642700356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 8707908152260916215888) (lf 7449960491) (lf 7449960491)) (lf 3457353))) (node (node (node (lf 11342520455) (lf 963857187447791646) (lf 11342520455) (lf 11342520455)) (node (lf 93089501971846011145191444) (lf 7896107283534492270646) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 1153029265873731592) (lf 1761367) (lf 1761367)) (lf 9298276040563618513076)) (node (node (lf 29139004465157) (lf 1135023662652096579) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564851) (lf 1071941932593037320) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1153029266679037972) (lf 15101304989) (lf 15101304989)) (lf 1153058410315284664)) (node (node (lf 1269899) (lf 100066161770526) (lf 1269899) (lf 1269899)) (node (lf 14430052487) (lf 1130517866685792292) (lf 14430052487) (lf 14430052487)) (node (lf 7852564517) (lf 1153055656166457382) (lf 7852564517) (lf 7852564517)) (lf 3162391)) (node (node (lf 8486322024707295297670) (lf 14228488276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960629901) (lf 140754334384208) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 1108013059601662040) (lf 139104127393965) (lf 139104127393965)) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 918834391219273782) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 1130538761970434152) (lf 1712209) (lf 1712209)) (node (lf 909421) (lf 1153056760509939822) (lf 909421) (lf 909421))) (node (node (lf 95118293049483) (lf 138550143057987) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508519) (lf 139652204838996) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526426882121) (lf 7674584201973245181964) (lf 66526426882121) (lf 66526426882121)) (lf 140204444672215)) (node (node (lf 117110136283269) (lf 918829991964803100) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091037) (lf 140747891376140) (lf 16980091037) (lf 16980091037)) (node (lf 2089183) (lf 9076734915458884042774) (lf 2089183) (lf 2089183)) (lf 9445872513900345131196)) (node (node (lf 1302685) (lf 819754099502661684) (lf 1302685) (lf 1302685)) (node (lf 13490495625) (lf 140754334040102) (lf 13490495625) (lf 13490495625)) (node (lf 16040927463) (lf 1153051259327840312) (lf 16040927463) (lf 16040927463)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3342709) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 1117010367009980502) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 7674476113383164837896) (lf 5839167571) (lf 5839167571)) (lf 9224480056519836713138)) (node (node (lf 11745222795) (lf 13691543628) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 9298113888429124780108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 140746884317196) (lf 1810643) (lf 1810643)) (lf 9372063017957162926262)) (node (node (lf 12282224791) (lf 112160655638556) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 738675560972320788) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 8560226089090658467876) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304359002337)) (node (node (lf 10773348927598900822020) (lf 16912810108) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1925323) (lf 107760394633284) (lf 1925323) (lf 1925323)) (node (lf 136904835899593) (lf 1153049061109858372) (lf 136904835899593) (lf 136904835899593)) (lf 3359035))) (node (node (node (lf 2617434119) (lf 3359103) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 8265060178308352278580) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 8707601867903835865096) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 134706483601589)) (node (node (lf 1225023080049508360) (lf 1117002669690388552) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 136901614280873) (lf 828747552714588168) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510321741) (lf 1062927584633487374) (lf 6510321741) (lf 6510321741)) (lf 13872496543862660726840)) (node (node (lf 1515671) (lf 9150548916650155622428) (lf 1515671) (lf 1515671)) (node (lf 117111747289221) (lf 137998776336406) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1153029267886997542) (lf 1990891) (lf 1990891)) (lf 3416479)) (node (node (lf 1324114369164140578) (lf 900818893063913524) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 114912724082885) (lf 138002668650576) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1153049061915164752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391821))) (node (node (node (lf 110512261111941) (lf 11544101027) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702322573461) (lf 116561655005256) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003799) (lf 9002947931467330224136) (lf 65426781003799) (lf 65426781003799)) (lf 9298276040562678857908)) (node (node (lf 10182981046450943836164) (lf 1135024762163740739) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466539) (lf 1130538755527983112) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 9076734914359372414996) (lf 16980353229) (lf 16980353229)) (lf 1024123)) (node (node (lf 10478164998020038606868) (lf 117658348077086) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 126458200129670) (lf 1130533259848810532) (lf 126458200129670) (lf 126458200129670)) (node (lf 15638241477) (lf 1153029269094957112) (lf 15638241477) (lf 15638241477)) (lf 3326231)) (node (node (lf 101716168335497) (lf 16912842876) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898132620) (lf 138004547862616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 140753326932056) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3293529)))) (node (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 13423198280) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 1130534364192292972) (lf 6510223437) (lf 6510223437)) (lf 7315726417)) (node (node (lf 112711552835717) (lf 1008905279020490804) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 139652339056726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769417) (lf 8707691942095406694412) (lf 66526963769417) (lf 66526963769417)) (lf 136905775308983)) (node (node (lf 47830836371475) (lf 6715425576528734748700) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341879) (lf 1130504671069667342) (lf 8523341879) (lf 8523341879)) (node (lf 53332555800657) (lf 1153049058022850582) (lf 53332555800657) (lf 53332555800657)) (lf 2089087)) (node (node (lf 303139) (lf 1116991674909655092) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 138001058037816) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 936856480538820676) (lf 16577847527) (lf 16577847527)) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3309943) (lf 11074117765) (lf 11074117765)) (node (lf 855780147877691534) (lf 109963242962996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 7231763262812585050120) (lf 16309215443) (lf 16309215443)) (lf 66528305913909)) (node (node (lf 11745353871) (lf 14362632278) (lf 11745353871) (lf 11745353871)) (node (lf 1515577) (lf 9298276022413756923988) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 1153051256375050252) (lf 1827027) (lf 1827027)) (lf 66528440393817)) (node (node (lf 14429905047) (lf 136349911810076) (lf 14429905047) (lf 14429905047)) (node (lf 46734412128261) (lf 882790749048438804) (lf 46734412128261) (lf 46734412128261)) (node (lf 827459) (lf 9076734923155465437220) (lf 827459) (lf 827459)) (lf 141304291885304)) (node (node (lf 125905692598437) (lf 1008916278968844360) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162635) (lf 1062957274601717828) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117020816129425608) (lf 1153055658179723332) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 7674674271766769500168) (lf 121510330671253) (lf 121510330671253)) (lf 136905641205973)) (node (node (lf 14161191059) (lf 1144024264971190339) (lf 14161191059) (lf 14161191059)) (node (lf 516157) (lf 936833943771676680) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1153051256509267982) (lf 8389369941) (lf 8389369941)) (lf 141303956300009)) (node (node (lf 12416360585) (lf 9372080982320913285148) (lf 12416360585) (lf 12416360585)) (node (lf 954875284611965060) (lf 1130538756467507222) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1876069) (lf 9076734924254977064998) (lf 1876069) (lf 1876069)) (lf 3178761)) (node (node (lf 96218610196615) (lf 1116991675178090548) (lf 96218610196615) (lf 96218610196615)) (node (lf 130306155323589) (lf 1130533262801600592) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 1153051260938453072) (lf 8389501029) (lf 8389501029)) (lf 3424597))) (node (node (node (lf 1006739467) (lf 11678351523) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 138551887888456) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672278) (lf 1062924286098604040) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 69827109511255)) (node (node (lf 14295408787) (lf 1144050653250650179) (lf 14295408787) (lf 14295408787)) (node (lf 2056363) (lf 698139315498287116) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 1153049057888632852) (lf 6510338135) (lf 6510338135)) (lf 2056435)) (node (node (lf 12684861581) (lf 139648580960286) (lf 12684861581) (lf 12684861581)) (node (lf 44535120437257) (lf 140754334023716) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 8781587028970692018232) (lf 15906676901) (lf 15906676901)) (lf 3473693)) (node (node (lf 128105521160357) (lf 954875282731991116) (lf 128105521160357) (lf 128105521160357)) (node (lf 1827025) (lf 134148673929304) (lf 1827025) (lf 1827025)) (node (lf 8523735143) (lf 140753998102616) (lf 8523735143) (lf 8523735143)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p31988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18142ae4f0d872e3c32771c04502c520ce0ad80690b520e5c1bb8d3d19ca0554288846f007634fc6828ee31a5a20cc69b857706c63dd621c848a9dc700ec0fb807a9067163435e862904d20a643468839108e1ebc16147f59a6a017403c85a906ee11bc0d485ab0d9e3dd425287f30fea1fc4424882b108e20cc411876f0c3634ec2088607198a056c6728ee31a0a014c06c812b053234fc7bb8d3d0ac209a432485430b5d3dde31585810ab93dd603c8073088e0d8c2c08d3d089a3dce0ad8ce49ee3104469d4f6f88960d1a7b6c02700d93dae01e8f6982fa3caa7b3c29b1eb900860128021192d3d9640387629ec7169415dc05d06ed0ae615c82ef05753cde01a8f369ec315d437485c49dff067c77f4f5f8cda09542fc4f5d83423d5a7adc1a11eb3076478ccf1900d93d5e2c7805703b53d560d080d9052a076c09587738f3e0a3e4158772822f070408b828b851e0b9c1454e7780d239da7a9c1390a2a122a7a8c10909ea119a742c32b1d093b5e1cf85770b7d19de34c8ed68ce3190c31e89508bf319dc2a686708bef17e42a585f69e9f18f431f8a949e9b16140e84f4b88b613427a4c08501453d16315866e854718ac2c0866e85430a8c15083029e830c8c159455b8ab6007279ecf3d1e8a3d046e14f478a92152c3084f459e7a35ea7a1c57d07da17e27a0c6cd1ba53cfe6e38dc30c2637120dac57d1cb900ae0cf802b03693cf679e8dc90d9635e279ec6cf0d92360279dc11505113ce604280c09e6f02140534f358dfa1bec3a046b78c5619ca359c6b30aa61ada799c1a91e63169c0f747bb85c61efc3dd47ad908a1eb2797c59f0e521ac2796c22b046608540524f2b810a0292794c16f02d20292793c43b0c6d3c9642488329e4706ac10a801c9e430a5c0ed4dfb802e15726cdc04508cd362e6cd86cb0d92362a6cdcd9b0d9e37ea78fc795106b20ac41a4f1d84a20c0a6c3c6c10d7e361a78dc1a90b46157278cce270ebd1e4e3c98f1790921d8278ace27103d3c4e5d3826516953c462288f0f90a21f7e42287de9e1b00ec1b1484d8aba1bfc31884d0908701141b141b9833e39ac0dc4757909a1d5c40585248eb31d644214f0b89b21c12784c33106893c1e25e84cf07e53c1614b89a49e07067c0da47058dee1c12780c6ff0c5a134277fc2650aca00bc0db4efd8ac60e042d74efb8342015c14a81d90f370b0c3cd88470f5d3be6109808b01813bde33487189deb04e428a81948157146c1968730815302a400680aa9de713c41a583f28e431994329855c895b1be433f872087ab174477343d187a212b41ea4ef18df613cc32d871c9ddf11f4776ce6d0f113bae0b28525089a05da38dc4f70e353ba61db87010a2e180c39882f10bad3b9e37d87190e3618ac2bd855c9dcb01141af4ee382ae05541074ee18a4e1c9c732c8571011001e00380011cc93b7e1958ec49dbb15dc1ae4edb8af207d42e142a583520a940fc81ec9db315940da4ed7864e1cb276ac45908ba13423d9c51d03391d3e2ce81ec846b022c11a80c08e971ebc3d9874b0e9e20e44118ed38d1a14f42d74ed18aea1702767c25906053b361cc8ecb8b360dda764c2510569360e7648d791af61b0c6c14ec99d92370c3638dd49d931b3c3628dca9d8f3aac3d84e6f82d239ba295c52b12213b1637e87329d8720ac3d94ec1834e011c00e4ebf8872134275ec36508560d8a75dc44709493ae61b083631d6f13c42684eb590921da2759c3fd07fe120c2684b2f96622cbc2684eb18b0a011c1b04eaf900e1f1a754c44b000a00047544ead8fe63aae42487928f3311bc25247558eaa1e62046c16f01193aa62528e670fe62124049876901ed39962528e65068d3a9e41587f494b709a452d4e6f89a20bb40c047859cde1e12752c4eb076210b41f94ea384ea160c31786749d4306f400e4e9f88063a6a748ce910f093a762fd82448ebb1e143ae88090a4d3a6e20082449d331bf40f785a30b4e1cca74bc5a703d93a560d481ee9d2706640cd89029d23216440441038226040c00e4e8f81fe043400e4e8d817e3a2e10982449d1313c42324e879ce2149a742c6fd0a2e183c3984e83835216a40f74e8190561daa73fc62b0cd939f627583f29cf71bec38d4e7990921f0a73bc5a903d939d640487e590b21f92739ce3f101539c670f880a9cdf216442547ed90261fb2736c7590fd139ae3e388070f2d39a627b83f89ccf001c0008343094a39963e188490fe5398e3d588450ef91cb637e872c9cc31f0c42488209cbf18f418487069cbb17442f94e5b8426090272cc5990b7d395e10985ed037e08aa72ac5750cde154c2df45c98a921ac22e3c5c70a921722729c75b10a5394604785d91c8d393e42b884a9c830c1c7204e4d857a392e17b82489c9306ac0d683029c8f084c1174e45876a1342721c6fb062a17bc38e4e2d8dee38b2720c6f709ce18f43834e3f909e1dea71ec1bb061a08a271dc491086e115271cc43708f938de04f81c5046138d6074863908cd38ce1288e3184260c341814e2f82ca139c0bb4e2d89ce1c1a715c58106c538a63c88e27908e1e6a712c32b0e7d036e06d801c9c4710e42334e218382082a70fc84f1099387642c87849403217c3c6c8130f19215e42c88568f030c34115475b8eb61e02295c093140114a629584a90a51386e2eb82fd09a1) (ReplayFast.packedGroup 6 0x1d8c7aa85b90ed634fc2c988ab0d2234ec2ae8607142914e60fd8d2900ae34b4149851108de0e745b78b6d19ca14ec3b18f550aea34fc29c85450b2612040c98d3b1a62101c75c476383f634a402b85951ea915062a086bb0ec51e6669a8d3119ca112c6968d3d051611a452d446d85220a5423645418ec6064c2af85408a7733946968d3d05161b3429d477b835239da3b7c3450c521a347d387a28ed71a7c15c474f8aea16fa236cd2903521d3a234c469096e11b23b4c44b006212943f987f71092201c3e1883f068e14f4346476381b2112c09584a50eee1ef43fc4569825603647b945418d8e34fc2cc85c08a7709a4529423985d208fa11ac59d03f60e8c42141938062112c06c834702561f04010c8470edd001e69b8007032600843748d3d0ace15b469c8d311f86098a010c193000e00842a08539046a34a40288f58846b166c0fc8fa11a6215a47bf8d388327098c69681930042166c00385410a7208d4694805100da1d8c40387a1068a076c69f82930db60ddc69e83950ada34c211ac193000e06a47bd8b6f16da021420784091f723ec20c9c263000e34d4010859b0abe2dbc5b681931a0a1dac69f86c70a7601440268d29198a06a4042818f1e72103c20884091dbe3ee469885691a7217045b68b6f031e103c0d4808508123ee46988f39047208d4002859b03ba053c672844b14d21dec73384a5077a1fcc424876901ee05c479585bf001e0d9c0a6477b88de1a240a680e10606089c504453b800e34d40c98d050ed634fc36380210b36157c29c853b16de2db403687650ec61ef440387f9105a1e843da83451a5206a40648cc5010a063c79c840f0822102469d8fb90c0234c430b856d0b820b146a08d391a7a1a2475d8f5e8ed700842cd85410a7212241bb83951a6215b469e862b0d6a0a441588d2900a23f1a0c9c0071a6a008429e8539009e01b43b087650ec621243de88070f861da442087a10e6634a40c98d3f0d8e11d414c868c8e67150429c853f852a076a0c9c0c9198a00842cd80070abe14fc5b78b6d0352064c69885690ada34e469e862b0aba1ccc672844b01b20d0c07b80f9077a05c412f80a90bca19ba399c0c9198a00f40be8f690bce3d2227ec04109f9129e1d88414868b068479040219f8a0082149c297052a3e5c69f4007800e3e5414980cf192e03246628085000e1aec5b78b6d1a5a3e2469f859b1f8a129c69481a903da0a4416287b110921f0c69a8345081e10247dc8d30894f01447ad42a58f86112c42487f3094d0a4e0038f951a8201ac10281a9000e16cc2de85b9019e325c0648cc5010a1aec5b78b6d0dca34d469e87990812103c3f98fb910923edc6984263819e325a0bfcce501b70364095400796de2db45b5817f1a7e166c78c8051009e01340678d291a0a331464b81a9054a02146968d35031e3ce411c823d0812103c3998fb91a620d143e387c30f8a201c424882b0f6a1fcc3b5800719ca00f406d40078d8e0014000844b000e03dc07c84a704c6136c0bc877b058a213c14986890f0e06144c24f1982fe34fc7e08d291f9600847e48d051e3216540d081db052e055c6964fcb9f8a05fc69f8fc11a523d6e2ca8f5a9f9316540d0829b1f8f3c640ed4fc1819e325c7e08fc58b362dbc5b6801f004e008c6988ce50aee0e541b0836307d60f6c1bb845b1f753f067bd80cf192e06a45b78b6d010a10242078fb91a6201b43b088491f6e34d27dcc57700820e541b0836307d600747c5c43d09a13dc62aa801c84fb0144036417f9f1603240678cc5192e3f0469a817f1a523ee40d080511f8634c413e87c7100e1e840ec85931ee13f0e2b98041072a13f61f6836082ff34d47c58fc1019e325c0648cc50b322dbc5b681931a620d143e188490ec205fc68283ef809e01b20bfc1a9056212240c781ef0812103c35a86b3046a08e431586330c623a140a7830309a211a4388817f0a660fbc27e419383263e827e0c0cf192e009c0118d3119ca0fb47b44fbf87d60f6c2684f9d8aee3e727dec48109a13ee6694805100d608147d0806d1f7234c27ddc51109a13e2e7c58d389f731d844248fb78f860d127c5c0c9198a10447c54345804e0cc40678c97068a0d1c1de844b1ed233920c9c577072a064a7b4c03d01923da46624fb582fa00f40524193810a06a4020836106c600741f583db087a134428881931e72145c0ee86b29f6716742e04fb19a8234c4372856d1a793ebe347855c9f5b18bc1814fab8a2e3b12157c70d0e7d0aae15582af06053ea61ca85c29f4f1ef442048179092205c2a34fa5835207b27d1c84710713e862cd8395108715dc2e24003800604aa3ccc37710861e627cfc6e51a81210e22388429f3334ec2088cc49eff15cc7bf4f8183420144790c5951e413d7e7cc8f810e1a089c1108f5f1c4a0c0a7cec3950b7d3e6e1988027068d3e667c0870d042638f42fc4f7f83f2170235bcf7f0be109f61988027068e3df422586b71a7a09f46724f97891234127cac6eb1a81210e224844d1a62210c6724f939c7e1e1a7c8c21b06053c5e78b87c29f1f009c7be46b7804e0d1c7be84471a7a15d435b4f8d909e202c2914f8b8c2e34ea7c4c6df1a813e1e14a86cb04d21e6c7ae4f858aae18427c1c14f19c93e0638685f31eff155c3364f7d866215b422483469ef703246624f798d62)) (q (ReplayFast.packedGroup 6 0x1bfc79347f582d63bd238dc6fb0e351fce2ce8eda81cf05b407346378dfe18da395c6fd0e551cbe37e872e8e631bf439841eb835207aa0c0c169030107460d381d0839f069c0e741cd834e07322ebc7010bad1c6637d87188e2f1bec38b47158df61c5212ec1ad04b9072e0d381ca832b05ac0ca471d8df61c723e1c30b1c590ac603282b08f6f145c40e41ed8b4a07b2055c6fd01551ed60348e828f4713dc721479987c20d823a5c2f705e20ad2131c12f003908ce1c08f14844f1d1432d8742800f098c0aa800683b7163c0d08e9703b5001e6828007044e014c52d422d845a0ba4119446d89721052113cd3504c63dcc5b7826316da3c84113837908da16a402d83770a22001c1c08d310eee34f43a58d2d0d9e11bc68280db04d21dd440387b505851dde01d85811e1a0d8422e845910851da602d807a8e973c84113837908da16a4131805b06ee144400383811a6234b468282991a7e1204131803b16da001c5b786210c3634e469d857d080e3c3475b836088db3c84236456980ae068406d87731ead11b61318d051a52015c003858f1a5a089c1bc8d350f6e11b413142279a6a341413180071a5a1b3c1138d290342163c14a8f570f461ef43fc88271dfa16bc698855f072e3c3422384a508db11bc23a8f631a7d089e2d48d351a0a34b400386cf04c60174236837708de089c3a58d3f053231543de87770ad11d2e2d4826300ba0ddc23780071a5a1a7c3bd8e830fea34c469a8d2d000e1b3c1318d410db234f422484a50fe621243e18ed31ee5089e2d4826300ba0ddc23780071a6a341436782271a7e163414c874a844f001c69a86cf04c616a402e87691d0620b40038b6f16da08ec11e82370c1e331435880c50c4218cc64b8d3913fa089c181476993820774519446d800e34b40d48d351a0a1b3c1318079072e39dc6988291066235046728d3b0f321da469882630db2056c234846c8f3306a41318d31066239dc14880071a5a34d468286cf0f321da669f858d08ea1da47b94ce5800e1b3c131858b1e2a3dca3ccc0071a5a34d43678d05035239dc1488d310ac63504198826302b633943cc81930c5611bc6cd4ed380623b4a7acc5d10be113f62be84fc9c670c8c7194f558f7a1e8a7a5c3b507ed3cc61d883f69b37167c6cd4f2182c2098a78cc5131dbd3c560188efd1cc23b4a74bcf150b5d0ac60d482b11d2d3c5e2288ee190161f7642787dc9da70cc42b18f6e9d773c0426880e308893ae606f84d09d533e14357445f88be3d2a62ac58d18a90d1e19883469ccf06840ed453f8342163c29f4d9b8e521aba69bc06503520ac47984c55904e2104769474b8e960b125b5c0b70039296e30d8f9884c73154003861b04c634ea3f4c47909661fa442287fe930b163c0ec483f88a63e343ee48398ba61342416c61b1a7520763078ede82ff3c5c03640079a6e05fc7ca800706f205fc40e8c551a6e080c2e3481d9a6e20b4003474f890e3ef2149c7a30a8e1ef440e4235881e13420f6c06709120dda0bfc17f1a521d3c69f8595046a1aec6968d370b36001c1bc81ed00ba0ddc149846f034235043728d3d0c521a3441e882b0f3e075a419c0571ea91db627884668e9f261411acd2d1a6a08d469e86cd1a6e07b452d85771ccd08d669b859b000e0de43a741ed82fe34a4696800706f234dc62a80510eda002c0338d05052a08d469f85951a6a11d41c181ed1eaa34c469e8ce50aee11841b142359a6e3e2411a476d98aa05fc6948d2d1a6e166c003837916de2db41bb846f052614443b68d3d03da34fc24484811a6a0e0c698857702c61dbe022836306c2117c421476d9a6e3e7c11ac17f18aa34dc0038d35070634c41028fa083db01442ca86c10edd05fe6968d370b36001c1bc81a900d20ddc11a86bb02fe07ec0f6869f1a7e20e469e862902b63394134883319ca34f469a8d31107e20dc09f87bd1a0a1db43b148399f3e34da0bfcc5502fe098e2088f7a83df1404770417f9d5234fc62a8d9b1a6e34d400383831a6215dc11a86bb06f2166c03483770a2234b40bf82991a0a120c5b58d371a5a08d435d8c551b363aa40bf82910b36001c1bc806906ee14440d481ef1a6a0e0c6988b6f16da102405b8fb904c631520bfcd3f1a76164469e86291a6e34d400383831a6215dc034859b06f20ddc237868d10821ef43bb88390872120c1b18d05008a013c0bf48399a7e34ec2c88d370b36001c1bc806906ee11bc69e86290d1a20e442387af0a22122c16182691f053aa669b8f890469366e69b8f9f046b001c1bc8d370b3634b46cd823503f617142ba8d3d1a6a1b34733c15b0f31366e69b800718aa20b669a838310592dae20a84b907620d846cd8edc94b734dc00383791413166c2df49859f1234da421c3b109a120fe2b6844f0c911e6e14b879b068920a641d88288f6f3d547b9453990b21edc17140078a72001a416c7c71a6114e60318cc500ba14e23fbc5b90ab91f1e2cd8f9c8ec70364225803101f107660d081d88a8b143429b45418c561aba29dc02300d914e60648c5488db33946968d3d051609a4227899c800f34dc0038c5502c205542cd839d06ee11bc6828d350a7234b403d846d007600dc01a8d3119ca325c19885411d521aec2e285750a7514e66968d051a6a166c1ce837708de07ec0398d290526015c0ad8ce50a72) (ReplayFast.packedGroup 6 0x14a27fec3210e4a28040c54ffb8b3e1aba7fccf010ce53fde04785d9045d3fd617b822a9fe710e42314ff189be18ec3834fef8c761f0a7f6ce4f0e0d3fae3ac885c9fd31ee442f4fe78fbe11426d8c339091e36c27f2c6890e493f8e18f8fe18d021c927eecfdd079d05ee079817a9fbf393c3924fdd8fb21dfa3f6c7ed10bd1ef63de88529fb7085c2f84fd988ce118c7ebc04510893f562bd866f1fa7155c2f84fd1823619e415b4fcf83ba08fa3c5c7670f1531561ce8c549f5315dc7d44ec79f2e099c7634fcb8aea3f2a7e6c0331f2e39ac7be476f8aee1dba11ec06104793f2e2cb86e50b813f26287872e9077018441d4fc78aae19ca7e2c265036133762c28cdc9f8718bc12e4fc183d638cc7d24fbd8fce11e27dcc04106bd3dbe2b2802a9bbb161402383648a97155c2a5867299bb011c1b14c899ede06da1fdc57107f5036e06d8c8901aa37742018cdc9f6f15dc1cf8798992f011464b479980821e623e9c7d90fa53e360fa8f8c846b102411a4fb18b2607627d3c17d1e91337606d8c89019233727cbc2671f2d3e7e2ba86e50b7d3e662b88f089f2f15bc0db4f95821e0a227c5c3b30bad3de612882b69d8f3b1c1614f6f9ede03e27b9c44b1f393da62cd83951ec138460328f8c9c1b0e541b04e058b5207aa6fac417078e0fd44c64db9806209940db4d9580ae0a547334d698b06073a6a5c25106460ada690c4b5091534061868e46997b166c2e14c25821e388a611c13301cd282621c8fba881f00cc2b883fb04ca06e21fdc44b068d036e0aa80da83ef3b1c16340db9a423dcc65e8035081e3374029805d03ee38141ce87691d9601ec6b4846f0406365414a81d50f3e0a3c06d8f7883ef07dc2c58e0d08023e5a0fbc40f07f628246b481f707363e5a504c46f00ba308c4248f9487f734845048d6902b6340441983fa98470de47b44a099a42103c66e80531bea07dc1bc83971b720cc42b180790ef60a440c98f7883ef01747b98cbd006a37d4416807b03ee07cc2888d951a96122c21c8c2503e6352c2b281f71b2a1b3c01a8a090b5e36e41c3835f07c23772504c1f71dfa1b3c6ca440f9ee632f401a8059081e3e6403d440f80f237d47b98cbd07f6103c35d86cf0d9a38147088575141114fe2cb85be881f00d4690840f0a7e1ec43d78eab1c4e3e2c6118e0503f635a402b81d49847308c6a54f8b80b20a4414a8d690ed208f47ca8e048a7f352c29f82911f160a5470281fb1ad13e2e15f80590b56081c11e8f94984b20847558c239dfe3de229fc2c304ca3de2207c08500b2309461181fd03e608046ca8d691c0a015c2c7853f0d9e389c40f8efd1b72161476083971e1a10242078eb109e23e2a7b9c0c519ba034c7b94f9d8ae23c0c73583469f330e741cd8e051f2f18946ee4f958c3638327c6c59d0af23e267d281eb039e38cc0e64f838b0a073a7bfc2f1045d3dee2c281cc9ed30e5c7b4476380620cc406c88310ec53de60ad8d009ee7100c6ee4f6f9d021e524d3c2bf05720a544d34f699b7237d466e80550b1e05846ca86cf1b0e08cc14a8d0102a234821fdc1611b290fd61fa84b907f508f611e85a31d2920ee11e883a9ebf110c31980e69eb719342ae4f57901214927a6c5251e4f1ea44054f2184a20a1278ac2590ff13bde10d855c9deb12fc26384149dd711d43464edb88c20d9276cc5510be13b4e28c81949d53165c74cc5730b813a5e1d883f09d070c9c1814e7789da1c5272fc0570a7d1efe3e88778854b0a943df4e4d8c62366a721c4e908c938b631586d91b35386e27583f09b0f158c36781da9a83158436585ae9a7f146419281949a7b0b9415e4d3b807634e62bb83609a6b10541d8808901491da60fd87689a63166436d85409a5b119426383f29a530ec41f94d0585a60ae2672c36106be16042334cc58afa3cc264bc4611c55315602e8eca96df146c0ca4b6d876a023252dc3231c9921662b985c2909f01544c248498b420dda423c6f50c561bca422c57d06c120f61dc801c9077168c0f548319d020022416c5a906ed20ae26d8eea9037167c7bc4777872e1dda40cc59f1d511e6e028879a902706a474c48118e02386a399c0570e65201e35e8d86900b067c76c48038df63bda256c505095905de0b28176830b059c0c2418b82ce062a385c6f70e1506ce0cf81b28363067c0d841b7833e06da0bcc16502f105ee0b2817a82e705940b9417582ca05d21a0c33106810d0e198834286930cc41a4418d82ce06320c4c1670311061e0b3818683ab06840ea41d78342075a391c6f90e451c9637c872490031bdc72f47078dee1c1a384c6f70e111c9e37c87268f7f0e04769478f8f7e1e3a3c1c7bf0f051ee640987b88fb7204c40847bd90261f6a3a6c7bd0e991d4e3de87528ecb1ef43b24751900e1d423bac8070ee91f6641887d88f9f20c43e7476790621d9a3e6c8450f991eae42287aa8f53213c3d442e3909e0b8a3ebc84f0fad1f4642c87d08fff20ac41e47a790761e9a3d2c83b0f491d2642387488a8f206c2a347fd9032151a259c80509651fee3ff84b28fa7200425947d18ff612ca3dcc80309651ea63fe84b2875f1f4c1d747a78fa20eba171c7b905c508463d382108f4b1e94108474d8f520842004c74d00111d263a480088ea31d4400447538ea60022413c5570be520760d38f4c8ff3))) (q (q (ReplayFast.packedGroup 6 0x32e0658b15161e105c17e82eb166f08ac593c4cf02d212f40b780a9014601041f840cb962a2c3c20b84cf02da12f40b7803f164e01740318aeb01962caa593cec107e23ca258acb1501a22baa58ac0c71656023c58a4b238a12062a58ac05900ed2c16273830b0e112bf60348e04958f2bf456380c3018e2b7a563cac701962c1257ecac915fa03445914b0b82d205ac0ce4831906203e2581c90517852bfe3ba87a11ccd241602e887790ee2f840b4816b085a067243bcbe100ee2f0c48283a100e621da482c16d02de24144c7c54f003924160b6816f003a01dc17e82eb034e156485443a18afa00ec1d08b0290ef0bf41758905034e08a443b490585d60bf45e18b27007208a45858b37006e007c0b4898f15fe2cfc5a28f6f070224143cb80931d5e3e624c7c4cb097a00dc232803905d605a417c898f120a03cc58a8986966f00dc01c806b097a132c5b38b3716e21194225898e964f05b40b7801c961742ac65e8b0b17c2101459350ab997a2c2c5f090ab08060bf417982451c0942ae17e82f3048242ac593c0c5164d32f65f08bc300ee15cc1d28cbc97c342cc85a8b0517c242fc41d90b0a17f2f0c85981a902da05bc039801c97c342fc85a8be10c362f6285ad0bf01a642d285fcbc3216601dc2b981fb0b3a3e9417982f918aa0e742e290bd85a642e609f869f056d42ce85690b301a642e285dc16d02de00ec00e50b9a166033457e50b78e6a1c6285ac625161542ce58290ad2163031459150ad85fa0bcc0b7816b0182104412050a9845217d2853c267130d429616a8204a13f0bac25e85bf0b86427c1024bb5a14a2ed41bf8bd2a14b0e0c1c48bae9ffb14247fe4df5827e058a5e1cbc3158e37d40698ade978737d45e14f7188062c9a6facf71080637d27b8cf71158d42861348a0ea13f1bac37487189ee303142018ac89beb03240678afc983b186c5774bc3819e03545824bbf8ba23c6a5ddc57d16052c1e2c686c30b5d156e0b6816f0ab52c0e1ef8360960305b40b78f7093f70a5c4cb444f88062caa03bc077213e27ec57582eb05fa08bc2278bbf161e2c045ee8403214d2c060398df493f701dc0678b0e931b186c60e444f961e00ec8504077a13e0bac17e822f099e12f44c68bc3089e2c0401d83f913f601dc8568b07074a2eea4fdc4cb097a00ec01b8465099e0fe401c844f16060f2c4fd89ff214a2d141bd8401168542960b4890f05d60be407989d9162b05841424b0380762c0c583c0d3175d2c0e20280c516412c0684f898d17860bac17e822f089e2c0420280c515912c063118ade889f133c25e8ac7007600e401b83f90c422c2c2278b0121522bfc58184bd09962c1c232844b13fd2c062cb83a51f3e2c5a227caff16022c0c17584bd05f2132c58a828d08d6113a5e1c0cf131a2f0c0648afc978703542028b0496230324591444f889e09b44ed498da13e42944c6861715de00ec5e1498d85d60bf411784cf097a0cdc1fc861716222bbc1e5807313192d9e5b3804700762b425b3cadb00722d9a852c617214942be2018be0a10f140c84350ad87962632852c0cf1621427e85282eb05fa08bc0b682f302de00740d48241213d42ae0b7816b0181429617982eb05fa08bc8528411047e427a854d0a907920f1458150a9960a0f2c5d750a7818a2caa852c16d02de428e0d4801ca143033c5754bbb8c422eea84fc16d02de21fc00e480389e60c44401509d83ba0b3c106509b821e0b540b150998afa15ec23150978a2a1a7c0a4848a8bab1c042ea84d0a12b06ac0d4823ea127140437c816509b61ea2848c6550cce1572847c5011fc23994292508d89fe140454f508b8aa615243394fe1863e3f82844ce730a4d02762c08c9706c602740c044c1898e13042455087831642167488524a1071404281897ea1030cb43a2507f87620fe283ec37f06fa321283dcdab18de0e2c6db41e383c60ae283cc3170e31411e27d9046a0ef041c14550758b060742839c1df040941c63078242a0df0cac123c6970a261cba121c24705e2090a836c5110266122a835c6970f6d41a60ee82b8a0af1aac82b5067821211923a5c1dd0e960902820c67f20814196287873920c70cac39850618d02297a82fc4d91001417622080e6a0b700dc03d5059896e122a81dd03b10a1415e09f82b6a0ab0c842848726a0a70ee4046500581d240127e3c57b1f8e17d27c2c5531f0941462718708a09f18c42224e9d815a3a72826c2e905ca0b9c0ee82410e520ad2825c4d509361482824c5830afe1c727f0c5011fc1411e18b8e7aa08b077c00e504381d2114a820c437092211f281fc73b0cba1c6281ec50f1d8940ee3ef8454a073079c7a0500f8a0a403a81bc5d10af617c281ac8551fdd40ce18486430e0d40c60dd825305093f7e28383210cfe3f7c7f7502f84260cac122502d90760ae2815c1bb050940a61288288a03f196c80f50278afa0d8a812c67902360ae2811c5091fc5408623384c707ed407e18a873b203b13b438c47bd8f7a0f3280dc10f08cd063618e8507024a1a0c0c6829f20331eb43c450178b020d827f5c6810e4a3fac369501590ae1c9a809c43d01cd1f8e3c187e2a023387c383500f8cfe1c92806c1070511402e386822aa01306ec143500786e21572802c6390511400e030801c9fa715347e9500190a61f6c2904fff892a) (ReplayFast.packedGroup 6 0x10ec23150fb842e3e2a87cc6990f6d43de71f8b9aa1eb10ac77950f388563cc2878c4f9062602840ae8180a1df0c4c0508e46a1db0c9418150eb842e175a874c1250a0e0622873c4c707e141462f09050a1cb043c23450e38cf21bc2870c34b08d1437e2ae90cd03d20ad286ec2f704614336349869d0ab9431628884149fd7084c1154e39863e3faa0f7c6f903dd38460fa8e10854b0e041524d878702361a04ec581013933161d88cc4961f13fc71c4395961e0e5256dc56115b52b5e2b78ad6a0af0c9c82b506d888241b2833c43920cd4036187900ca0130c348044fc5805e3f127cec0331f39430602a81d88423068c108474d83461d323d2c1a30f491e9e19987a6875f0ccc1d750ab8a1243327f2c31f1fc941e628690c4a06714348554f9986223e62794c30b1e513c2628b8f089db713ac76d4b0180ba2c027d4c4df20653e3e2cd8fa89b170e0c7c74d899b161af436286c31b112c8628c90c084ef15fc59040dd84ee0372579c58115e53dee0238f7a9a7713ec83c43a3874634ea416c06910592076023881ca1b71bec0b483170e3a17a42f184d1087e157286cc3211c3a215c28490cd031219e408d848aa1af0cac30581e11cb5435626b90d3883a149a868ceb109fa08a2867c5350865044e0898180a19b0c8439250058616139c71f8e1f02ee40143e150cb8622043c3348288a19307747a04fe58a0a3f920b9c0e902e5431e28783270e5d43161d8842d082902761ae84f90139430e2848e1d10ae062414c8724973713945cd50c1865202fc0ca50bf8b4a12041bb4cc5998a0fca85ac55d0dfe095471850b384a63dc2858d06b215f1d1c74250ad89fe136c2924d3f829234fa855c4eb085a14da777ceef031140b6178883185ca08aa03fc51b065a3b141698137205a2cba014c07f005220c2854c3b109ee1e8c2f78e6907ee08b42c080471d7a19a40e750a38a4a428673287249c73123471c4fcf86463f3a84fc51b065a1cba80dc4b5097e400e331901a9f5f04dc19282b29f33197438b4f7385ee0b9c0dd822a9ee30904122808520053dbe1868ff5050d3ca627381789e13182434a872a9db70ec421683f69d3724d40498a749c1b05e43c188550e11381634b86ee96df2dbc20a4cbd808a117c8134c1d8bde1c6a5ddc32b143d2ed6301855c975f1d740c54b9b812605e25b7c0631e712d0e34a8fae965f0cb45b74b21807e08940e843e987b20fa42684b1b8af62efa06ec0dd1f852616028898496030e6c59f4af3808a3b6a577cc550a220e742bb8f0d1a7613c421c8842872b15dc1ca8e0d00d20d8c7658aeb89e20ec450446b78af61ada56dc58d0d7a16ba56bc26d036d2b46136899c95970d2c1d341db852a076a564c65b0e31263e1ef85f0898b017c0a643fb87f613144c78adf15a20334564498f95a20bf41798e9b131e0fec2628b0300ee2bac5778b2f0b3a07ac0fc8b0315f22b5c7db8adb0b3a2b8c17584bd05f2132c5878399007a3e7c5658465050a2bcc22590a095df0fec2628ae708023072575c98f07f6131403b8b0307ce1004577861b15ce0e640b6816f0ae6166c65e80cb003a17c40d3909e931f2c0c03b800b131d2b4603190ad080613141fd8ae316062b7c587801f008200f401f8adb15962b441bd8f72898b2bac0b6816f1602428c58090ad160221dc5758077168613141bc8f2907da0ef44c78b210a762c6a580c071098b2c0c57584c500ba2c02262c07715d62d0c262805d00f62c3c0b082068a7715c429d44c595d63ca403b816f02d2028c2f385ed131e16fc5758769099e0bf426282f3099601741bb90ad047e10543088697170b0554245453b806614ea590cbaf019a2c8258dc007019a2c6a5b8c0330ae23c0a588c06321590fee1fd8b111606263c03b4b1187f62c3c5b890ad16212dc60318b10968705a40b7822501452cbe0fa8b2a96230354588453b9e1239ac781439f873e2eea1fdc00b10ee2cbc035807716e2074c65e803d00822e141fd80d516850fee0208bb500a200fc00f853b0ec239e406a800707f62f4a5c3c5f1013e17ca5c2c0d5175d2dc6597859b001601dc2b982fd098a0bcc2658b8516e20e647668e9f0b7e1ed434f813f09152dc65c28b87165e166c0058877007e00f4020807701aa2e6c0fc8b7117d936e62b88db897372ebc5a180071736103c5e94b85965e01ac03b8cbd01aa2e1265ec59b001621dc01f8573073221642df82db04092e1e65e8383170e2cbc00583791d96166c43b804100ee15cc17e82f305f22ed474f88590b7e1ed40fc90b8997b002c43b8041176a100c0648b20965f2cbc06a80c91ee22f62597c625197a03245974cbd882210045884b2f8c36133c26284bd099642bc5974c898af617d2607c39317752f861c98bc297bb3a1c3844bc387be3ac2595c03f16552dc62b986eb0b812cae2bf822503992bae005803510ed263e1f38f28889f05b40b7898e819705b40b78559003901de03b80cb17ba113c1cd8aea931b15bc1368c8880ef2634575807700c60324595498d80ba01de03b8c0f01962f74200898c96cf01041f08f28962b0bf4175816902de0294054803f045501de03b844f15d62c5459f444f81962f74064844e968b05b40b781a7007e007259fc03500f52c5617e82eb02d205bc1008877045600d40514b0f82da05bc0d480690039)) (q (ReplayFast.packedGroup 6 0x40418689b30376289c7f5870d0bde179437d81eb02d238cc33386550cba230c5508a8714ce157421090d703c22a9410386810b6a16642198de6a387165c8e241eb936606ec08082d5118624f40f587a320120a2c543825501d2043c21084e50126204c548877f0fb2470c2ec85eb0bca0f442ae833906d229ea8e1c1eb136606ec16a8f6ea35b1a0c796c4371ddf141c77741eb936606ec080830d1e5a17bc7f581011e5a17bc1868c1d033a470c4d982d50df61d140f591ac9e5b067408088c313660b540dd8f2d0bca424451381e10652396c2cb82069e5b26cc16a81bb061a4754142810b1e5947567b989b2a29b180c8a651c393660b540dd81010cba40248a2828b05de094c46191c30339474e79c800b1e55470e0a791c680b3016402d823ea07304ec81c427585ee09d41154ee7a13e02ac2cf8ee6a35f09145df823ea35b06ec1868f7304563dbc14282170caa199c0ad8205041e16746fd8e94a3330d946ee8041045145c618681c5233145be2d18610a2c7145c398872f0c061aa28a6c6092121452633c811b22e1204e04981748203204c08082ef15460c344d981bb229144fe1858b9aa16b19fc7fe4fc1861638ba718c43f0d2219448944d01a24a157258dc6e50e790406080881385aa26ca080d16f1186289c58d86fd0202079c8d64101944e2c6c3078aa3144e45bc58d8213048a204c4bc8a67063a46bc54c85070201204e37e88c302d6204c71881df227e458c49e4b1b954a42d44bc8509064245bc513821315460c345858101048a17ec2d1860720aa3f0442d854d038e3404115893d163641da080c979118602b403080b703161e1c70f8d01127a458454384e30bc21c1431c91c3022204045b550b5a2de289c85a81dd136542d65528a67063e289c1098aa323a209142fd90b515421a04391885b1a02453285aca270426474485a8244a35f3c64289874720c545be5138e5b235e25e4307916ea2c30c348b0516f94022a92890c3210a1245bc82a50b5918605ac59086070c1a053c8aa90b49f83448478d481382d6084c37e88131c663f0488b8065165d474605f8a2694030c845004d01861634028e7c251056546be5138213235d473667180c91921472e19c8d9ea27f0bdc129913ea367023c8d94e0d8616139c7065143a2863ca2385c8550e15472642b8fe4a38f34dc769516383760c34185916320120a1431c80e90f86394c717516389ce0c2c17b8f731c7a17648b151c58b323b128e1c30d05160a240e29122a3831a047fe51bf85ee08a28c3d187194146f62cc86b0a06b0c2c7178783206946ee22284d0a373145c7848bb50e6146de28383211fca04948b7427384e60c0a8dac0e902c520f628c8d37032a105409a883ca3671d6c7944ff786163fda8d8c035045146be05f823ea35b38cc8a5816f07f62c0c00e85d9013e2c52500c213047e396c05685fb14022c8a8d5c1c71edd46a6122823f0b46469e02d8fa4a34b056c14251218dfe448289fce3d012e44fa8d1c01d013217c28d0c6ff0ab9467e1078207233b016c7994a01940241528cdc4491aed466604d8228a20713d4881519789c60f243845195814213e4798518d84a2457471986ff231940862789020a3273c7c324423d8a360cb411e51918d563b128c7c14f164146361288e3306461c0486f518b8cc64626087828aa1bb0c3486e8284a30f030c63151858cc2070c145518386ea00728c0c21b224945fe1db86030bad45f602080a283d70c9c18882cb04a205ac09b8faf1c920c0c15b85a7042e07ac8489008a2f71edc88d85a7048145e60e0828aa2ef17a438e48138656182c12085a7220908f6409823d220945d60858284a2e745a40ce50b385de0bdc8595171a15645be50081889fa342ac7e88188a2db12dc26383f8a2d70554597819c9d3b415474e8b22a2d304e45905167a26a06728b2c3cb1ae1458e0478e0c9a03387c71f84e71e521c2404785d91a013a363078e8c9fef387c71f830d09ce4014794870905ee3fda8b0c10721fd457e38082170605457618681c70cc20a1a8adc13504c5456602c807aa1ff028487f51578ca20a228aac1c70cc20a2a69bc0bb1a6d454e21c8f50a2a3139c384514f849614e287cd0f9215d45360cb893c96d702f45b5514b82da094c7185149a0120a1431c80e9020e24f48a3c4e70616450c0bb512d817244b28a2c1c502160a2a899cd611a320a546c241eb9f5e04dc89981eaa287394c3e15141838a3caa89fc09b003944f631c8706a27701940f551398cda0a2289bc1010222007289ac1371641441e27891069e770c3c79d4d37816a0072409cd37102644ce0308b2e847b08f44098065032944c60478f28a25f0bdc1748286a25b02cc00e512b80f2082a894c2550c6d449e143828900860732746c32b1d193c6634b8f18a24b0edc2eb512384a60072890c30d1c62392412a855ca23f13c41a590e708c544760ab8b20a1ff13e40c046a98d5243fa88dc241222e091288cc6fd1dbe13442d2863109021ad2593c2190491133e25e84cf164e0fda77bce491dee0c0a88bc0611f4944560ae828ca22709541814ab3824a06124a7c94f17362aca888c54d0a921ad2887d0dd051944361818e49042e1572885c04106c94426318855ca20f0d2c1f851058a360cb47625103822a0602880c60b0ab943fe351855ca1fb) (q (ReplayFast.packedGroup 6 0x2a648f4884b10ae430c7f18aa105b61c3a8f4c313061241447d48a871522042487f470f944e04045238bad0e1e212c70e8857164642ac82a80ad019219e42fd824318c607ec379470f861241447d4870ea29302b492350c98646077419085092192452415a4c1d862a3072094c19d13e604a47468a26a3a30c543268718a3470c5418151a1880a3cc2874c35907e942562c08672a08b15fc2f84271860e09c49114f1b8b5a2a82723c68309221b526d8c5e50bd61aa25c3c6971ee92976307825a94b317641164a578a2e157435486091d89294618590e8825304a45524a3d8c6a110412e4129825226ca387d1e9152104a6094819c8c8f291c55082c114cd11b612c82b488d707741918a0084c712d4236425b83ba07c61918e5a825b098c096412983e2289c4f98129062a02fc12d426381a6035461d425b84263f3c3a18329164205543fa8a670d6611aa0f8ca2713e6191c094821304b607c40de91d120a6098a0f8c9f3144e0ca410991d103e1096e111825a8c8f0ca405f909484b702fc12d462f99aa032463d425b84260ca40f8c23f1642055c0aa87f5041e16f4416412993e6289c0f88745042604a411481a7226a06fc194825a825b32cc0678c7a825305ac513832913e6084c38786fb060607c40808745183a04b42f59135017e3a2c11f8bbf0c6618bc590871902aa13cc3fa91cd0252191c51e470f944e0ca44f9821311861c3c7f580bf1d1608fc2e881df164244740aa812f041e15cc5c391a28e1f27cc51381f10e820ca44619135042606fc12dd1d11d1608fc0f081f304b60ca48fc86330fea299c235c6472399096e194816b1f22468418141f1944e0ca40b589f30426411437d8e4903e2391c11485e50bd606f405f8e8b047e096c78d41f1820205ac19482130df60c0c89a8e49017e08fc0f081f10bde17942f582770aba193431a8633164244740aa87f5029e083c37785bd0e1e13f42358129147a296452b8a5d14a21a246d84129927a04a43bc885714ce3f9454c41f184260ca411f816b0df60c0c7f581bd03ea07c40f9923f0f46029400c825d0c661bc291fcfc301ba03840b15045a47e27cc5138213045206f40df81a71c8e0ca40b591d11d1608fc5df825b84b6411291fc8c30e86289c19489f3042648fc05f8e8b047e2c84303911d02aa498c7f5820f0b7217c2931c1bf03ea211c8fc523f944e27cc109809f0132098a12dc6ff04b60c0a131c329164202fc11f81df04c53a7600c800f0149253e70e88571d3904b67f587171cf606fc317923e82530c1c911894e800b04b40028128a4c3196c3d1525f8612414292ed2231ca63ea292dc1371da549660de8073041d495e0d381a9040d495634f86f2959313cc564427181e609c2929c0350149494612b82b69ccf163c7334e2f90961de41838e2f04c21f0a922ce1d10ae2c8c82a80ad2489493e03c8162a49b2d0c38ac4f70e29492e01e803502c5492632d86eea48f046c33c85fb14b549162fd8248a32318ac35847158bd2196438a4f5b864e464238dc4f70e361c642f185e91eb5490e2cd855ca483196c38a523f89e619ca91ecfcf05ee432280cc30b203148ee12b90c88ea703ac077875280ff1a6403f523983ce08fa154c2a9047d48de1098e47045600fc0e7c579039d48d612c864f0ff140be307902ea467387442b8fd105ee3a72918c13f15fa1daa917c579045948b609f85111ee948ae32f864f220148a62ba8674a22f167488b52278a323dd2912c65f0de9488e18384e101e605da728c30b09ce38fc70f8e509d3b0c8474e50e9a27e394c8284f83863a43a2728cf291ca21c22032c32900c91eae0238f8284df1df43d5826ea03338fc70f8e2f04d21f0a14fc1250a0e0a7c80c8188a44303845904e638aea19ba138ce6304e1487e32f855c8e17139c185870b1e512b0e117822b007e35a2325c03f007a0a12323c6810d122b0a29ec64b0a7a191a880c605220148761b38432a16747e485951278622449c38e521b8512010c1435175838245d290cc5090642062290bc32121852c8e1908b22a42b13c41fc84c708d507360e6803905092c9e2cf8b270039484e28d80bf16420ec430787b72423105421581eca41f15e42ba828aa41b17ec0568242a4171dec12152098aae154435a520786963a220e4c57b0be5044608881c9051548162d386b4a40708648295201835606a412051ff876e28228fec5131d89073614291e3039941165b5823f20a641128fdc2510cc2194486f4f918e023e428fcc6070c1a15728fbc43909e20d2c23141478aa217ca0a0c14702820072032c0bf164247cc032823e820304044f951138dfe444a8fac03d007e0a2a8f9c245047e168c7d250b78622197485b4ebf89e23afa8f8c32d0a363b142448b2e9dcf13ec8238ee70ba202aa8f7c65d0e6a34ea8f6c7ed08f147ae22084d0a3d32bac54351e7a27a0a2a8f2c1a7035a0a1a803c415076e401a79dc6631e75478633184f523c13f4628483211c3a215c7e851e3850a160c144419183223aea876c25121d9478608a8e22a24f0a1c2bf9126a3bf081c107805b1d2945e60859178a3bb01047a451db8d320ada8eccf3900163d228ebc4f107e147562d286b088fb1a0c21b8491024a11f2385c7830e1507ae26484bb08c904064d982d503d604044d991c5837641da080c9b305aa) (ReplayFast.packedGroup 6 0x15cc2bc85b70abe1b8c36d86df0d764c8c3229325191e3164631853d80661124133853d1f2d4c9636f86db0dc6157c2db85790aee16e49908573264631bc322c3831a6636fc6bb86bb004a099c0db8ec70f221e541488e27106a19142a181ed0ef6355c6ca8d109e3f3c7c0db5323a646322c1c18dbaa6471aec99183831aee36fc69981ed004a34447638291052a1dec6ab53238bc231646478c6f089239ae5b880331cd54c862dc85b713554c7e0f6877b1a3a0a546b2519ba336367298ec0e908d14c6e28185271cca42aa98cc4c70972118a98bc4bf0a6d4c566e28ddb0892368a987d30f1c252cfe0518b3e99d709b40ad8ceaa1431404850531389e2118a0dcc1b906914c46416869f0ef539ae735834883ef1aec7098d971a9a36ec133803303ee3e5a987cdf7089236ea29ecf1f0a794c367398522a13313a47114839a13217c438088389f273f047c981889f2b09441658f94a1670954859530b8cba4b5a926c7352482427c2f1924ca4db1cd4936472d86561cb2984c5e31f154c1e2f486650e394c16190900ea60713fc24a8524a0773ea4321903aa6030c1c0bb447d8a0e11f2409c4e5102548ee18a923a95670c7455951cd859e47328bcc2d522f12b5e0178ad6a40702dc90151818c0e460297fc2fd07f61764175822ea403009400350db89f6436a7b8d2011ee1269e08d89a683270cc40c94bdd89b22f7297ec31f142546ae2ba91aaa02b140480a852498fb26e44d191b712c1319e633837d18f94bee1438c9705094be617282b6a5ef25bc7f2897ea5eb0714142518b85b2462a979c9f9211e2792611c0fd18454b162bb92c49307140428184ff13054bc65098a2d236e2892977d2970b8930de06480c5019a30da976c4c3099a1052975c80b0a4d30d606a80d318694ba603383768147004c00580a29d233a4429352e78b521572972ca95091a2a72971c9e5236e27c2680c1ad1a014b8623384650cd64b7e0208360a2170fb48854d0185ee095468052dd843a175a93ed27d25ba03546214ac195820d7a96ed27d199d4b6e2a48376a5b3131c25c8466a5af0c4438e50a1a142149a80ad01510114b5654092d389322a5a92dc32524b54b4617782e5050d4b3e00c800f014d4b0e0d392c2a2830c341159141045d4b3627d871ca5970c2c4fb5103861e440a3fcc2550ff14b261c28d9ea1db05ac87652c7844a41da962c04106c54b0e0d5822aa583135c26a8a829847110461152bf827e473a95eceb106ba3b942c0828aa57731c40678ca8a57315d42bc8286a56f135484752b58aee0d8a959c4d909aa2a52958c6810d122a6a887c94301262a3268dce710e0d2b163418d1a928f136c26b84d5128d2b06023910e925f1a044974275861a09d255ecac1092a126c55e4ac1958a123456052af986e31d41e58c64a55b0c44848871ca147140485151bb84a60bec12a91baa52f069c94b475d8a061d740c3404983820122955c36100221572954ca79093e2a6a611c25318450ac61588242a54b3ac4952494b89b2136c26b894aa54f28845cd89148ff3195c3fc52a588ca0a0c23152a3801a002c06052a1883e29d2886c30d22194a7e3ee8450a53b10fc350848aa537136426d84d512a545968b28d7ca53329ac7c18a9ca52f06a410252958afa0d72885c57d22154a4e17782e505191a8e19386a308d94a4602e803900f53a467488188a10b140c8428188a51f0a54763528d80724562741c6fd04a23a0a945c18f02c54a2608580fd1a6d443e1868041008a443a88ac30d038e15d41158f6f05ee445293bd2771536126c547528786ee154c222528581fa042c5b54061890208d202fc05f00c2473a941c09312194a061fe8a08a4ff136426b8a8aa24739248918302a4fb03240668c70a4f7154c2a4866ca14b06ec8525279a4f22a4c24c8a7c945f109420f8a2ea4f3127c24d8a76956f136426b84d5156d49de24a848d152544e6144862b23c644e293ac7db0a5149ce27f8478a4e3488c90fcf931f05193e327921ea4df1054268843b23f149062799240a4db3c2428b926d0bc63ba2936c71b249a0b94397515189e61c8438c4a59861638fc70f8f2922a2023c52c526b8c7e09c2727ce4f0e1149a609d81e7057104a60948e85144d499e08481809cbb15cc72e52658c161ad2931c5830cdd419e27a90668f2701b43c98f02a30b160c33a44c5a47e1312773c2d723090ab619681690dfa0c5c7248ee681c30ab40705187a30e3322923c0351e5548fe00c80150181442688484d0a47717ac32c871681c30384319825c853f0c7414f417b860e13840bd52338af619d28e6c131247543fe3318f9493670c4c87f4129825226ca89ec11b0cf202b42fd90c3898247a2089c4f50626026c0894f1b864648ca71cc51121b12a860b48aea8527068414981d6909b44f4377481b8882039c17d84d08f5b1694426470f886e0ce4228429d8a9215fc8ef4129825204043878d3b208e18e42bd90c3154a291c46189790a120c8491f8aa1144e27cc2358a670c8e09343408e391ffa42ac78d80ad10ba29ec3d68079053a47340e9862b1036090a91fc8c3208e34ec2bd831709f6040432682db144e27cc2f2855d0b660784106820704ee056c0c051e9a43a4312861c19702511c3e09481690202065c5528a47154625e42848321144e27cc2358a67236e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb42ae85890b4220d441bc61b178920d62b1861b0b5e1b14615482b8c36307a3aac57f0b061d542c7876f8c422e323aac6211a823082371c5630ac22f1a324c05b007207cc03d456d8b0242622a1c41d0bc22f72243c4490ada1922206c58f0b5d0aa617b82a887bb140c5ee43a58b8e4c843aa41f7862213b481f41b99c7e387c3ed882b0f8500861d88eb6802f15c40dc400380561b8c36d86df0d760de441b8017000600840fb820103f635846ab8d6f1aca34ac2b6844900663e5c62a87950f2e11bc7538eaf09460d2428e83bd086507de41b86e3252e1b7c36d802b06f2005c01081f707ae06cc2cc86bb08060ffc1d28c8118ba1dbc57d8c8f15f220b40348c5908920ff423786910d3e120479980331f2e157426891810f2a0f8c75384a30a3a10ca1ebcc6f0806032466640218d761b7c36d86e3005620dc00b8021000636ac1bc8403199a0f5c0648c6e87af36fc1008d3304ce07b468884011df6164c6de402186f207b435d86df0db600ac41b80170dc6000c0108383081a0f5c10083dd18a5103635d86df0db600ac69383dd852a015c4d181d487af1aec36f86db005620dc00b86e300060084224856d07060f5c01982671f2e1ccc3c887951a32389c41a84030c92330c2a190c087af1aec36f86db005620dc00b86e30006074c5bf8d0716fa001c62c829508060ffc62a84010d3e12041fe82431432134457584e923d100861bc8db31bfa37340108c8108060e9606483a4804308046a2803303da4a3c68e400386f2105c0fb820103f631540f6846f07ae000c6d98dfd1a8a3474019829500ae3e5c3c88e2703a9000e1bd8dbf1a6644cc68887af052a015c01080031d8d0f5e6ab837b1ac9005e41b86e30dbe005c1eb83dd081a121c6b281fb01aa3202243c40d06f207b4243476f840207d462e4487890e07ec5ca8aee890f0e2462e8ee3072910366b081fb072a010409643dd87ae005c41b86db0dbe2cd41ee840d17da30245be838904022be2206c6df0db6005c1eb8b3507ba0de40f6889900561aec2438dcd1a8a3374223873304d233ec22d876f081a18746fc44878dbe1b6c00b83d7166a0f741bc81ed113200ac0d985990d7621fc1c48007034e337475884470e6609a467c848706ee018c0648cd490ff0f5c57786df0db6005c59a83dd06f207b444c802b0d7631ec62c8cdd088e1ccc1348c4f08b62412243c691090e21fc2ae490595de1dbc206861d19191cce14a82c30f5e24147138732966b37f46f28c2f07122bbc64743dd80561b7c00b83d706f207b444c829503661aec133856f07ba0d8c22382c3120b1ec43d78f251c4e4c9a44ccd191a3a2d841c48aef18a521fe1d9845e87bb007c76343d7802e0de401581b30dc61b6c2cc86df05da1bfc3808c0d18622fbc2ae8389034e06a48f28afb16fe2e5c62a81ed04ce1a7c5b182951131005e1bc81b30b323edc201801705ea0bb437f82ff0e0210042ae92ab034e06a41ef8231049221fa00bc4031f6e1b7c00b8b350192241457c439f808a034601d8162802f0de40688395002d0346577837903da1b8c771401787fe07b40d986e30db6166436f836306c20e7c1ee83d708be388c7668017080203425d5c77902ed268e3cf8ec3058920de1bc81b30eab16642e1464584ca099c68143a599b20e0c66641f783ee31bc640837b18f507de0fb8389070636aa0fbcdb306fe3732068c4f10eda388c25f84c9087644247c582f705e20acc39886b880571b7c3718bad00562eac0688aef18c5034636f86e301a21b7c371802b1f6e03546c240d180d632848c380d103ed00ae37186df0056318c06480d5199207de2018d84805707dc37186db0dbe36746bb856d1b1a466c0d98599074a36143228ca1078e0d043e4875500560e742e1402b840200ac69746458dbe1b8c0fb86db1aee36343228d971b3a20dc69780331efa1f243aa856d036e367441b8ceb1a5d20de1008b2a8c8b1b7c37183a50c4636121d2c1b30b320e942e181f70dbe1b6c3718d8d233635dc1008f9d1a5d07de37186df1aee36340d9859906f20e0c1bd8c631b0a100c0f68cc91a1a10040298d990b8608040fd8d2f1aa63ec43ce8eab16e106ce2bb85730af21b8c36d86df03ee1ec475581b31b2e35346dd93231c2506ce36f86db0dc6157c2bc857726424c7c0fb87b11d5619140d98d328c8b0dec99541b39aee36fc13381b283ef4c7c32293210b7215dc2bc85b70dc61b6c2cc86df18aa1a7c8d3932d06f6268c41b875503ed4cb60f686bb226735dc6df8d331a2244cc6ab49a3a63e4c842bc86df06f6268c3c881f783ee4cae5b8800708024c3e30b8d4e83ef15dc2b985790dc61b6c36f81f693474c8498f837b261e16642dc864518aa1a7c8d385b70dc61b7c4d15133852a099c16149a383da185c89989a31a4a100468c51339ac210046b649a383da268c14a9133265310046cc530f9c4e16642dc864518aa1a7c8d385b703da15dc2b985790abe1b8c36d86df0d76365c6a6930f1ad6384c6918267264f19242a18d94a64b100430b8df8a63f1aec36f86db0dc615e498f87951d8637f46c68d4504ce0b1a98fc6df0af215dc98f8db2a64700cc7cb531f96e23512322c5770dbe19146d986df0c8a320436f86e30b6e19146c685b90af21b6c01386bb1a8a37f47638291263d191699085b90aee) (ReplayFast.packedGroup 6 0x28645184b198c463042580d04517bd28de3128c10946318845ed4a1d8e021bec8224a1582b62d22153c6ff0dfa169c15386b09353270c4dd86431335268e37d86fd0a6a1d0a4c7c2b51e0922663108c26903b056457d48178c262fda252c279099a12ec1f98b2b07e1072e1bc81cb094a1dbe13c92908397072c50c89a3177a286413c8a311ef51b8e14b89a8894b072c56e887f0b422bc41bc8a1915d2186457082791ef6161417f82ed17c21e6411741cb839612941c081a70dfe1c042ae85a11131072e2528381070a0cdc1bc88330396017457241cb839600e457241cb8a920ddc201857f15ca09e417f84cd05da069c580808d045e007461181ca894b09e450c8b1f15d20de4948440d97b60dec5fa4279894a103413c81f5034e158c2bf8b190192188450a45dd880230a22c7c62117bd158e38086ff25cd1296311862504f207d437f8c110c3a15fc5df8c12881b09e40fa84a50e021bfc0d38ae90b5215742bf862115d90d0637f86fd0b4e1aba13cc4a5143a2cb41a08ad5081a2e0c5c48701099a0c0426184bb034e09e45c987ad0afe1dba13cc3850ac6009c37f86fb0b1a1b0c583823310422cec73c827916b63df42239185172110361a08b2d10fe168430d8b8e8683287416d84a5165a163c2068a1d0dc6207c71381d7166a20844c78af50ac22b941a0837907020e1c56e8ae1178620721a0caf5052228e457b862915ca39e40d087010dfe12ec37d84c9034e28dc43f855d15ba118c2bf833108922bb440b8abf0bba0d0251bc29114722bdc17f82f50b42090451b836d146528e637f86fd23a928de17f82f50dfa090451c8689146d2cd62528a1d081a2cb435d898f15ea1b2457246e3894a103459686e315ba1614482498f8dfe1bec59a49058e021bec312862115c2263c576475595c20e1c57246e3894a1034596858f0ac61b8c2d7837d0c36241457046e38d762bec2c4c6fb143510365a98e27103e1e847b2879d1cf22cb450e8589081a2d5443f45898eaa10365af86e300a210342c48bc70d922ee2206c40d13470e341c2861b13452d7e37f86fb04f6160c33a9263088e1b9c5e88b5b8ac60e147cd4755866e105c37f86fb16b609ec93186e70ea92d6e5f08393103b161417f82ed0976132466e879908ce08bc40e4b558c4a208e2d08822906b10045e24755906a1d525a9c98516592d3e2b186ff0df609ec2c1867524c6111c35d83471cc2103259ac27b24c5207613c881c965b28740ff84a515d22c2406a8bda963f0dfc58ccbdb1613100c0648b28946321fc2d08c1314622c341128617182128c643f85a118260bfc176808f045e2f8430e8bda943b12941068a19834e286250dc6fd0e7d09f67b2827c943315e450bc7010dfe490a0bfc17f1f3528565ef8403165920d62d0887f1069268e5dc8bfd0b4221fa482c40115e116261c28f6c8acf1a245d48b93052a2d7a252c701099a0c0426184bb034e12942b385890b4a1eb443f857f10661004482483390662ee41be8bd6920b22641c08621178116260f982fb03fa05542b384a506f200e426184c9034e017424588490b124bb40ad80e7003a0214411838701a62c22419c381070e2ec22c4c37900ba130c264848b10920ddc2a4858905fe133417d840302b6039c00e808d0f3222641c08bc916a62e0c5cc8b4108ea20ca44cc61b17f920d62008bb09047186c5f147c1874230823aac61b1859159e10081f3094a07f40aa8b8b17422d641bc85670822304c2c9815b17ea2d24419846f08ea3d8c60b456797162e845ac829505f60bd4159837905fe08fc2b38c1325da056c5a487550b2620cc2378f628eab2fd426184c9183614d450e848b0926286a2b3c7010dfe12ec0d385a1080221fc2ae8bdb177a15fc74b8c11078a285a252c20103e607f425287c11c4e2e845c5856702aa2d622b3c057052a0752252c7c11c4e07f40f98755104239e40aa84a50b1e213c2b380571b2a3ec458f84111749159e5a88b1916ae208c5af8701099a0c0426184bb034e16943d6887f0afe160c5a98b5b16ba159c2018b5490470a5c0eb44a582aa07cc5a781fd17020bec17a82b30f821d544118ea71f46130c26484a50b4a2e4c5c4848b08ea0a6403c8a6e894b20d438086ff034e21fc2ae8b830b062e4436584a517260a64314868d08ea2e22252c6ff0dfa1ae423784a4906b1c0437f86fd034e16242c6887f0aba2e4c5c185830d721ac45c8846f0d7612965c4844909491f060f981fd103e1d543e0883490ff1c0437f81a70b0a15722b3c56708920f141a04835840207cc0fe870105fe133418084c305ea12ec26481a7106a2ef443f8c170f5a157c2bf8583037e2fd42318c11182a11247be8341005a0ef41e28b0d17b63cdc1cd823f146121fe10081f303fa20d45de833117162e8438086ff05ea0bec0d386790b2a0a5c15a887f0aba157c2bf85831822305436086291132304c5c582970b2a01740eb879f0ffe1a342378079109122662e5829290ff2e2c14b82ff05ea16841208079142920d65c58ba10e020bfc26686ff0602130c17a84bb05f6069c2c283970f5a157460b82b50b420a5c1208a148eab00e438086ff034e18442c2855d0b42188430d8625183e303c5f146118e020bfc17a86fd0eaa186c5d286250b42184474f8b9c8eab1c0426686ff0602130c25d81a70eaa)) (q (ReplayFast.packedGroup 6 0xaf423a829b14e615a43c986ec83a7057c619802d16fe130c26481d3183615940ed8b07103e389c1538b6309163d9c4168b96854f057c61981d3183600b45bf856503b62c1c4108eab02b22bec146c025100909f60168b7f1866306c2b28b07004a09f4412415982b205420edc1d318360e341c38afb17de10041d08c2d0c26309a0e9c15f02a21c0437f84c3099215dc6fd855d06ee004424583630f8e12ec37481531c45064e0a886fd11ba21f40c982db11ad064e340813f1155057e0a882bf0dfe1bf42d281ed16c6074c60d802b054e19143578b9708de015c0af8193059e3e820c9c291181a05440168b7f17a215c40c9815d1699057e0a882bf03a6306c0158c0d0b4a057c57d838307122f4476b8bee82bf054415f81d3183600ac60685a5005a2dfc17684bb05f613241018fa11ec2057c5e8846318622d341468b2d15a1074e0a881d302c22bea0e9c1ed16c60544606802d16fe0094027838d00da1d7c71381d30d760a9c51c8b970522399a0e9cc0d03da2d8c0168b7f004a0e34027806d1eca20942b285af0b1630b420081d282a300b45bf8bad02a22bec2968585090e306c2b286e3147207b46068b63071a013c0ed8b97041e4c423c9cc9716991b8e2438c330de6121c2968151005a1b8c107877a8dc716145d6802d172e082c37144878a5a16145d6802d16fe054457d82ed05f630343c98c3310f230c414386ef04ce18a4450879b090e2e5c5e885770ac521e62ba8a170f2630cc0a88afb175a30342968585005a2dfc0d48b97052e1e6c455826507062d3464b8bd08f2714b45d6802d16fe1c0437f82ed05f6166432281b30db6000c2ae8c31050e099c44e4585975a1aec2c2864518661b1c60645858b0a3032296c15115f6226460d88790352158c0168b7f175a0094148852d186216045e883850af6309c416813f16c6013c3c9489990f206a42b18bad005a2dfc0a88afb004a15d42bb8c3117a23e5c3cb8eaf1b16303243cc2f505f60ad40f682b282a301740a846458dfe1bf48de41d38c4a2fba0a8cc0d03a62e5c43c89a7113230345d68c330d8e132441684c3091606a42b1802d16fe0bb417d81fb0aea4ae40a886ef0c8a267a4d3c1d3172e21e44d381fb0006171a4d3c1d3172e21e4606889998360e1c1c08bef17a210041d08cd490f306a42b1882d181a130c26488790916269c60d858514fa1bd42bd8898934f0bb437d82fb03f606cc2ba92b913862704618863d133521e60d485630abe30345d681ed18661b1c43c81fb0aea1bbc4e04879981a2eb4619802d16fe306c58388211d563bfc0a78b4c83a705545b18057175a0a5417a82fb03a60acc38086ff134e28e42d28879000606cc455855c90f3074c606802d175a1c0460d82070dea361c43c8f7717a1269e5b181d3181a00b45d684c3099230cc24584751d96081c4d34e3b8a921aba4c7c2f505f619e44c74dd9845e08ac0428ea080bf0c8c10982511c66452c0b792ff0c96007402f92389b3b0bdc17482849b3317dc2be83f29adf442c84a871c968b2d1443b46a38d464402652cd6f1b3232a41e28ca49b330f241e58d9e9adf371465a83c71b5d355e083902a9aa70b2c6a54d418cba41da697c2d31e3534ae192813705963de2693c7451005343621485289a0f143c3954d038a02434a67dcdd90c36373a675c02d16e62da42248b7a99ab30b430b8c2698570bfc6154cc9863e07ba650ce4f20a930be2818522985700b41154c21a0fa41ea609d0f710152cb62248b2c97db00b417f82ed04552f8e168906897c34c349114b5f85a62d7a5e4c52317871f644074ba9862a39ea5cac32d048d2e4e0168f88971f18fc71d47e3a4461f8c22a4b8d821226ca5c1c31703012e0627b90b696fb1974188828896bf094419391da96b71d14094429f849a0b04341829e96ab3dcc8044b5385ae06ec1454b4f815a061a59dc80b1c3e3ea259ac4290a4d2cc633190e4965b112c6814b2b89da143c39b8536963f19d437a456b8ad63c0a589c6d901552c2693a885295e3144c26840178066005a56dc5e101b528c6281831d1d21213e4278fc0943b0944186902a94330b2c95f4905920a44fa4e6c80b0a510b8e0d181a505c526fe27387bd160924160498fdc90ff1f641e6484f9ca62c1241bc63901d2451a415c08f1c191e4e2b58792904715242a885f4890f15bc0198f1f090d1dbe8858af303011b2e3348f948c23119480b84668a5b1b2c763445d87be15ec1ae845d08b21c3441c852d0a2e089a13cc9cd0b5a26fa0e5c5a51eed00b60e58279005a21fc50c882317b516165d686cf183509e613c802d1ef6161401683931d61161617f82ed07c20f7c1174047808e161475e44a58d960e6c60041cb839600b41cb876e839700b443f858501aa241430e8ae90b2e2bc2016c1cb0c4600b20e5c1cb14323044312802c839700b420b84a5143900b6518802d0c2228640e58ae88c2328640168b09146100b60168a3087371b243678ba6805b188401641cb84f2072a016c279143200b46088b2b161a033c0e58ae8805b100401641cb87364a42016c837039609e438084cd0602130c25d81a7109e20ac30d8b2b0afe2c4c2b187ad005a2e3c3088c2b169e2b6c614484f903e389c0d3861b183e15fc2b18b8f109e100c5984b0185fe0bd474f8afc94631c0437d84a51602) (ReplayFast.packedGroup 6 0x2e120c9c02d05fe0bb45e3857b045627f433089d704ca064a0e9c02d05da12ec17d84c90c72099c7e6828708c6293c226819382b62d020a9c0f902a620cc2008193071a0e040ed8adc832720cc2008bb9070a076c572415382b203e40af81a90ac615f40a98621183e100416241538352158c2be882d0b52064c0a98639073600b417d82ed050e16ac17f82f50c262ddc162826716023a7c8ef90b91421064e0a98639073616ac01682ff05ea0bec5cf8387070216a44168b9d1732064c5808e9f23be42e44e941538466074c0d48153070e0e04153861308ba158c2c0857b178111765f287c1178d0a9e1c083870352158c15385810bba2f92153c8351065054e0d48c0102a620cc2b184010af6205c5fe41538352054a119c1a9071a0e1460081531771074e0d48ae515ea0e040a98adc82bf03e42d5815902a200b417f830105da0bec243820b094a074c11982a702be15945698ae515ea0e0456e8581192e11743cc82850a762b322b2c02d05fe0c0417682fb071a0e145b98c011772160464b845d0f320a145a3853b846209944c342a7973e0e3456c423395aa0e345c4415f805a0bec1768639050e16ac10582f504662b4c133815f03da0acc5678295132d08ce01682fb05da18e4143838d16e600941538f9704661e440f68e271cbe2d5a252c0f90b5605640168487041626aa1cdc4a507362e7a243c0f902b2121c01685ab040e00ec266c05d00f5121e0ac82f505f6054407c8155056600b42d58207099a1594243853a8acb1b6451c453b8dfa271417a82fb0566269426184c90916159c4de44cd82b20bd417d80f902aa0acc01685ab040e0bb425d86fb09920a1c23184cd134a26a45d38b91052a2d72266c0f9090f20cc20081da881b1bfc25d86fb099219bc2fc858108c90e8636c85f905461192162cbf7070e2f7a153cb9f04ce3002119c2fb05ea0ad45cf8b8913f6301a0afcaf715b20bd417d82c515a903e607c815f0df61bfc0a88159054e0e84016870105fe0bb42438233099a15dc2b9822b099212ec231802d0df614ec206856516e62dec5b483831351103626484bb08c61bec5d3840d135115964c5898704ce2f1c1c18c008a7700b456c8ad3214e2bd2266c6ff0e0208cc50b85550b8508ce94b8232890f1bec50d8150881b2e7c5cc838315b10a9e01687010dfe0bb417d828725721b94153855d0b3a08142e342a78aaa4bba0afc0f902b2054426182f505f613240aa815b054e00d43b482b302be122c62a43a18dca398a153c02d05f60564176828502a21c0417f84cd09761bec37e84c90452103415383a10746119424385750a5a275c4ed833917722f1c2268b408a5b00b429644878df61c0420684868a5b14b45b28b7b04d22ce2243c6fb0dfe00b417d82ed050a132425d84650cea121c675852d13ae278419c85e1178114b6789826704da2cf2243c885142d10362b985f2874312ec26484c3099a39bc17f82ed005a08a417d8159050a054437d86fd054e0e8c50189d9121e119492e89fe854f0fe41fb857700760d8c29a8b1b08cd09f6558894514aa497455742338b661fda0afc6df0c8903e60ac8151005a0bb417d8ba1046609f492b820700b60a9c1d08285005a2dd45a4802f05fe0bb417d84c902aa01cc5ac80e717ea036400e815f161a08a47e289d70f2a034c7408bdb01f214d424c89dc82bf01f45fa8b49005a2dd40cf80851652014c3b18bbd02be0f840668bda8743056c11942a7846600b45ba83a1174109f6119802d16ea2e8413e82a70742266a153c2a7046509f6119802d16ea2e84153827d0743099450a42a7805a0bb417d91a484fb1bfc17a86fd05f60a9c5de827d074207b42d282b30d621b645fa8bbd0976132460a8463089226721d0cb8b17420bd417d8c17058b0ad44fd427d96021032119c02d16ea2e8417682fb15d2083c012827d050e30541338f9713361e447138233054e2ef41bf8b0117b50a9e0c9898684672ba45d08b8b00a20d141198c1684fb00b41078ae917420a9c5ed827d058a2e2c119898f182d0b1643e85630af62c62153c02d041e2ba417a82fb054e2c0411982b4854f00b41078ae917421dec1198b8b182e0a5c574805117420d143cf8ec317ea1b1c162427d87122fd2119cb8b005a2dd40128ba10dfe0bd437e82fb03da16945ac82b3052a1ac435d86d91d8e30520edc61b0c422ff460f838107422f120acc151134605620e9c75507160e345eb415f89761324672415982b2057c0e981db16322f6a0edc1d30c4a163a0e9c1930e021bec2be85f2832700b417f82ed045213f4615415f82b2057c5ed816101aa2ba20afc15f0c4a2ec40b08ae1070a00b400380330e021bec29d8805077a1e5c2f88eaf0af62f946c58bd682bf05640af86210c462f6a0afca3717bd05660a886eb0b11054e2c0856282a330340af8c3309860bd417d84c902b22f440a88b63091611d44168b97057a0a6c53783810706306c62a8afa82a305645e8815102a60e0c40e415380ce057c619815902a6306c765859b0e021bfc0e981930ab9074e5e884bb099215d461884630d7e112455685b91375054e5e881510b1a1b0c1198153169905660af81d30b52166c60d81db02b20e340aa8afa82b3057c0e985a90b36076c5cb827d02b22bea0edcc3318361b0c5cb84c305ea0bec2648b630916))) (q (q (ReplayFast.packedGroup 6 0x1172574c8571c3a14245748188960313648008fa895f70c347414af79fda4c1257ace1d10ae4864574d02521552b9619481a695bb06fc7f541038c9e040a227c45f06b6113a56cc1df017a090a081c4f50206388a56ac4f70e392b4e39d8e7695a3083401c8206959f016c01c858317252b3606c80530e912b0638686b69563095c82e4aad8b362bac974498d81b22632550c69304b20ada539c43b004129be0d9922494b305a428984391f7e419a52bc6ef00061bd2529c317259909ee13d8d6882ff009c0bf4a4f8c461c2251bc2d916f9277616689dc902f0c7440b4193805a064a154c2ef0551286e0168e10934b00b47c6458589d22692028c0511f6106b60d68584910b13cc44241438a2a050a50ac4e91fe51b2e18886ca942313dc98345638e72158a4fec5e721f527ee2d38b2693c30c8c86f49dd864647ea4c7c511200d258e94a8ac091a30be48dd48cd8ae64452463c32714ad0a762b9829c8aab15548c148c3859a463245fc573235522de16c90fe91630b4c92a48a785aa45d2448c32722c522062898edf0fee1e6a43dc2590c6d219e37d8aa090c71cd4564482f9ffe399498246278f6e183c3fb86a88b5f196c18b81091de2438423484fd130d15661b3898e8a9f462c7bd8b308357095c0988f4083531cdc2d741a78df6468a069c0931c1900464488881035206ac0d380110a764b0c1728411047d00462ec8011119a15642a781a90356069c2f8887b114e08a417283130482218c2fd8a59160a20bc429875b1e52034c31385ab24ae082416d807910ce231a453c08f01423834431489d86560c0a433c5ad1161004600886fb11020c544338b0b1c91219e43383291121219e18d801111220c8c461801112c622040ce889d085222dc46888672106229c26b90d5236e28c498d81ef101222fc08d86790bf638740c580ad2185258e440831500221bec0d581ad16160c0c1958890913b0c540d581a70bde0284118401b860e2e6a008c19b0022006c44e888112c6029244ec1ab034e227444049db85a648c24ebc48d210922661698898938b0cb434b87f51387104488249c1811e3a924cdc639133526f682c8536848f1ce412349bb886e163a412c2c9104926a67389302902f049440b49a79646483482a44a1893612824d2c50b0a6d268e26c8524933703a484c499786ce11124c7c0f915d5262e37e8aea930f13ec5c149638bde0c5496148dd8a1613a421c8e230dba122a207ce3f1c3e103a46bc0f9004122ae218853691431cec819489d862a08a244cc13f0ed5221632d8e228a8b1cec276854490fb144c5c348798e8a39ea41ac6df0b8120ce35587b68ddb1a9c37648318cd23092412c1dd1d91208661b8c351882033c649481f8126244a40ec0130016029240bc4912359201612882cb05111fde10d93088fc713ec07d81808f8b15d473f47c189fe128222ac63f08a9050e220814309151e6e35386a10ab91e6627b93070df605ac28c802108760ec420a8799094a116438e47998762105425291d68f270ec418b84fb0bde1e8c05090f3013a39a23afc5ef21dd1d5628084d50eae3ea239ec6970c9a162c3764731891a10dc2918ee108a902de1098097016e414a395c3b124211c9e5e183cc8ddb144c39546e389f6411c69d85651911191621785448c0713b428585372482196c84c8ff3008a303a2eece3f1c3e3f0471a87068b5f143c276872f07aa1cc22c7c4e101e61f8a2c5c609176916162cc86330ab915a67cb86290f223e8c346407180ea01c400e45678e3212d425e872f1c922d0a2a9c551059a09442a9854921bd159618a91d1247639ec2f2855c87ab167c1ea8e7a8ac71a64863453b842620c472d44c38b2e2162252c5d10b421572250c4d50a4900a67e080291e51121e28483ee88bb1de4425840f9e522c1404785d91db50fbe1908e1d10ae2c8c393839b815a17ec83c43478a2e0edc3018414858b1ad474186ae854f010488583650467160438e41db8a261a5c39541d3807601741cb83771e1a2bac1b0419380863e320afc4d90a02428c29282df1a35056601e8fa682a710dc26f903a82a300ec1af40f982a205640af81a90ac616040a980f9073600b417d82ed050e16ac0c986f114a614b4264882d0986053c245419381f205640a8815f0352158c2c0839b005a0bec17682870afa20b40a981d30326294a0e9c1ed0352158c2c0857d03a6076c4128f6504662d741338b50846714b411982a704ce056c57a42a78a5a056c56c4233804a0fba0edc1a90ac6157c2d7858b054e099c3108ba283a700b43108b7683271a7c3da8feb13ad054607c81510c362ff4200862517ad054607c802d02a2186c3128b790802001a0a8c15f01f2056438086fd02a2064c30d916f1749064e17f82f51d3e18945ce415182be20b42d48153035203e42d58159005a1c0426182f50df61bf426486cf02a2083c3bd8afd138627144e090970d3e258c37890d923f6193c425899b1f5226ea0a8c0f90d9e057c0d485630abe20b40a9815902a200b417f82ed03a6064c0198233036e3aac4108efd0b160a9c2bd81db045619844fe42a7985218942008be4846703e40a9815902be06a42b186cf03a6064c207882d02a2097c0ed815b1695076e01986cf08de157c37d86fd03b617e422383470f8a3a9c250851d0e79076e36c84c90986) (ReplayFast.packedGroup 6 0x11ec2598679114649cc1878107100a224c3f344b389aa059c27f8331066a11ec33c927309661f9c37c87dd1202114434c863f11f911ee0b3847b0df224043db889688f7135423d48a982ce13fc454490582ce22a619983350dee13643d4880b134522860b988c49137137c60d488382e6231444d88bb171a220a44dc4d509fe0cc419a84290a42202c3ee84510c721e8c44148938c724a7a23dc4ff08f51fb626c89a910011f2e3e580208fd70cc419a8333179e2f2c7a647cb887a2d22313ca110c4d0d963a18128854f0c5c27d82a7130e011457983650afa294a2b8c03b204d12a602e92db1e1911ee19a83331e99106e0478bc9079d0e6e19a92731cea1f020b9cbd7083611ec469832102ce0e6c46085050df212a40b988b3091e3004464873b119e137c60d89050966303c44d811b0cf222a46a98892883711ec469841b206622e223dc4a9073623040b988b3091e1fb40cc816509c221a42838c93119e1bdc2b8847b119204942b188a889531fb45eb88bb09d212a4469839b118205cc45987eb092e232439c856317a222a420b8f830f0e1f5c81987cb11711fae1cd88c10a0e12a446983350fd611e433c88958f6e224a3f5c173116612a446984270fce1fac3eb87cf0f961ee4464873911291fa639b8e8489670cd460b44a98fda12a446484b30fd2228446747e98736230428281650df20cd41998c248953059466a87e917ae05cc4598497095133561cd88c08fd30e6c0b988b31182125c37c83350666141433f87e8920b1be4282847a8f730cc43dc47cb86620ccc04984e5079d1ee62d6838e87371f2c45c87b90736234c3f684e5120a233c649c7371d0a224a3e5c7ed0736234c27587b902e622cc1988c93117610b45958bd1119e232420785ad093a1f2c1c74c938dfa30ca3dcc173084e22ca1cdc39b096722e420dc6f902e622cc3f6819910d2106c28484e519250e6e0b984eb0df20cd419980f9186622ec3f6819902ca138443485090f7212cc42f878f20aa0e6c5914c9386620cd4199816501261f4a482c331066624123dfcfc109ce1efa3dec3090f7911ee19a847a9913470c2df499b9c3e38fc7e0899b0f8530d62858f7498670ec4504843902de05b41b98c31965a00741ab8464985b121c22e4c2b8cd21e8a614c0411c552f6e5ed8c2788ea42aa612c45d09ce1f42610c73b1839307e1b08a1498370cc419a8fa90c863c4260bcbb51f7930561af835d00164b6a607c6f9066a0ccc2828fe91fc906a617982eb035130362008dbc980f0cac0d4458f8c7e163a600c3350a0a19fc8f6900e97fb38fc89847bd86620ccc21085e10f7a41425fac2510596415a5d6c34b175a18e488f93190bb220ac779447b976a1f9c23d4bef8c721c242ec911e937f0cc41998421137d05ce0b98bd7833221a20b9c42f17ae05cc59588d297bf1764529417397be2fbc2438779076210bc1b38bd70e76142437c81671182224c46491b70cfe4c144548ffd10b61fb40568bb509c241e445d83690c0e1b2c77987211136023c870830702e52f7e5ef88b897df2f5c5f2c4ed0c892f7e0b386f90a121fb419883350666139404987d10faa10841e747d38fa60f3a5edc167066a0ccc259878f03112f5e5eb88ce912b40cc7428894915713ac4554bd797b6141c5eb4bdb8dee059c19a83330fda139c25987d10f06117489f88b897af0d9c46049bf8bc226fa5e8c50f0e7214da3f7c335024a11ec3f7878f1f051fee341831d024a3bba3f6c19b10c912a625487ed260915c626f8331066a0ccc37b863b1fce1fea0e9c5a503a505fe2b8838302fd2f1e12882cd23c62cf47bc4195968e065210fc21f014d2f165d28bbd9ce6006a5dcc4e31a0500461b884f502d20d9c1b980f914120edc1dc8010976b0ccc19a87a88e970c8c3a544a9895612a433f847897630c2c5ee4bad89e2451c3e180e910a646cc6964ba78bc61572501c0631d952766276871c921f27fc4ec890f24ba280a45fc5b303761e0445f8f6f042e19442ae4ba589ae340a5d1cd65053634725d0c7ab0cc633725cfc7a30e852e761778e4a973316cc2d889aa972f1ce46834b9380aa07520dbc26d036d2e4631486bf1dd506de8c981b6820715ec2e9855c80230044081488180222202313c0110c4d1e66008879880e30044038458b8022162a3cdc0110f35129600884a487ab00441ea456580221592371c0110dc51cf6008873c835300440d445538022154a02fc01100bd2e2e0088dd88d47004435141cb8022072a5c4c01121652e1e008924c942f004450b4b8380224ab25bfc01125112dee008928496f300448a84b77802244da5bac01124d92dce008926e8c9f004432747ad80221eb25b5c0111b610506008814096d300448ad48c78022231a38dc0110e3527ee00889fa93bb00444ee4b65802247e25aec01122012d66008922a96af00448a6483d802220f24c7c011131d2d4600891b8969b00448e34891802222425a5c01116d52d260088d36968f004489648c38022230a354c0110d512d0e0088b4293c300444f04b418022436a59ec01121992ce600890ba965b00447474b2980224242593c0111eed1c8600887208abb00442ae401d802200722b4c6c10ad12c6e7d68718882700442e8859f082644224c6c44d005e263258cd07b1842375c1c28c7a961b3a340ce4b079c3a)) (q (ReplayFast.packedGroup 6 0x3d320b9c8a107360ab445084db02ca0cd41998f4d02e60ab445084db066a0ccc0b28f4d18160e3c459888705c20cc45db83930f8e2f545f986190d7a2fec3948c0482e72ffc44381730c720ab445084db066a0cc4211852510161f7422888090fca22ec3328653071e162c459910506ce19e493988c0884722841cdc4ff11820e3c3de42e19106234c0b989c505c22284211867911762304246839a884705cc15688a109b6059419a8333213e1cd446786f70616108c3e888091096293c293442388462282170c17310ca1efc17088cf02e62e1c45c42e19142108c15688a109b6059419a83330f9a1f441708c1321aa22823e6c2ad1142136c40490d28f7f1f343df888d10cd22563bc880910963ca48cb85268f7f228421182ad06161bdc45084db02ca0cd419987d10f7e1de4404884b01d23ca429387c30e12023c20b86390bb24082433c6f7055a228426d8165066a0ccc47184ff10cd1f364328172884713fc460438f91420cc42d684230f9a0e3a449c42b175922364df82ac91171bdc46748898b020d7243fce3f10fd05ce156817102e60672443c88311a5168682a8b23243242ac2fd80ad023619e42d048839142140415684db066a0ccc849887f90162cd243ec69b0d22157243ac4391c711efe1568165066a0ccc3df48738c722012438c3b121e921be21f912890db0934160926a90d717ac38e4811876e17944084865827221f23f7c35506ae162c3e58b4d0e5644123dcc4f118651dbe3a38128855b0ab445044df8a2e137a371c073239a01bc00e451f8856441a259c6970837270c59742ad90ca0ab4259851f0a021be437188bb09aa10a40cb841b0edd1b8e25986e309aa22ea371c2ad0966147c28086f906ce065c21486e30837059c20d46e390da126443545a18982431228fc8d3055a1fbc25987b90a3d076e39a81db208e168418b873503b61c6c2e886e28837149c5da880a879b0c5c4c387e3020a007204ec317083602741e6898690d3053c4c347b9814e1ee23f3c72907a91ee6464849b11751cf62ba857314a51c9e0648cca814f145c27d86fb02d21cd45ba8d3b208e3c242b2864d0cb2040c39e84d1088a006400780df014e261a28fc8ef0932123446d836711ed12ce3f784b30a3e233c18b8ef10bb2218c32d85af032e454c47589830e4d147e25987ef055a140428f83171de217642d788b90e4f0cc419984d7083a1c9c86a451f8fce140438f86f902e60cc400888f70926236c3dc84d70a3e23a41a5842b0e8636aa259c7ef055a21bc25988fd093e0d9c46d44b3855a1fbc437886910e21bec28081690212261c0478875096521c615687ef10de1bec4348169093e04244c3808f10e22bac1b388d490e3140443a486f90d221cc43785010e3e1be40b9833111ea124c46c8109032e261c438808f0f7221d428f88e70696438421582271b5521a6084886910e6065c4c3808f10de21c4281887f10ea239a43fc9b3111121be0848987011e065c24a886f0a0621d447189b3110d21d6198833309ae107c1e78bc30a4d21ce47b849511f921a61b3906722a616040848873093e23f443488fe90e7419c8a985810212236c46f8869930e1fac96f47ef89b21bdc19a83330fde059c28188678fa220fe4048b348fc33c3c22b47b9866a0ccc0b38fe906422f6a3b7c86f091a21b220dc045192e409c52942ad855a2284432841b0df205a40cb88c110d21dbc26b84d51172156445d43cda216294a156c8a1055a0f3446444b395d6239a1e6c7b909aa22ec3dc84d7117212cc43287b908360f3443387e08fd71bec52c8109130d1f8626a84d702d22404474898b11dd1ee62598865032e21a42818525101e1f3c21487b90f7b0d9c459411589f610e4334811508cd12ce20d88c0879b23041e684b30fdd137e3a3872e879b05cc47d86fd02d205cc3de84df079a224a3dec1730dfa05a4080889f11361ef44768aeb11c90ab620d82ad11821a5c44a43cd95d623b2156c41b10ca0ab41e689008edf0cd419981670a063d321e6c17311f612cc0cb8874855b1dbc1e682ad11d6307444642ad862e2b240b988bb055a135446242ad9a76411c2bd873d1a7618e419a8331062e2b2445d84510fba202c156817311e610a4617886e8edf1cd446943cd862e05cc19883330ede1cd447d84d7083a1fac4788ef10bb21f841e647eb89ae0cc419a83330fc20f342ec8a530c72114477085288fc31f5c4e6476f877a0c5c27d8173208e34ec56485d90c721dbc44187e1055a20fc43788f30a061faa3f0c3bd110605cc1988335066623ec4788451083a21fc3f0483f8af61cf23e6c5290f9a2032259c503120911ee19687f4883721940b988c5096622e425984ff08f6107c26b841b02120a9c19883350666148c5db8bb31e4d106e26b83310666106c4c3447b88f6228427f88930dee22e420f83350666065c29188691012059c3e8447b82e60cc419a88e911f2107c27f84d708f603a4084883f11dd11ee0b988f909ae13fc20f8335112e148c40487e524e619e44458313030213d40cb88ef08f621ca44bc17311f2135c27f841f06620ccc20d489382e6136427188e4910705cc44188ed09ba2392441c4d509ae2382259c883114213fc3f7890509662e3444544b389661fbe0cb88688fcf065c43944b3914213fc1988335115223bc26a87ef115a) (q (ReplayFast.packedGroup 6 0x2e34084915312e6221431c84d71a0625f44058309202102760cb897506ce25c421284990eaa25f404e896b0ebe23d24acd06d016e237c1e648fd89aa23f24abc257034d24ee04b801c91f32adc5158a0d144623e4510492f95162a0c7d48a40920b292452192b7147524065538ab7211e29aa47fc975093625ea47ec4d7157123ee59d852691f33ea47388d0291ef10e4278900291eb25cc28e897111e310cc47848f382660072478c499239523be114822d0ae63f6a095c3131aad002606c812b01de0022475cd9d20160a2a474d1810e41037627d80dc88db0774167846c8aab477474b43ef91d20a3c04888ef127623ac54f819912ee142451283ef0ef227c41d8842d0a1a13b437d87a30bde3b6c74b9181013e02644788ed50e4205b42aa48f18bde3b6c04f918109da10b474b87a3151e38ac9118a4506d22e0a475c8e9051e024439b8c1d13e123a64748977144a0a3c04888eb13e123be0cd828e91db00541bb48eb950a0c541098c07153e26c4475846b14ca4ac47fe90ab015a216c0cd8e3f1276204c00d80e9148a0b540dd828b0f020a14333865505de46ba475c9b1062a301c54f84ed0e7607dc2b28a450c1a078412180ad16461e1c71f801b033624ea474c199051d239e1db872091cb48ec5a148e397860f42147c28f1531127e28b832d02d61bec24f8021013e026421e8b691699237e04d801c851f10a414788df012224ec84684db0a4e27c440583151c7e238c5428c1d0bde1e8c3a28ef10cba2a3c9118a4491c70a3c84688df1276136c293880b1c7e202442b89f1144a2a7c0488bc51736204c52282df01d207bc39285fb11c64ac48b38a6491c7084c18a865d05b2451414482ef04a623865a5824491bf27c41478a25032e260c048875f08522a7c4bb8a850642135c86a81ef2636202405b85fb1c3a215c0c4811b11be26c44d382db15b20f3404d801d01f6493c41648df953e4ac4532846b13611cb627d81070cba0b6498592c7130d1c6e1968422851f27c41478b0d14491c562c182308cef06ec86e40dd91b60cac18b81690df647bc39a87151a76411c326865910462d7477b867701ba097496789868e2b0c5c39a8d3b0e2a1c6c326872c91b71cd491d856523a21cb65ae86950e590a3e048819712ee140c27d831702d21bec51289b113e2084c3af90d7150a43544048e1d051e236c18e8a5d14c90a3e39a856480130a3c00448db86560c0c0c580ad0f6e183c2ed8248866b1cd419a48d98b162dba46ac68f16b9227e9688f7090cf17ac2f2855c81232a7404889f0855b2a7c9588a648123289404882ad033226c44bb8a9b033624ec5288a85113e216c4338a9f08d6408c532489f9c3e3944720830d14890ab60cd893b110e2a7c528889f1509024604882ad0339176e155863324090ab64f88a2501222a644bb84d90852140c4d88527055a202c16d8e1f0bb62a142f085430e0a0c2431c91c5148922e689f8e731771024651282ad012222e2469c30702f1209e2a68826874b1bbc52b83a50de9233e2ec916c917b0d5c234489f833230b44bb486789d60cac37e860f0f6e10b483c80630b4a0ddc44f8a8f1fde49744298a450eb6452c7948b4b0a8e023c1a78f06902b1b8c84e407f826e01fc34c8be28fdf11a43ddc6fd0a36008421e8a73065a1fba3d2c14f169917fe2f6866c8a8f1bf41d887b70a2e413c26843dd8ea2151a156c747055a27c454c842909b20f744bb85030bfe149a1eec429153613640cb893b07ba291472088530fb6149c909908c87bb2a6c433821309b20c3408783dd153e423429388091016215c70f8fe30f8621cc53243dd865205ac88980ab213e3a0c93242ad953210a454288b914a217844bb893b07ba0c244f88a451d0a26c41568a9e8bff202c70f819d0bb745845c688ce812327c488e8197127605ac54c842909b2484c3a18a9f211a149c4058e3f1c3e3ca47e087c3012203a431c85db148a3ea454790e114ae29e22edc4d90a4e202c70f87c31012215c5d885db0bbe20541858165117a1bdc461830d14ca401418f8cc904961c943dd85ff0c521e92467ca451f522a3a45cca8514a222e2464c7851f5123164ab892f12b12306186816b04a204dc192925b22be2dfc5e347a58f4a1ff2433ca9b151e49dc43348bb8b16441245cc197127522ce1a68e96915b1bfc76748a98e921e42230c46106c505ce0b98acc805305cc014429382e60a4a3a9c1730ea500260b980088e9305cc3a447fd82e61ff22a3c1730a8d1d460b9875091473b6c8138ea491373b6c44d8ea4914313ac2188bd0913f10c45d6478b96461e2c06b489ba546409a44bcef5087a2d2a446cdc5252a367a445c5351b65221e39c8e8491070cdc228486796123fba162d11305891f3618485428f7f2fbc38347bd84a24012211c517084518b639a923b0845127e27b87a3076217bc268862d22da3cc476a85811d7a1186007844488471cbc3478b5087370b648aa4393983a089c3d1438f9fe239c425043359e121592199c4fb0bde1e8c1d88793014226cc23083f886630074791905285c3094416490c8855b0c4c0dd8feb042645c471e810705aa0a2c14282ef04a609542bd8a01177e3dc20b9c17311420ab424a88c102e62284156849f0f790ab617088c882e70b8446488a1073605cc15688a109b6059419a83331116) (ReplayFast.packedGroup 6 0x41b421f8371107a0bdc43381bd00e608c436fcfb502c50f3600884290a3a10cc0ce8b0b0dc204e4259874322d2060c1e68cf102b605747728c711af2367c3b986df0e2a287a3b9cd1308de372c3da82991ab200143b98f80879b04e42599169085200444a383cd0cf222721e6c315027212cc2148011128e13044828f5320da0dc421f825d10ce1c7432c835d0aba085c2eb915f0bf60c6c0f783cd152d1b868b480e90dc234fc34f832505a6276c945841120da01cc41e46e181d2147409c84b30e8645a447a8d1301b2251437086d90dbe35e40b18dc91b8646747c38d58928b04e4689831522d2060c2378dcb120a3d4c1b887b5087e3564433805705361c7409386e50eea370c3d08f5c91eb04e4259916911fe19e41b888f491ff251c44eca1f0932227454b48f5862a04e42598947098224147a9906d087e0974433871d0cb2157410b85d722be17ec18d81ef25a629544a280f3155d227628085271012215c97e87249003200404c801c8fc7356414a8d7887e71bf4109889c827b0c4c00e88df020a0602089c3f31365027621984291b9900460898011013a044c34b85130dfa0c4c0cb906d014e04f41b3890506e6237c0c08105003a3c8c82980ad080610441f98ec508523b9455b831b0fc61d762818bae827b0d9c0a7809d02261a5c836811b014e065c835851d136610cc2148ab7027a02b4951875d06be1f8e21488f512e91c561c28dc2827b04f446f815510410fce0b484f901420ec41f94331996231e40618cd282270cc40898869013a144c47f83510e2a1f8c04e811311fe0d4438a809b012e21a418986a10d4e1e6c4338a530b060dcc00e80fb1fea41723f1c48b08820dcc46f471590d2144c18989870fc604144d1848b087e0dc41b988670aba3c8c38a8a5293471a84353879b10ce294c2c189a290d304f409988df10d123fe08984fb06e623fa4d1c6a10d4e2406433822c86a317942a58a52822702742898313134613d40898b8d20ce04248a9890106a2060404b83911eea3d141b788fe9347268c04e851d216228a424d8a22934714743a389a3085248746e649a3a2c217e449d8dfc93170b544c848fd907623f249dc93b14922a9c3218a9292773d3c525863b1485221627d869b110a1592480c90120cd23fe1898107184623fa482c4b71a41240680b915291fb094415e48fb8bda179c2ae48019002007247cc65d0f450fce1f98cbd07ed23ce1c08dd684e700b4139487d811a13041dd887c91e32d2422082348b6316c42db855c910b1a4436c84d2832b0ca40ca483f887e122a3e7d2270f9e3bc22eac5d513f920067918b6c8f9f17ac2f2887c8f27109495044d390ce294a08ac43f0c6d027604e916109a61e4c26c84d711fa045455d4793813a45842698c23020e1e4c21c84f50226440c970809700e20e4484d89b88f27065c04e851d22c2134c4bf85031846041c0b48a8d083e149c4048e1d145a1e4c16c8e310736230c536831d146202dc5b2818b023602b40b187cf131d1e4e04e84d3032e45844bf8503151a107c2938a2d1016387c54b8aa90f262aac31d85e10e091f3e03884328f2702dc6118107130e026c3aac3730039134e04e810722c20c4c3aa84d303024b0408384390f251d5604e810722c21d5421c84f522061e4e1b392e08eab02748b087cf0eaa1e4c4048ba514411e4e28e8e1d10ae2c8c90c90ab227a41523aac09d0f261f3c2808c2302d2103441f88c31c3a215c3aa4793813a1f3c19085011306149484290a31012046c33c8e1d10ae1e4c5148fe1142609441658ae902562bf23c9cc23081a1e4a3e7c19712d6065c611840d12c11e4e6a987558ef6269a206c2131c7a10348b8893a896304fc6a9440d85aa06ec0379072813b0274206833109aa2a5a206c331013a29345168a97032e420c206875f085223ec555440d952e065c8418a8d083e149c4058e1f1f522aac1538367079b2a3428e88f115010e4609e88f2813b0274198d067171a044c8a9858106ce0d8204ec98b013a10341908391014226cc08280fb1306421c056837306610e4604e840d13060e444828a0d08d626621c8c501013a10344c185251016387c19090a30a3a0e445118a930d022004531879315290e4604e840d0642260c84385010a4a202c842811b202a17ec056836706e6203c3e787dd0fae1d5447c8391016e0f340be809b11090e465148a1f144228bc31f83390722114406184b091f3240447c846b136d260e1b3927891ff060446fc09711bd10360cb831302d223fc83384f5171a04248a9833712e60604206841f09ae340c047880b0fae0f3c1d48a0891ff065c4b6897b0a3a25d447f84d50eaa423c4be896f0f2625aa258c4b1079d1e4e189816904260c8c45687451a76411c2f58672813b00444c58983013a26cc08280fb13521e4c1b989a3144526a6506837313451e4e3aa879306e628ac4d1c0b70039027604e898b0642421408d90a30cf2130480a85fb210e02b428e91e89317136426a92c1152a1d7c51149839306262c521849906ce28fa4c5c9b3020a43c405084f90a0214743c983670e86262c54a8a77061210a452b8bdd1c56176483f498b893229fc7d484291d0d260e04e85110a3a260c4048e1d10ae43645919055098e02b42fd91e89307140459a4885803a110407382ef1d1502760cb896d013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a21acc3731e7109f675581b083a73c04914414b83ce052c3b540e7803a237c04640bb887e28f48af855c816b0c24183894080af0e341c08c6480231824376400380061014008851d033a000c8b480e6800b18ec49f40038eee00440e98057183a4a6c28e8003033a001405a80bb08520d6497e89830006308c851867904f90d6654b8943155220445554057800a074c1b3927900ad06e618581b8800b1474008819d000a000c7188c2306b100160018e3103a600141b883e2800b00440e984af06ce015c1f58004895f004428e84ae800b0014540477780221dda3cdc515027206520e9c01103a61dde28e91728373216c0dc885e87d712641f592d489bf13cc418447b94c6298419c8a5e83a7074c28e801100061d140ce847b21021d1c5bf898b09bd074e1b3851d002212bc3a184290a3a000c47c843300220b6432e9145033a074c4a384af1c62308c09c8b4d16920bbc18d915d2012263c2fd81ef13711ac61868e368bff0fe45a543e5896e439a1f1c8671f310d661b983590eed09f67a9843f06e60dc413e877681cf000c28e8011033a074c1f280110a3a000c0ce81d30dfa0f8c07387468bab0d742c0896289bf04e46118b4d038a45146ce866716ae1c34892879b220912be4e2819c89431ca441e406780ce3dd2202c0110a3a067400184f1087205ac28a85d50872043c7a98e8903961db21f2c745100602ec214851d0e8a10e47a983670b4a10cc1f286b083a705ac21c830d021e2cc416c8139116e3d4c1cd816305f6074a0a4c4af094102ee69f8b7f061a0944192814920ba2d3416592f4816b11ec05d80b5013e308c3bb40b588f6308c05a8b4905aa42a4196874709be02ac35386a10b16101447d90e8816b02d405d830d18462dfc00e81c5013e451414290dd04aa17bc2ff486589ee2e0a41ec9fd0f3520a65ae888090233fbc24d8b088feb1aac15c47cf92ea25b491189028eeb136426d89408ee72a5c526922312851b5616086d48ee329dc49a9223147d1b762bc85be8c03084c57243f185ce46fa1f5ca83152a22e449c4263a4ba29fa002ca75126a22e453f400380220014001826306ce10e4288851d01f22c2c1b8837307d613cc0a184d087d7147407c87b9033a0f8c1b9837108723d4c8b48057086610a450f83e507e202d42088b2d1bc20fac6eb8381071a184c6d58c7b1bbe155e01d884487d71f1c72a846887cb15342ab8f850b7e17c46f08dd70c26377a1f1c0ab082211ea131c51d0e8a1d1c79a80e70339050e27983b707721c845968466824f3c54433409d862a13cc21c85110d421a9c394886710220272073c31509e610e4288816b08f613441db840b220a1a843538867013b1c8438e4003800a02741b380110a3a067407c84390a3a05ac57584290866015c7a99169143e000c6eb8381071a36ac63d81d302c229ba04ec51d000a00443d9886502721d0c18a87ce80af147404e4005802214740ce836701f20dcc1b880e70c02001402b83b10a2245a41f5877702860fe4093854d1ebe1a847c285bf06c6287c131840302b62c62131c7f504c60b9417883e507c608ba093c00506e60fac3bb814306ce45a41b8805701ce0fc42018a1f084a049a1f8c47b1a7e1ac21f5d16902d60d9c07c837101ce180400280570762144404f83f109021d3c1ac854d0d423e142df83eb08061b741f48a1f084a37344798daa8dbb0fd401d812c87d7027c3b983e304c50d6604f837111f61dc43b9427d896e23ec04f877322da46841ac40e7802214740ce851d0022001402b86010eea0d9c07c837306e230741d8851122d21ddc0a183f90d3e1a44799882907ca0fac07388fb082227f42ae81b304fa1b742c1883d040e456241ecb190416264a13ec587037e4a3458c899281cf050c348844122d22e5494d87f504c60bbc18d85fb1e8e039c33a815d14ae09f421481ee90530dc41b9877702861a4447d83670f420fd420187728f4333741164777969220023bac371013e0fc434888fb0ee206743b9c4b30fe91dc647d809f080610441fa835993fa0d642ae44b385ca3dfa1f8c09f0a2224142458771087e0d6447d855d1e6210044fe4057800a0ec428880110a3a18042598f350e8a1d1c2f787a309ee152c1fc83b106ce0dcc02b8e2b1002100c1f843f982da47aa02bc09f07f2072c02b44b386e214443b9848b087e23ec265890520da0ec41b3837301f212cc4008b4b080623c479c83f6896712cc0ce47738d2e1b645cf4771920a122c83f843f11f512ce04f83b10a2205ac25987430bde1e8c73486e70eee3b8a38ac2e5045100161b380048c03004428e813903390f3618a865910d5001628e842908660f340028127a4f23732002c3cd0a3a00443a28005027e1aac02bc41b0339001628e83cd0e8e1d1438f843308520044237819d030645a409c841b047a1ca435386a110ce49e46898dc71b8a35642c98057024e1f8c6bc80050eea1e846ca41278b96057467880d9024e1dc44148600879b147400883cd033a45a409c83710e2a1a7c84b82d31162276c482843f0dde16e42b286748e2b0044214851d08660f340ce8b951b9a14742198429033a04e468c9169030611bc3da8d6111fe015c2ca829b15fe0012370c6590ab90f3628e8433002206748b4813909661d0c18a83cd1a7e1a7c84b832505a642f44ed8411016a) (ReplayFast.packedGroup 6 0xc94515830b0b4e28b4280838f1446043c4e88003061a29645d5849516fe057c43992fc8b4f065c48a832514560c2c51484db13a2296427f9303071e202c5118e3f1c3e043c79487c3170e2c12192ca29032e245426d816b0a3a1bec5e38a2d1a4e288c24d908f13a2284c3d1832504a20b2c6958faf0cce19542d3910c978f28a40cb891509b610a44e8800314b21e8c6159277260618e4511880d0e621d640748141047a284c3418e470da20afc4c885ab0b5a06ec8958a1e8c6b18d412e4b87811e176431c8b86978718ec4914bbf9006043c440c30d05aa22020a0c30d059605025dcc4291fee4baa5dbc80b0f812ed626c84291762149c2ec880b17fa45b2467cf29160a023c467483194de20c25d9d2a9092a124c53e42ad82960ab25d7ca5913a12eae33c8d2b02952dfe24a8b7e973f136c84789f48fc71f8c68949318cfe24c25cbc30d05992e561aa91d68283050479046c59bfe36343628df0842b08545b64b878f764852412c4f70bde20925bfc67f2145252626d84d7129122ee36c88ba96ef1a248504b6b92263f944854b578d2648d20e3c32d038d2d468a78fd0969f13c46184b4d826249425a4c2d302c52c7e02b8b1e96630b9c69e414d801e002c0a640579662015c5794b3186f60e1c1c48c68963f319c6384ac3808a0d82559d295158511e62f5866514a5095e21b849108f103fe12b80ff202517463fb85d1230121e61b48720904b0c4498588788fcf13dc16582510fce4b5c8938ab310491f9e188832b0cce19543f38b5d1d921fdc0f48b288fcf13dc3f387f70d512ace2f185e90d51224638c8e7b0af62242432c32b0a262acc4328ec4846f0c0c11b82bc90cb182c3028865165217a4437882895670c5c27d86a10d4e1f9c41487f70bd221920e8c31709f641240e8447d88fa3bb45594b1b84322da246dc74511b52c663f992d0935326a42e34a998b7206fe0df820e8c6f1cd431b43358e6a0cd2463c4f30e3a231c10b917e94030c9c7648f7915323b12472c0fd0216007246dd0471f8e34ea053c735014d1cbe08d91b48e2f1cd47cc865d05b2179447286ee8c6f0cac46d84b520c61cbc30288e48c5b1e147c14335a4760c54784862d066a0bbc31b8ee914021c5a31bc4b70bca219c38988e50c6d069621b84910b1d068e0d181a50a712bde31e830915ed2c566598fb91b5507160e2801c879f0ea41e74b0d8d2a446a567ca0308292b2628481670df22b3c86c483789d2119a2eec30b0bb912be0dd8e3d095e20dc6ce40a7862e2b240534b0b8d523b12584c3fd0e9d239e37d88e71da92b0e6ee823084eb09d45614aff862a17ac2ba871c95e736846e1838318e52bc618a85eb15b92bae30685a915d3100c121495784260c8c4ab402981b200a255bc16906260fca558c73920dd28f634b8b968adf046c61a41b78ade06da463c6530cca231a3dec21900390b3616687bc81370034005809b147923f616f8b9a8acf3e0c4f245438a8627da0e3c30d0dfa1cd432e8f99247617942b3414183761bf418690ed042a0c9c128816b22be071c0e286a90282441447e8b2e955f17ac38685e516d63c5446349dd84322ae2461cb4714a90f0e17b82e9051109ce04783c3156d052e958867f14d105164618301155d044634f832302d20c3c166855304a238c4558814b1f2215740a289dd23c6044400e8287043209ca572c0e91755168671f85a095b3183c05f91f0959f10d43e84acd86e2193a55dd1810ab90ad60ee820a8553077483482b502362d3c1544ab986463c7255bd043130d2ac61668d4a955f0b3402f48958616135c44a4a9b8ef2488a54cc5a322752806326855c917f3d1c29f4831876220c2073cf2301cd206e0b6881a85af0b5c45f473189fe1cc2376cf85140109fe31186ec84e709fc13948e58e6a23923ddc16b0f7511b6191846c950b0c34818412b85aa04aa45ec10d117918b628b862c8f8312343e04a7383e62b3a537c6ff14e5180e39d860294cb0b646a04a5980060fba254c397095129561098fce8f8b1b6c3e24825864620922a9c3230aa5159e39a85668e631354398405f861a017a291c4db0a4514f6366853c922f02b477a90d88b43216c3c385a087bb0c445948718867f136c26b8916867b0cfc19e83dc949f135c8504a459c6219842ae43bb87764b7251ecb77130d07460e88043007e261a517c51112c63fe24d8d1c3136128067a384a493fb4b2c0bc498b87f6262c97f49db9b1237b24e6c30b0a85270e38091fe937f3ac4868822a93631cf42df49a38df6411c27d89a293530db42e049a39636219a317c4010c5e03540668c4a8ea302c4057875093270fec581898b8bb22c524b1c6fb09e628224a3c6fd15e125165288abe923b15cc91748ff8a263d6a47ac43f07d117262a685c891e7331c0648c5e91e331cc0648cd091d7136426d891c916f219c35682b8806f00ec01b8464913b0bdc10b82b70d4a157236ec43f0db922060dd88ea8b0f06fc2c3487b91be05f4435c14515611b76352887a841b083436e8204907b3c8c5c5444b907a1124225815b19e920f66d3815b089a33b205dc4cb017520c621588fb220d20462a48ed88eef084c02c807b007246c23b5ccfb0ddb185c3108dd08c130dc447d44af837644bc71e4405908e2c7a1f5c0c919b10f8e0628c3a814313e40509195204e)) (q (ReplayFast.packedGroup 6 0x1f9c10f45c587ea1d9c1fa8bf50a0606b4083851d09f6261c432808f13ca27d44f792c113da10a418e904b210e202c056860f0f6e1f5c8f486a707520edc1e985d917050fd60c883f48b7b136426a8a0687eb26244fc89ef05c213541fa4567809225a2255c9ef091a27c224cc9ef09320d9c4f5442593ea27e44f8832116fd0fd697989f485ff207c50242c5a5c627e2158d1b714c50a0608d8d52848b16c4378421b8ace27c2108c2d91c621a5c78c860b0c0a2d74522920f0de1082e4c1927683eb1d9c4f289f5204627e20e0c751042100160028938835b01243d94103973e27e205cc31d024a1fec2559084816718e468d40ab84a240e403288e480ff4ae42e2406582de2772024c065009202fc055807f05b20ca45978135029e0a2c1e191f31dce091411f860503ea2d0c37840ab8ca202aa032c1970092019428e80bf22d5019602480b9223a0c44032820b01662cbc0978135029e040c0d691050c16181459488950516095448941ad965e053c1889111241206b40e091790f722ca20e0c135025e0ca40b58b6913f6086416241ad8622146c19491c3035a2252081cb2f06220ca448886670caa2d7415840b98ece0122059c0b301722394945406584a204dc1659039165e4a2c05988e48093065c89a80650152262416a8b21231e480c0aa8b6922f2070402481030cc6083c2de92bc8207262459080650152480c5b49179231e055402482d5038236748b480bf02060ca43a0865706a620b4124420b827210943cd406582060ca40b5851d0e260b6405f8b21231e05543a180651dce203c5b28651108e0a2c1e19179143608fa032cb21026a04bc8c780bf05b20ca40b5854f00ca1ef417b82e905fe086410d8d9d0786192c8f18ec103920a0457583f483bf077c10547138206262416a8b2122d2463c0aa83ef0d6613fc407865722f20a2c5b481c324062d9404787f924ee1c4a32bd169017e040c32b8740901f2c8409a91690a3202fc16a8329094e10ac4168ecb1c422c6c124474187de13fc28e874124ee1c4c66c80c319011e6e611879a8e274a6c407852482071bec188810304a204dc165903921da3d0410c81e911ca2252081c1030cba1c4c8bc8b21231e2da451b8ee71712480a401ca8d1fca2982389c1030cba0b641888329017e2c8409781351221078626a87c1086e3c5a0c8c9ef093627d2081c3110df60ca428e8745100645a44f388fd015202fc590920316d245e445386670caa0bdc5b2824903c234040818713032123f640183110df623f24f3d11d06220ca405f8b21231e0194097813505ee24448f1865516ca482a3fec09313cd1e9e80a90a3210e452484245cb82ce14944048e1d10160c8480a90a31646486417185cb0b221a1423b87fd1e9a020c3d349cd8802090a47cc3b10a3d17fe28883b10bfd1efe1288ab9005a0a1a397c72f003902ae33087bf16ba02aa140c651050223e23abc4d90eae3c2a48cc6511ded1efe33086510db21efa489c1c316b924468f987bd05ee486a47ccea31ded1ef63de91f2901f23e440748fd89ee1c6459083b1032119ae2da85bb0ab9195e335865716c906460b5819091f3202c71f880910ae3ca44f48fe5141523de47b86170c3637a247bcdf30c4237aa44ac32902d63e44421cb2905110ac61589104901f242c488908f12251efe5ae91048f73078471047678a3a42ba397c21916d91cb60928ac48b4f1bf428b88428a47021400e438f951a273455543019096214c70e875b03121cbc7e04095812a03c40ba42cd8ab20c043dc4123824628320dcc42902bd048e0dc80d7071e2744291830d12d6420c51681231446406c3318f9525e2478447b8439122a288486c8894824728b41908167111e0c3426c86f705b22964001848d0f8210dc97890a3202a4214843880b1e9a094434286870b9a048c08f80af0fba0b3448a8107136640345108639067a1142291c0d703720e3c4e8896b14b2148c28184d905b210a42938a311016284c7fb82510d32145c48a812b1401148e08d812516be284a212c10b02c50e3e06b87b313a206e43968a2a837306e406b838e8053014c0148176871f28a428e819d12d60e3c24a8bae871f140c26c85251016387c083830f071e0b2c81486391e1627442f0916114410e3e28184d90a4a202470e89d114b23e0c509423d89b6135448c41b981ae06e44b58a2b01ae08f2192c41d02bd08f61f7851d145210a44178fff145a202470e8f83142608f40ce821f859609441888169020e261c74182850c96021c10f423d8a3a06748b089d0838f0b2c09f86ad0b520ae20dcc00313a1057e0928a3081af28340af8a2109ae107c06b8a2d0372274400188c107de284c97e8b768373035c516850102be288420f84d71452274400183ef092a1484404880b10ae38fc0cb900f11fa245206bc15f1442065c48a80d713a2071c0a0ca511455035e0cb891502be2884049841f09ae28a44e88a5909fe125429188091016203c3f28e3f0ece44fc0ba8a2b01d2050411e8a130d06035c0568b2f02362c3c5118bbf1321035e06b806b214a26420afc197122a136c0af8325145a14041c78a2b061627444608a5914264bf43448fe52142216c0dc8417084a387c51187bf143d0e3e47c89d0864b057c16c8197122a136c5c08a2b13a2296427f8bb882bf065c48a84db1452) (ReplayFast.packedGroup 6 0x19e436a89e4842306e44f684d701c225a44f785030092275410d8191083a2c044fb89f52096202c3ee89d1049a147446d81d109f61bec40687590c7e05a44f8821109361cc44f580e9130e4b3c28b87b70cf2413c36884d10b560ee44c4807105690f3e8338337079e258a28aca93067229f2255c4d7084625b44bb897b12ea10742a9904a893718fc387421b8372038402489ed12d22754281821b13ee0c242a1421b81c225a428181b913da135c20f8527101238744e8824d0a3a03744fc832103de428490c8b231a5e17ec33c811b015a430c10d442389fe140c4bb43c38212196c778898708d217640478337083a238c86a428185022a7a187c07905690b1618b8862837306e41f7830f058a147485889d083730c3c4fb804913aa1fb44fa84d901c225a416281b90d321edc4e8430f858a09345ba83c30fd60c3c4e843c3849a0b140708b75062e25a408889d10c4e03844b482c5049a2dd44e8811109f205a42a391cd13110c3e0b484f90b4e10fc307882906ce1cf42f4927911ed0b164fc80e112d2420c12680490a3a10a44e882c5061e14a41e184ab07de16bc41789f4858b274402489d5049a05a428e88091016387c1628559078627bc7d489f6858b27e4070896913a210a41f782c5105e34bc4fa43c3862e0ec427c816908460f0a15ac2cf0569108e2e88422806300c40cf88a91b7110ae59d87c088471bec1d884f902d214441b884d1168210fc37043e795562a5c92e8a4c87bf048c9118a228263373c6d083cb195503fe09880fe8393107c0e4430390b61e1c40583030a49093607087b2831b0934160818c876b1bb477a43a585a604ec0b1413982de04e20e5c1cb08cd0dd62ec88f8865b387442b8303984e486215eca8304bb03cc520420f864e0af2097c11902da3ae2081c2d324d20c8c5a6801c81c31474024849b020609744e8819715b21edc742918f226a2c8405480e1026a04bc901801d041e48243a381ed06a621e4234420f865a1bf40b58735041e1a3c34a831908d20d6c77b420f841e2d6488242e982d6146c537832d05d2197c45d842285d305ac27885a7087a0cb43f788bd0f490976081921313a1083e5ac8b12832b45b4744414389e2119c234843d06ae065209cc4f109a20ed45a74103841e27e4081849b02d60fbc28a8139032e3dd42d2837322d20d9c0a180d70f26252c33c85010a4e428440592fd1c3e28ac34f905f13e9050e21c814312c5083e081849b02d615641f741c9977a149a059c4d909fe124c52b80b30a41040e0cb8102831f27b42f089f68207040c27f818f0392012410789e2831f040c27f893721aa202442b818f16d5083e26d84290a4e2ef450241eb9c7e006a0e4c04913da2f144ea4103832e040c4f2818fa26a2742081c1eb031e040c24a89f4831f072424d8291009214740c741c982d607ac28c849b14de136c148846f0092147406b8b21025e09740e489e313be0c7c5bf41c996420554194816b0a3229bc0e483190e863e44107834b085616c41d3420fa23a2c8405f832902d6146453780f9060608645b488bd0cbe2d94395852c83d707ac148846f0d6614743a2893f092a1a0c6ff41eb8522126c024851d1212063e0c789d0839305ac28c8a6f0df6196c45e87cb03d63b4c17282f114223bc43cc81c90bc60f9c234855d16da0dd459641eb8df614640b5865b117a1f2c09a814f16d2438423481c905d22db41f08849094d072677883df0f31063e0b5851914de0ca405f8b21223a463c097825d041e1d0c18c8f91074a197c0c781c916ca0d5c47c872b03d614b655686f2874b4384234852d0dea0e941aa85b31ded083e8c78b21017e0ec428c84f102d61bec32d88bd08d22da41aa920307c22dca0c7d075065205ac0c78135025e055c0aa8b691f8608647c891f30c9e16cc107449b832e126a2a9cee1171d126e4f785530ace24342de8149138a27d20a4d2231c7e202c24d81490b1d159e48683ef0f82202c71f92230acd0c9631f83248aa727bc26a890d0aa614042b3887f244516f68b480d68acf01244ea4553945a45a402485531c7e202c3e083ee8aa7488c4f1454f859e41a224cc9431fca24aa1fac9291fca247a1e1c7450e3239ec2bd8a2e864b0b0472342b785a62a8483482b9056e20ec0f482e70fee157432c917682a72aac54f848d02a5087e344893083eb05b421e85a683872aac8db8a6a835b087c531404984be048c0248566822f212c4298e1d0eb6045a0d1ca9d154e02e453541178312387437b81670316068c014411193ea279405c89f08093012408882d90cc6462c2a78117038606b48818b891e75044608881f50a060c3e4fb84d9166902e624a80b883eb262408881f505c21d9c4fc41f58222202442b81f482230124334810f13120b5408b90cb23120f0c177825504a6070c5b288e0809301240888968850329b410fc31d236e04944eb8a96842327944f6832513e104460d6821f07ea4acc083811104220fbc14081b983722792140c32b0dfa0b64083830f02d209442a9880523c62462088c1ad043e0fd4959811107de27e42558321214646dc842867905022792088c499043e06b408883f505b2140c28e85bd0a4a20243a189f913ca485c6c643f585b2041c27d89870cba29945be930b23ea15fc5c4421f832217141fa81ad0ece0fbc4fa80b913ca))) (q (q (ReplayFast.packedGroup 6 0x24427f87cd12990b1624f922283a3026c4a1910f151a136c0e888d284c3065c07a41e3838a240c5cb896e838b25b421589748347140c181413b82760b3c0f141238136136c26a895481eb25ac302814901ea068c13083bd0c9e23ac21483210df2048c28181670a4e42843ae81ef1012202c05880af0bfa387490c84770fa20ebc0e2891484c3068c0a480f5085220bc19086f902460ef428181670222193c93085ef123623e426d8a330a4e42843ae81ef0926202440580b1015e17f484281c5037f11dc1d787d08347048c07a81bf0345071671f830726020b8c3a941bf82220ccc3d186390b1e048a07ac5030c6a048c21480f50dee1c0c26c83090122149c404880b1c3e1c1c3848641037e0cb43e685ca837f048c04d87cd146903d60a48a210c6a0fbc5d288091c3a4864214832109ae1d740f790a10b2219e43428477015e02c451584d706422dfc8db8ba51012387490c811b101638fc0918a2914260fcc07a82d30cb60424378846907462d2207ac16709ae140c5d28809065a1be47a683ab1c3a486408f880b0fba048c4478a23067a114c0f080f504c209ac1084149813628b205cc60f065645ea04dc0b902920124746851d01360672032c30d0596019405582511e4240e40e2409b817201240a486fd0656452c0b4840d1c66026c024821306561d9c3db860f1619026e05c804902921bf40b4832b22962adc001830d0e2e026c5a581be83d72d1c10a8b68837f1edc3078600817302e40df896d02923a3408841bf817206fc52584d90a06052428e84290a4e27544048a591c3a3e0c87c8a3a837f05240c1851d0c6a044431b83170339052609180b9858a044405c8e8d03d605240df82e90ab106fe0888a5903d63a3427f81be8293044452c81eb085613fc0a480b912721f34174893683d7052408880b9066a1dd452c84ff0006250421485af0a4e0ba440581eb1515108e1698a12858b1ecc0a4c1970c6a108c05c8149058a097c28e8111171a126c3db8e85156e43e436c85191ea1126e51581bf8f9a28820a4c6350172029c0a483ef09f205a408889b301f6151c0d1ca2b0856288a0a4d2b30c6a108c0a4863507de1f04293841f1505052631a825f1012202c70e8e1f125e108c28e814921f21f3494c897c8293497c51540b9822206fc29681a30936052405c81c98c6a0fbc27f8949127e0724544452d81720524255c93f152604449118a59093f38fc5db41bf8f66052605c81a30c6a044418b8a288173052405c81a3037e044424dc003093d065648a8a1f09b64c04469834b01d2023c0ca41bf837e02e431a83ef08523ffc4058e3f02223a341f9c915060e4a9a192c92b003629820a4c4290c0a068c0df8111017205243d186392426163a0a4cfff101638fc088880d0eb2052449c83251256241c16783f3122906fe0cb80b9822206fc0d187b30c6a02e418b896a86a318e45ef83d0817318d41f780b9062e14b450941bf8222192c31a83ef25824c0c406875910161f7424a81a30f66097c1a8865512ea25cc255849b064a03a44b8896f130e258403c83270ca20b3c354873d037d195632581a30f6618d41f783170ca90fce578860a862f0c5c0b483f304260cac1e7c7b70c1e0f3c1204655a582125405c8429260620243f28a1314460c9c31f84370e6203a44c889870ca219e49394651859e2d3446f813b03c5192e3d9864b0345193e5c681108c970ccc08841498292006c5414635800604420d1c7670346044400183ef0fda28a20d1c11114563a34001897d034628ac28e90f88c4f49fc9598b8d0ee9182e12d81dd0d45181652c81108c030f3c5ce45db8b3a0ae22e8d28313d9163e48a858f1445087e10f88c48b8b0b4c59e86f28b5f136c2d7426f89ea499a0d7c30704be06bc3d5931d04dd16f63fe890a8b631a5c379426f84de4c022d7ca9525ca2f822c7c48d1375159e17392f88297052c554868314d90f7e1ef8914843f087c4ae868312651566091925d1445154e8db8a608a871f345534539803214e20c8c50109b6064229cc2d511ca2a1202fc2cb00bd091678a82448a5b0c542798891155e0c54463413982722d3a055c2cb0155078624681e0855b1c7c15642f79f722aca13ac2f704e9052e237814a884b0c4c21243cf86820f3a04ac4dd012914a6282904083eb13c40fa452182da255a28dc16b0c0114660728634842b026410a402180760e5c715845900ba2ce42c0802106c110960b489a2883b0bc444e43cf85ee176a0dbc02f036d0ad61a5930111a603a404782b521c215ec0ca421b975a0d2c20b8527101638fc70f821a861f0da42ae42b5a1c2481c21d866e849b043444b421b919e1772108ce1d02ce0c8459181c10a71074620f908883732d2c5ce4191929e3d5a088c0e1009209340dc821b13da25a44ea89f509ae140c0c8841f0a4e202c3eb8e1f20be27dc0e889f1092a04420e8c109130e023c26b8169079d04461268191021201244ea821b13ea03844b48503037227b420f84d70a4e202c70f905f13ee0744406875913a214742128111064e08443db8679056a1b4436b826904ce339a15ac5ab061e2622108c9f513d610cc2d680070a2e1edc4d8867919e609b436841918092275410d89f513de18fc0c880e112d2140c0dc89ed049a147420e904b160220344fb875911b6274410887b71066) (ReplayFast.packedGroup 6 0x116c52f81370c72050a091c4db0c0a13fc08880710166078421482910a4e2024405832d0245057e26d860509fe02cc21485271012215c1968fe512fa44d4535414981ce041c08f8bc509b6181427f80b3013610a4293880910ae0cb40d18802823f052408f810701ce1814249809b02be2a040cac4f109b6181427f821a82bf039c302848d034d052603a815e823f181427f8194820f039c302849300ea041c08f814900e224d4184860509fe10a41ba8bdc829301c44a0411f8c0a12340388938820f039c03a8605020e01c44a584ff0852149c4048857065a047c04d8498823f01c405991351205041e038809b05d2257a070c0e70c0a12540888003020e038403a811f0c0a13fc26d807501ce10a45d985271ce60ad208fc4ff0291041e08380e681c3082c0734075838a039c08f80750392136c05981110c0a0784279865b24c2038428d8519035903865e2855301c10786302848d14c6074618f8689085242820e4c10700e2026c0888605091a126449c885f24c21f6c5d28936820f01c449f84950c0901d6083811f01ce071408882d30c0a124c18a81d10166044416986050926123429084db06461404038833314ee13dc60e87a308521b6429392691012202c1968e3f12ea4c0409b80e9056e058c03a8800838b039c3028495022201c425583030391041e30280e7092612340388111038a0b4c08341d189e6196c77883cd0bca2cf478a86f11732219a083c3151272041c49a41c581ce1254038893e823f18140738495091a047a0d6d18f08cd047e27f8071023e04440d3926103a1069e04d8a96823f026c55441078cb63bc42f585e5167a091207dc7211e29039e07d811f01ce181408390ad1012215c0d68fe509b6202c71f930101d2387c0888071016614740e287c30c7211a41928357033a1db425f843d034d07163028107215a202442b81ad1fca29aa0d6c10709b61814856880b1c7e4c040748e1f09fe044403880b30a3a057c3e18639032a1db445e84bf087a06740d3c1eb0285065603881d082bf026c55541078c0a13fc038809b128213640838524823f03ec0af819500e20444302811f215a202440588571c7e3f941818324823f047c3024107820e20220cac15f01f60654059811109b61814856880b1c7e4c04074880904260c5419184f3013614741818bc5034e089c3a2871d05a60f342f28467167a10ec37888670b3a16cc18b924512c9069e08883030166084c18a832309e61c6473d865310ce07a492281a3a26a25ca0cac11101f60c0c0af80fb02220c543028071016624dc26b841f174a202442b913512060c84982931b0f4e24fc33c812783d2196c0938ef082bf03ec088860509fe01c418181d082a701c404d8942824744d40f140fb81f6039c302811f058a42b440488571fca298a08fcd0d101201c404d810790ae1262082c0710f6503ee30280710246026c27f8525101638fc3b940e780e202cc06bc51d22cd025e1d88fba80e301c408881970c0a025c06b864f22c207144be40d7812e035a070c09b12e64bdc7328ba481af02cc088819701c2181427f8213062605a404d84290a4e25cc4be880910161f342f088571c3e25b478592f7059618e43df4097822202cc3af819701c210a404b80d681c3135c4b940d78c0a13fc0cb809b0a4e202442b92f680e302cc088807121e2193c8b089b30ebe03a408280fb01ae18148db81110136189c0708a3b035a10ac0e140e186420444059842926361d7433c80ad24d2200206bc1110006026c54b8153149901c6070860501ae46dc03884d714c10386059811100e2189c96084790169035e03884d701362a3204bc0e1016501c630280d703461f743eb91b706421be40b384ff0222000c04d851d00e210a498d85270eba07bc33c82ad0d0e1a144528a61101202c405785fd1c3a0cb490c811f08ee1f4404b874303861f342f08a3b0eae0b6431c86ee812f181427f81110626026c04b83c30359025e19e827306a20782038c0d70c0a0c845bf84ff016604441098003064610a429390a1101219e470e92452432079c0f4811b1aa6025c52482d3016e0ddc5a6810300e204140b140978166044406b832108521d7405682130646181427f8527101249140f381670df2428470e921908ee1f441d4810703de173433c811b1aa6047c19686850d0e02bc05881a31c3e1f745bf8149012e0b4c4978fd1169a1f3412580e711962a5400f833d0422078413584528293150c544410789f6148407ac13d001a039a070c4fb022202d41e680e081af035c30284ff02220c4c04d8429151a2aac29385e10f9a20244058a4d1c3a387c0838f831e1621cc53640d78c0a0444059809b01ae11e421480b502be29b206bc1110006035a070c1110426026c28e8323016a15243a2842481af0444059809b050202d457889b8812f0444189826f012e042427a80b304260c8c07f813d00b20e9205ac0b709f6084c18981690646148445681a7027a2d940f380bd173902ce0a482610c6a0fbc28e809b047a0cfc07a80e106061d0c06b80b50a02245451586270fda10a451485271762202440585d910ae38fc0ca8fe5084602ca19fc33f072508f611e85010852149c4058e3f07bd0e4e28080f501ae10a4293880b1c7e0fca199ca83178a24e218bc1371a090c0e04d851d07250ba604d87030c6a)) (q (ReplayFast.packedGroup 6 0x3a747959253171606f47ac857304110126001897d154601c454e80f101f210b45458a2b02d62aac0e18049015a27dc52a89b680932c8c7fe87870cf219fc71f8aa7064601241698941169a006c4fb8065149503c6001842f154501c60018aa300e210bc53f4071800625f44fb8a2b042601c44a083791546142c0c08a8b012605ac55581690a6203c454a843910ea1de45cd801b10260c1452580e9254a4b841188b17107103c64a08a8b012627dc1bc844701e233747dc835d1dca16042ea8c99198232541368a4a81e3000c55189411516024c20b8379088e0ce40a1849d0a62232c6538bcd032234441eb806b02b60584929878b19de35dc03e80f301e205cc3d782c683230de407c8eb28303000c2168aa280e3000c038416b9d0a05a600185351545057e00983b9089d054e7728045114505262b98f5882872c5444580e1196d04f6276873b0a6d04d637f87010ab904ae39c8be50b6e1ce438d85b7025625ac09a85b702561ce4450864509de0d9c48a8a25144228ac90f913e826b16dc0958563142504ae39c812b026902fe27680be826b0cac7e4412b91aa4192094c20d0b8d049e0f98240813b027409582530819048e6d992951bed047e32d8fd9248104461a591070e1a118a083c9c31599041608281068177066c05d410793b636246c886c71c0d041631c88071b1237bc3668d9281c30f847dc4057963e015c0708af306fe36b2070c38b259103762608f008177027407340b791e6033406a8c3c814f000c53d40a18142272c31e899c814318ec31f89a0813b000c02483ef013a066c0538003013a028405b8105009241ac1f740b780920fbc1b989590143000c0cd809d00920fbc05080a78d2e22141b240a1800602dc0cb819b00920fbc04e837301820ee405083650a2205a437d84fb079a13441b8843f0822159407084d281430c4c02483ef016e02740cb835904de1444056819b014e028408d814f13661044762831b0006291c551897901ba1e140c240a180920fbc04e80b7032e029c189835904de0d9c9518511033624142458403030210d405080e90006291c5518a87152229ec06e84e30672190c3f040b7800602ec05b810583360d9205dc105033601241f7809d0a261a5c08380bb02aa053c09989b311be10cc410410780920dcc1f74105809203d61b383ee8177122c2608905088203d205bc19700920fbc04e84fb10d222141e681db020a02ec1b980b720da04f205dc4fb079a2214189832f0a220dc405d848a820b0b4c44c80690b5241b443d841d20a604f2070c64d0e1a43ac2ae409d83360384001807516b6000c080875f00920fbc41987b70c8e027435386a106ce0a9c26988670ce610cc7cf8af105ba09e46b98d7b1b1e0f144e341018006289a024c0030092066c08040e180061dba06ed25f125d01260cd8048816b143426840498006291c00189f3016a000c024819712f20c24381836501ba299c0708a87171a2a444648f8281c3000c533862d20a1037638190f8816b065c00180b514ce25e48db80dc816b000c55180e10092000c05a89f281bb038406e8048816b13ec1e680b481bb000c55180dd1549038607080e7800627ca070c00316b6012455b832b04260c4c2378169079d02fe39d85648167000c080409b8bc227fa036c37900d901d6001812880e3066c55140498006066c513400381ce181404d84d903a2039c038809b00ea012405988b909b2084c00181050652038430284ff061a041c5304071813613640738075009202cc1098003020a0ca4070860500e20744495409b81ce01d402480b30426000c082832901c2181408884db01360744535409b8222136c0738075009202cc1098003020a0ca4070816b0c0a13fc04d851d104a10a429388091016215c71f8fe51006204c5cd80e905be2dfc0f790a1017e44745908a690bf619e409a865d04921bc48a289a5051504460738075009202cc1098003020a0ca4070860500e2026c28e89411256209418f86890852293c49b40e781ce13643818075009202cc10981050652181427f830d00e2026c4a1838f020f10a45d885270bb2202c3588e3f1e52023c118802d22962d1c10a8b691641039e0a984db00ea012430284ff01361474555882508522a34293880b1c7e204c07480e70cba2d4c4dc40e780ea0124059809b0426000c082832901c2181428e8d270d661d1455e814b1bfd038618688c121da04dc1658d2b0682473a06bc6fb0a42019203ac0e101ce041c45c830b0c0a13fc08884d90dee035c03a80b308522f742938a410bb2177c404880b10ae38fc70f8fe51f823ca43e18a3b01d2023c31c80ff21c2485451f83570926172c4cc88c312d9041e073807501c2292c30284ff09b6035c03a84290a4e202442b81071fca28ea083c605022202cc083913500ea25b2083c31501660c8c42b821300ea42ac98292450cf2049c52440e780e201d449040d780ea035c0738a4281af01d407080d709b61404292880910ae18147f28a3b0222202c71f8071016644d43e780b30646084c0c840e7891a181206bc0e100ea01c449180b300e201d404d850109aa10a4293880910ae181406b83f481c3026c526807581ce01d40708107023e05240af830709b6181424984ff0166048c27881950852149c404880b10ae0cb470f85dd1fca25c438384bf176a) (q (ReplayFast.packedGroup 6 0x2c1c053819912e203b453b809514fe014c540833f126a3e0c52f856314fa02be24880ae81db029c21684eb012a29fc0298a81067e24d45e88a7d081e1e1c076878310aa1f0c7208b050c7228fc2ec89eb1d2e0c343dd89711f063e5452f40ed814e0cfc49a809514fe014c54084eb085a103c3c383b109ce0c2c0bc808f1d4a0fdc66287bb12e23e0c52f89eb143e179c35487b6815f139c185863b1fe210dc42888530fbe1d6c2288179066e270204ac0a700a62a0439b81a280cb0f6c98c4053812a03b453f824f015e18e4029897100ca29d43d189ea81db029c19f8935036203b2057c09500a602bc53f824f12e2019453a8a7d0df6029c274833f04c614d450f850d059a29e433f8ffd015a41e4306860704ea2122131c053015e29fc127897100ca29d481980a6849f029c029873b0c0640cc14740af815e0cfc49a80a703630254616897081db0cfc1818a74815f0cfc74d91431269014e0538053033225c204ac199014d014e53b80a7067e24d4284826314f2142c1a88a7d00a629fc07c8fef24ba212c51f89eb10ae43647f184cb0666287a029c26314f20cfc0538053143e10b424387790ee227ac18882130bde1ac4127405386a229f419f8935143e1c7c53a826314f20c842848a77115e014c3b89223102602544f580e901da175406b8a5f05f6470439280b1015e1d4442f87970f1a48644d581b1110206ec69987631a89014e53a833f126a287c38f80a70a1622bc3bc877d10ae43643ef90ab0902014c17584b1147d0d461318a79014e0d4453f8371017e27aa1a8c0a7067e24d41a8833f0605098e53b836514be11bc19f8935014e0e3c08d837510b61e1c5918a1f015a0e4c53e90ab20aa19e42fd8d5320f228fc14782628727216c982437594ee0d9452f833f126a38fc3b889eb06ea29f47ef8a7f01ae287a1bac33f1c7e1dc418682cb04a2029c1ba8934871f29dc1b28a5f067e24d405392190f0e1e2471f8e6d0ee214a44f58251059629f4186837583ee401453f4365886e14243448f83024a1e24736847e86a330b453a4341876210b4286860f0f6e105405e90be867f066c053433d887220e2199ce3314bd088e21682271e62088c83c427187621bec3d185ef062a3cc474b809f1daa09ba127c4eb1d2e0b3413741ad849e38240d68e18849f093c35e86c91bfd093e70586bf1be106b63618dfc81e71bbc0e986f280a73874591921900a6215c079863f09ba142419090d915921c9421a83ad075619f433d845508ae0cf4363824f04e1019605383bd0e3e29f40328a5f0d0246dc85583ef10be1e3490c811b186a17242d291910649019650f80f9064606b451f806513d506b60538a7d064e1de400d81ac864f14241908e1d10ae48643929305023619e461a83ee80cb452c032428f833606644b8893509da1cec0fb8a3f14ea29e400d828f0ef2287c9388e1d14be0b4c12489aa851f29dc80f89ea84eb01741d887210f46028c6628ac716e5096625b93168393142c4de419586ba4a540ca41ad833624d20d1ce85143d065e66e92fa832b1964569419186c215b41af4181865640f209bce2b0b022c9c76a83b306c102e610980b881cf23e41b485d907f620c204ec13f0d4a09647ba809c80eb02cc193400381ce3a3419980e70006146c03a81c9030220943d18fc30dce1b643d185ef062a146c09b906904e906060c081a3032e0644163828f032a44d43bc91c903590656059801b03290cce07380032442146a001c00301cd0cbe163819c864f02ec0ce40a181420c9c4e7432d92b618fc4a943298a9a38ea193c70301422724321899e816b13ac1d880b480073a340014325983e0c5e50a804521310c4e53f830394a224d2119c35d252a08ca17ec4e914110bee1758a7c8003165400042eba0c22a020f2c1e510ce2e2a174ca83012624e216fd2530dbd0b262f48ba6858f06648b48100858b0dcc03d40d19dca03441af42b78b06101215ac2c914390ab62bc82a78b820da42e342a5864e2c2a142c4ed15fd0a066ba8d7d078e327a13fc58113b109e623483691da20e9a139c2cb1be903ee07d855c84df409c1af8e2b15a909260ee832324320924591426d8aee438a135c2d30aca0f342a8869d0bb61712130c663213109567188a3d0d2e1bcc37785750b15094e2018b2f03da1004882414b855a052c54f424ba52a1e82124c0ad0236153c15982e707aa2e7204dc09b140d09160558f20847b23e44cb4227885a13ac2aa8eda8447028c42441478a92051a10dc4eb1d2d08564db8999135e4974483421190ee2d1417e82eb07f6176459b420d85f600b6016828484171a4c23641f38fe623ba0f7c81110b107ae2738af683cf09fc3b5861d0c4a38020f1c3690b8107861fe84d083b7095416c9156838b1b3c0e241d1889a2b5c75681bc80030a5c31485690d1a00044208f550689000e00183648393000c5ad41c580060a920dec003094506b60018a66834f000c54841a380062a1a0cac003148d0646001893c8303000c552416b864214244cd885b0f0e42ac0c486790add05a616780710c16413472b4143821e19a4233411598f605846c240f19282024c545407180e229548e68b4a80e3096c03881dd037a08b47ac857300e6082204ec5f9022901c604e8a5500e2088c0ee9247059e0812038c25b14aa07741098085103a) (ReplayFast.packedGroup 6 0x31220cec0510aee15cc2dc80611b7616e42bb805100c2185c60640618a6a1d1c3a2873d04a60672028c579051e080c2bb8129000e07e42b985750b7616e42a6855f05f60bbc0288c7518e215ac22487971d5e0d24030807480a30bec0298d591b8a15ac3c88e2700a2371c2088ccf1726430414885951b963cbc03f42fb9b4631946aa856b0f22389c0288da508221c9a178c0cd15b901862dd8203051e01841de85770ae61cf414280a9255e014c65240618b76080c2bb80610a6601fa030c5bb03f216e41788b1100c10bc60cd85bb0a1a0ef40fc8203051e15dc2ba85b90a6e1cfc83889d1123a207476582d5142a24ec177cc7700a63722030c0f90a1a1044501823500c2120c0e4873f1dbe106c4e8835912390bae39b8e7680031b0400042e586720dfc63f428f8b760e2a143c36503263b746f4428197a60d945f8424f8a6a015a121ca3b102e290a11cc16f0039071e19689268347068c6d783751b69068e1c280531bd1064e1bf83891b5d04a6003920100663192053c281049e029a068cdf106ca3732046c08d1dba01fa046c4e909ea0cba03fc07f1b6637341bf8c8080ff01fc6d5838918dd01fe19c805318f501a605984e9096e04fc25a848b034614c427582cb01a2090c02b87c502c61a7c12884bd00fe01a40c9828704fe04a418689d080ff02cc27484b7027e12d424581a30a6213ac16580d10486015c3e281630d3e19e40e38bf5033208e412884b914323d0417282f100fe40240548969145a3ff4056808d06e62392121c0b3034613a409f84b7096a122c34f84eb059608e4128815b22720c340548c2304860a2603989888487017400e8241a406274211cc4ef016504b610581dd1f9e09045a58b6503662b4206ac82b095d03361728238818b03240668c788173142c70e8917164502964c880a501722622052c05906ce0fbc0018c7c80b7033406283c880b31dec05280d51312016441084111322084c12082ef05ca0cac25982290486015c4df805b0bde1cfc09642439322262410980a501aa01644108411048212cc03a85c710b2090c2a28810848726444c48213014a035402c88210822090417782e50452171c02d82159d4a01d202dc7ab19ba2e8408782d9051101664c88989042603540528075033601641729291045101664c4899100b6090c10987772352016418a830d22b24a34205905b007608b473e90370429016e1098649234e016c116822900f60c5401d8ea51021090e109824304824a3438a41ef990a0e0463740d59322100c1e740a5814a100c05280750336000c17591d301523cac020803f01aa015c88b81ef082214ea0f7c075000602940cd82eb0a1a035405491d31e5600fc020803d103a3be402b9117051e14dc27681ee851f015c03a850d05f615cc147813d03dd0bee02b807503364504115853b062a3f2c10ac46904290bae175809f13110bae05280750006018c27580d5010a3ce400e842d01f217fc17d8443087a280c1bb80570a92118206ac03522b102960528035099902964c883cf00ea066c06a8989132203340648adf15c2482c05284eb079a23c402b84fd05d50f367c784c31d2d0296905860d0426143440e80a523e609fc02b82e5027a07bc2e188cd246d029640e80411f720294080808905f903561e680d513220f3c667805306ea332c7c78cd0879b310c4c883cd18820f3e3bd89cc879b0ce41a88c3f1f1e31121e4cca319560e046544129859e077484e81290b32165c3a54075800601d2080c50d109234d2001c1990202066400143a7a0f240cc37583a6878f142c75f40ed80760d840a8854901d90f166cd840b0a9a104a1e1ce0b1bce186470b43b3a546263a1d7d1d911350eb639b8c1c87570cfc6e143a78aee14fa1d2c34b0222118c1d988788747240c0498972872700ec0c8438f86f224fa1c1c03b06be13a43084379871a24e21a1c3790685014e1c18052870b0e1402943818702014a1c6c49d00a50e2e213805286ff0dfc029437d86fa014a19dc33b00a50e261c48052870f125c029437b891e014a1bac38d00a50d961c5805286a30e1c029433f8b5a014a122c2cb0489092e7dc824a828713cc0a142a789e60a9a02ac0551f61094e1cc8252866b005429c42f383460f72176c1a317050836176820c8553068c96b41f783ee02ca022c04506c20d8c22d88d684ab059c5a8411789ce045a014c30b0051091e19182a8846f0c8c11b413384aa2ac44e8833504aa04cc51e8739082218ba099c255048e0bcc39c81330a261a5c0b08b850b62381425b84c70872074a19cc37b00a50956163819d017604ce05982d90e720952033c43900ce3dd4099813886670b4c16d8fa486271a4441f43038b3220d217dc16d01690bae3108c74844b08942fa41b1807606c2153c65321f90a3e153805780ae0e9c029427f80a6171c02b42758832014a131c3b516ca3bd2127c3c922c906c6422827f06c1068e27680b281db01741fe82fd06ed029e1408c9b078a327204ac33900a7025419f80ed14f20c4c53a82cd012a0cfc53f80a700a62a040768a791776091c53e831314ea0ec421684eb126a27ac273830b0a1e29dc92e8ff1147e214c0cc875b206605e40478ea5198a228c01d84a1001a002c3db8ec50182162c5638f0110dd03b60768095067e0c4a076ca75067e24d404a8a7f014e))))) (q (q (q (ReplayFast.packedGroup 6 0x99c01b842d0496433c140815b10d605844c580f90a6201bc92c82b5003a17e41dc874f035900e603a801f0a6210b4867813f06e200dc009851105a6226434f906d062622c41b9840107fa100c24586ef099618e42ba855d0b86153c0fd81630072007408c83bb043a07dc2ec9053011e010e48a870b145500e608581d3017e274200fc13f011600e4169924b00c201d4288813f00721a7c24584cb05a6159c045839f0a8a0c4c44c8371006e3a9400f81f30de2015c539804280c304fc01c82d30d3e159c045800b001a239406440438de248cc116401f827e01d4045803905a60e7c752869f0392151435d801f006e004c148806902c6015c08580430dca17dc030890f02fa029c13a8ec7000d01a6144808a80c332944874039811601d41b8803700c20584039803b007200d4752806900d61cfc4c4822d12022b0436e406b827e1aac3fa87b715f901a604580610076056c09f826700d50186045803700ea144409f8061206614dc0e484ed00d2023412982a3073e0b3c050829680c300dc03a85110a6603e403080bb0212015c04b84d1252a045620381e6817704fc1334061827e099c21f8075011600dc09f8057022a0dc466e839f00820b3c03088ff0175018621f8057212a010466e848106e201845988afd106602ee39f8901131101860208cdd0902132c07c806107e22622030c23715fa083c376806081170dcc03a80bb04b200dc09f808b04a20b2c0e288990d3e42f42b380c9032e056c12786e5163107165fa807504b204fc133873f022a0c440ad80c8822b0b2c128807504b200dc09f824f0902159c0cb408b80ea02ec12c8037022a1cec045807b04fe09bc18a8988811704fc05d81150882007421f82cf0572021404581c5062a08bc0f288b685730b3c03a82590e6e1cec26380370a2204fc20a84810a9e0ae42b383b522de152c4ec41c593a22d2c91e4115817612dc01b80130992131c288812f00ea110421f813f022a158c16988990d3e058c2b3807b0ed2153c37892330cea3d1c862883d13a1045609f8267006e02ec220801d00ea04fc08a88a3013212040e242c5859e26220e2c5f913120b3c2a7810513a5045601b835f006e17e41c5893b038902ee1b9811501760aa60b7828f82da007208ac0750a2200dc819853706be094c0ad828f022907166e98da70702372208ad0330a2214dc1af825300d701ac1c5811519f237346d581c51bad0a5e7048dfd06a23792147c511027e122c34f81d684a7023402b40bb80ea144409f848b0d3e0dcc01b853301f2025c3a7835f07720074435815b03ae093a01bc07501fe0dcc07c8037003a05bc1dc82fc806f01d4129858501f202ec91686ad09d204fc21c8511021a0c5c01b8e430742058c47382cf1ed20422129d22d00ea10e41b984e907fa03e43a7816f165a390c5b3887682fb05f412942678b8e0b3c0008266850307bc139888b070a37c2139c37500a636da0f7c1ef1901099e0eb85db0b7d08964c6800683af171c0008e5882fb0e2419c8c6c826f015c09b8109821205f45ec837515bd05f61c4835115cd04261408ae2819b0b2415440c98596094409f82731e4219247a08039058a0ad44e840bb80d2142c087843908ce09cc0108e428167322400085c6813702546df40518b8e000429f404b8afe0892019c4eb1e95004e0cd80b30175000604d804b002615e42bb85730aea00046dd8e131a9a00cc7cb87911c4e01442018cde80a3100470780551ad607ec0648c8a8003012c009809b0aea16ec2bb857900a2100c200800103f6100430b8c8d01923382000c20518aa11bc08480010c2e35b2000c17d0002164c02a80cd03ae07b414b8ce2800338546a78ce100022e4c70b829503da34920bec79d1d562dc498741098c2e36f2066c59300aa3654661409b8096004c02885731b2e185c994404b802601441478d850aea15cc2bc828f002615dc2af8ddf000e36ac6f28dcd089214f42f08e6a802701d429a8012802f3acc9744013813601d42ba857300a20a3c2bc85770b7616e42af821b000e0bac066804b1af2367c6e482670212111c50a8469002e329401e8f6b1f6a05f40098100821337245aa893a8097086c175804b0436066c08481f995120e34541410982120e341c7812994a22a52084c109262a17845534109928a2542025c0070a2e285498c84690212053c0ad82ef02523c0c4168ecb14061e44025881d082a389c39481f9068a0cc2066c21b0336001c05489ed194a4a0c0538cad0bc2033204dc09b00a20a3c2bc85770ae615d42dc87450e7e1c0c29a80071afa368c6ed853d1b89026e03a85350b721cfc2b9857700ea086c2bc828f000e026c2ba85b90e061cf414280a905e2367c17d8ca885e302a4066852b05f61b346d340cd995e14f4651409b80ea014414785770ae615d42dd85b90a6a086c6c08d711af20bbc22481fb18aa185c50a8d7f117e104406682f113b2026a17dc3cb13d90bbe6b88d7900a6317a129c2ef1b4d07e66a88d5d1a12357c36082991d8d067664780531b7d01864ec873e80a315cc2dc820300a2094c0ce80c900c2322a0cec0510b72018417d8253033a01440fc82030af2317462c8b710f22389c02a840119190bee2dd819d00a64c940284253833a014420185bb0b72094c029806119b1094e0288403040615cc62384010c2e) (ReplayFast.packedGroup 6 0xa0404e80f9076a0e4c08481151da9027614080d30226032c00f843923ee4c4c15280f9076a0fa40ad8108803f044c00f809d0421007e140811303a608dc069801f00261cfc13085730afa17b402b8211198a0d9c1a08b3f006e0a72130c1130612098410843098502044c0e9823701a61cfc2f981130006004c108834706ce0d041c742f983a605bc722411381a6007c2ec80cb06ce044c94a83b507160af602b8f3d15121454549844b111908461d881d305020dcc1b380f904221342089c26d08720d9c7ec40cb81a6007c140857b02260af4136843905ea0dcc38685f71faa17c441c830d021e032c17c92f4857b2b0435b812983ca08da089c57b01a60a040e9829707621c34166927b1cfe19b421f8f0106ce2e1406481088173215c82a85fb01710356089897281a704a40998281027a007c0018013011a029406980d50bee044c486833113f1044e089897e81ab04cc2ec80d50bb20fec1b380f9067903565468973126e05ac42780d50579034e04680a5025204cc140813d003e176400983bd09c6034c2fb891512860a2410983090172212c382925f0c7224848a28c230376227c71e4309877a17dc2ec80d309c617ec7ac903719422a64184815b04772d4c49041298bb20fec0998281027a000c0098aab128225f44fb8a2b04260d9c07c833d151608ec094433d816a098621f860882531f543bc838b0126204c00d83d101d2292c04a8261025108ee1408e1d10ae43644a78b23134e131c056823b08290b7621c83ac803f0f1c1a68281067a007c37d816100ae0b7408483e9013b10fc04e42dd80ae1bec140836d069e0dbc164855b11e902761b882c8803f007c166833c803f055c1e38281067a074c11b873f05ba1bf40ae8161003e0b5404e805706ce0f642be84a519ba04243a7866d075d02762b989a8803f055c1e38281067a074c11b873f05ba0584001801f059e02741a6c59b06ce032216ec2812539027602b857d07b20a040e982370e7e12941b390270212446495190c4803f058414082dd003e027447f8ea9094a0d3402b433d867a0f1e16982db01490cf60b0833d0502079411b871102ba1c34152836703ca08cc02b83b58b36032219ec161050220441b380c90212015c94a826d06790ece4a88ab501a62afa1d7d29323f906ce05480870f01022e2ba81b30ddd01d6045807480c3018403a4033806601d210dc21b00e90a16142807487270e4c03a43a7874e01d2076c0ed00e90e0e1c18074875b390c03a43a1878e01d2080c10100e902e605c8074871f0ebc03a437f875a01d21a0c34100e902be0578074836306c403a4327864e01d2111c22300e90986130807486bf386c03a4359906e01d21a4c8ab00e9096612c80748323064403a4325864a01d217ec2fd00e902d605a8074832b065403a4227844e01d21a2d01f00e90ce66108074825704ac03a413d827a01d20b5c16b00e902fe05f807482a7054c03a4331985a01d2197c7e900e90cb64438074863f228c03a4317881e01d20d4c1a900e90c1e4ec807485f72f4403a42f58b0a01d2179c8dd00e90bc62b1807485df191403a42eb88ba01d2174c48700e90ae650a807485632cac03a42a5a13201d2151d07900e90a5e819807485233b6c03a42899d2601d2140c50b00e909fe286807484db13a403a426b8e6e01d2133c43100e9094e2168074849f1cec03a424b8e7201d211bc53700e908be29a8074844b14cc03a420f8a6201d20f9c52f00e90796276807483a713ac03a410b821601d20c0c18100e907261c48de8838b345c67b82251bc5069e1588a96832f01d421684eb0bd222ca089c96b06ce01d438f8703076210b428684eb01f20fe44b481131206069c22e82cd006e215c819897512de1cfc92e831f12da0c3471882d9032e0be405a81c50bf62d94391866104d9071603a907909060e7c5a541a780ea13ac694821b011e1764706897c83370bd474f4199885e01d20bec40115d104fe56e8aba821714d414040dd8a2e0a92064c5c7000216fa05dc8111d31029e765800b1a7102361b3803880d701ac0d38315011a2a5c6038a22811b25d40d3819b12720c5427680a7183a39ec54185e5144602343bc801b1486035c1798a63236e0dc454740a7834e1cec54980bb0f1a217c05390aa8177069c511808d0ef21cec549819b1272486459180ad0176035c5318125151e0d9c1c5833f01922a0c40980e9110226ba064c73b0a1a13b483c842d00a22f6413840bb834e143418a84ed1486006c54183b1085a1e8c2f7821b1db6010484a826f01433c041b5855a811b069c0cd8315180e2a5c70e885724322c8c04680ad20aa121c85585fb15060ba4050873b1526029e9828681151e298c1b380368143069c0cd893914860c1c5cd877f0fb21394210850d062a13b473d87190bb217ac1e983a9082a10bc0508a930ce6422c19f8f010b7e3062050c11b034e13b405f826b06e2298c0928a8e811b07dc06b8a932046298a045cedb0b4e10b41d88ea51146209c6cc8341036a0ecc230406b8332069a034c2d30e7d018618a901d1cf6219c315883e806f04fc03a801f0072099c2168037064601841098e9e80c3004c05489892406205201bc075003e14c421690cf027e0dc428889d1131600dc18a901d1cf6219c31580dc806f264401c89d1145204fc03a801f0072)) (q (ReplayFast.packedGroup 6 0x2f042bb8a1680ab016c0588077018e0ff4201812100aa0bf40708edd1972030c66d405580ee04747588403080220b460a80a7022a0152090c0c7045e36ea063c05b018e064c6d140c780b602c403b80c702420bf476e8dcf07120a1a090c0a7022501566a38cdb1c02359c7018cfd00aa38a456b40c78812016c05880c7022707246e740c79a720104410405b816201dc6358c8315da15dc02d835d06c209b400580411d9630e45048439046a0ff462380c718e9016e2cd857715da01dc13f83b1052201140208c4d06c60e5422383a11daa316c63f83ef14064ba46438387074e314402d8c60816301dc0588c6b15da31fc1a88c750226321c129811d911209fc1fe8ed4822731fc1a88c7515da01dc08980db07fe07b462882531d62315c1fe8021182a117c4c68c4c822731fc1a88c750c52094c63f86c906a231d457680771d62315c0898447036e313408ac27f07fa117a089ceb118ae31fc3648ee5189a11340db40b181620d941ba8dc5022620b46b182531d62350c4c2879d1d560a32089c37506ca37145fb80770502044c136843903c1044e0708cb50806030c66b40c1852202d402083630a9a15244768444816316ac0d140438086372a04dc2fd1db9025e6f88db306fa3732044cdaf05ca3712043c1ef04e637c41c28db280fb09fc11b4059a15625aa017c08700fa00bc386805903e60894117810900ae4a5422c8838810f08bc04e407d805e1c3402e881106ed00be02c822f005e15242be805700df0174037402f80b207cc117802f00ae3ac494a8fd7108a13f419292d900160ddc42488111046105438880031df208a2039c1c51b9500be1c5802f00123d8a017c55700b208bc01782bf00b21bc411785d902b611a415e402f80e617c42fa831503620584017407380ba1544037c00906ed01660f9822f0b3615cc064824f0be205242e9809d159d010e1178dfe80630a041c8848505f100861078b0880130d9c004803700b10026004802104a600c2010c00904a601e400481d3050203e40378b3915de02740398161010e0a440108441090200743788105013227d2018c09d04360026037807300f20024044801d006208bc0b080430de61a6c37a8037002601f405f81f7015241d4901919e80fb01f403780730012022400e8219045e058401880430de6066c058407d82c200c4004822f00861bd40ad807900e6064416e80370f6a274410381bb056d010e0aa828100620c4c004820f045e01cc0378161002600040fd85b3026a15741db83f9003a08742018401016205f443e85d70dde023c05485d90c72219c021405b84d21cca018c079076a0024018820f045e01cc037815500260a040448371003a018403e403180b60024117815b00f201cc0c882dd002617e401880970bb2030449d809b076503060ad807900e6064416e805b0bf2002401b8161020a28e4058c20f00de01cc04483fd04721d3a018c0311511025e0ad807900e6064416e805b0bf20024107807900e6056c0c8806f00260a042008089003a05bc1dd83fd06e203e403e84d1087e161c2ae4089841e05540ad828107fa206a02dc07300de004c6118089003a016c03e408980de01cc611801d02de05840ad820d0012083c03c819105ba004c14083b909a210fc03e81bb051615ec336837110cd01f6054824080630ed40ad82dd15060cfc117838d1be100260ad807900e6064416e803700de05540b080130006022400480970162308c1da801d00fa07e4018402f805e35c2018cd9f1af233c468980d90756260453887e302421924018800681630b740588cf11506097449b40b185ba07e204bc07907150226140813d02b601e4039819105ba0024545816100f201cc0ad819105ba002404e803700de05540098a83126e497452089ed03762d4c16b8281027a081c0f385a31d2a2a2c0f3828106262d943308a831482497449b408785020be4147809680b706ec1868f23045500be6bd83811af1002603c83bd02a201cc04e801304ea0024100820303f6264c003819f005e0cec04a805b17da40b41168b711d3a494c9238087011206cc3c8879500fa08ac11f81191d4e0c540588cc719d205540b98d0a816302c46788265141d02c623781bd0d761b1c36685f91bca378c112874e80b701e4009809d00e60ef40a8827500120804101802f012a27ba017c3bd1ae200bc651822d250500be003819f1d3a494c92381b300fa332c08c8ced005e3f140aa879102e6343a004c079077a0544004809d00b6027403c82750c42368a02dc07904ea0e043108dc48013004c04e8079077a054413a805b082201cc0988da119a23a7492980a90676025403e82c712ea00246ad86490366001c5b88119033e1e44679815502e63452004c0b11b8601e46d08037002611bc0d08009000e2dc43c88e270e9207540ec811d0b2a34542448dd4801306846d0807303fa06ec6bd811919e6055468a8763052a0024496405b80f20ef40a8809d00260a04089807904ea01bc1de809d0026494c65283c902620e0494182c70182016c66540c1877a494c0608ef9045a12cc093411384ea0ef41dc8415248e329409883811b4a184c6d140d3854a0ae4140837306ce2cb407c815f0649032e14082cd0196056c0a7810d1eea16941b380f9076a04dc02b832506e6057c59640cb86ce10e41d682a5059a) (ReplayFast.packedGroup 6 0x1ae204dc029049e07944f68ba9247602fc2f285b30b890206190802903ca403c8db885f144229843c682cf045e092201dc029065e2882014c02907de029c0408447002624dc54589ed00562a2418584e7000625cc283803b14c20a7c18e8a41022e030c4d6403b813626b2014c029010200ac01d40c385aa06ec8f340a7810200ac5448a8b002624dc074810f228e18f4520409b93da01c45104029810227b40158a8900522a3404b80c90b8e435c5104097867e0e2c1368083070e0fbc0658439045e0ff460c8946810300ac544808101170e2c19f81f9010f0ed4041cdc3045e37c2040c00312e6004c49b8a8b13da2a0c92e8a41061a00ac5448fef1096387481a80e9010220145308f8301e9020600989371516139c185802b15122a0c7f788530eb605e4047925d148240d407489ed0d6e26b416a8676805705440148a8d02660fbc1788a61049604940768157002624dc54584e7061600a454682f114c204cc1f78f830f0e387c3838639063a141c0928f9301d227b412586f50dde022c095802b0d2a170c80c8b53148100a6009893715160c2c27386f702ca22d4001897313da2884014808702d60fbc8db8a6105a601c41918145148202043bc884b1c5e05dc38380e90c7209a404181af012d020619085091c3a215c12a8b2324321c9482a80810b9e1d340df409781fe2d5c16982130616139c3bc884b02f21c2404785d90462480c8c082e7207227841ad801c810709b419085090616139c37b816508d2119431c8435228e1f0c07580ef1096387442b87d104aa2c8c82a80830b9a0702043c029000625cc0098a21126e2a2c4f6830b09ce2a0c92e8a4105b2021c117814514c246dc1f783670136175404b409b801202e45728162812f0b6418683210a120c2c273811b02aa053c890921900ae0c041cd85fb0f0e1c242cd90050bb23402043c013126e2a2c0018a8324ba290401489ed12e60c84284808714420d9c17783ef097646dc02f8a60810f0b6418584e7001a055418081ed109900a600989371516000c4b9871f15121cfc01483ef06ce05ac19f81f9076a37c203fc9af175a26b2029c1550019011e117800c801f003c0058357250d00fe6e4837518ed00f6020852280770664065403983a60bba012c6ff088602d2006c00d004a00e401d8009026a0fbc7b1817d0de628a41c386c4807705840064025804a0034076803900ba002404b83ef1ec6212423a83c2807304dc0064025801a00940ad8259052e0e0a012c253001a002401d83610a920aea006c00d004301fc01080250072375c1c48c8480730dd41a88c7a804b01fc01080d119010086010828105ea08dc0e98edc80430a5c053400d801a021c0128c810042094c6ff8df118120cdc07c811d04fe10040d68dfd1bf215843148039026a3dd43098122807316346b28ba3130a1e7c14987ff0bfa1a2a010cc81181203e420185a504a6008466c812906ed009600680ed004a00f404380f904a600e408e8eb1022a00fc1ba8c59191e2634627403f9c1235244c68cfe807b2be41ba8c188073094c0108c14804b003404380ed007211d41f782811eea011c070802504a62222012c03908ea021c0d68153004900e664883751c1500960128375191e31640e88c4e804b38246a481d119fd0036012800b07fa094c76683b50806048401c805301363334009800d01da030c653803f007a0b7c6998cef0dd226340ce409b8aee2b0c1cf82f31db9014e07c8af9013631ba01cc02500163b341da8253041e00e400983fd0502166c090800d01da0cdc029812f15f21ba436d810718c6058c16f8c910532239461d80f3017e16f2012c025024104a6009881d018632da090cc8108060faa012c121004a014c0948281076a03b409786e90db6318c6488f750532094c01c847a825f014c09483b508de1aec07c819d089206f43f88fa315f2166c07683fd08020dcc646820f0e9e3244377859106662e4414d8c5c8253100c6258ecb04a6004c40e83e28243094c69c402598de100c666825300260094765881d0186329a012c3fd04fe2f3407c82fd041e03e45e6874f01da31bc1da802519de058c09082db0dd2073c0ce898d1a6500966e080130d7603e4076815d025e35dc377825f05060a641618d330f62009413e40ed8252346412981291a32066468e81491a3e04a468c8b6116c60e041ba8d1101da314a0a4c137025234640cc8c5316c22d8c68e80531a223b74053826d250104a614b81290c4a347a094c41704fe188c30e8d231a4a04a40a440178b36005a0b7c57d0949057e2ae88fb230105460018972826f002462a4067855a015a00ad0bf002a413a018c067021a0a040184135833220b2098c6b306463d040d580b10371049e0e3867117862492033c28105ba0d5c018c03100cd048616c82d50b8d044e2d285408053139c18586f70a0e059c33f832103d63f7c9828ffd10b6217c71f82e30f1a00a40c440c7903a0ddc765854925be015c923803502010306004805681631acc2cf86af0c660aca044c43b0c560d6202dc0c11829011602d8045045e322a022c045045e016a022c04500a637da02dc045066e0b94044805318e901560e982531d2d011603b80b100b6031c02a81d304fe094c1d882910436010408985770b364ad40228a0914064ba41d3816280ab02c402a80c79822))) (q (q (ReplayFast.packedGroup 6 0x2b473682a301420dac7c28257100203b419a899480f7029400f81d30e3e1cfc2f780c9013e01543d1831504a61624137807b00620fbc33f90b5070e300c0568e2d0545029635d801e80c30dc40f286fb1d66018204ac1dd026241a200fc003003d023e2fb818f084202ac65f408d84fe0be2030c27f00c1022e13f80b280f709fc138407584fe039a037c27f027101a613f83f880cf09fc537406584fe3b5202dc27f11a1011613f87ac807709fc88c403384fe2dba015c27f1d75008613f8414803f004c00f8021005624fc019804500ce09fc54484e502ce2aa437c85091452016c524801b0ef2387442b8b23243242ac82a80ad023619e42fd803b07de052c23b8a5b0fa20ea409a84148077387490c811b06ce00ea02dc213062a1bec02f8a69236e0fbc1b384df05ee00f411783b50181011618a837f0bde2aa414882e9011e26d4514877908d63fac53481bb236e29241f7817b059a2a4a019c9f5005709fc00f81e5049e04f4015825305de02a42e8801680570ce41a2806b002209fc09e824f0df607941778195012a016a010c27f003e07944bd81f7049e04f420b896906720d14061806b00220e8c3e785d90efe1f641e882ef0129007e022801f12f625f45288973004203fc4bf402194a225cc4b4871f00420fbc129802b011e027c04c8f291c1a1de43c185d910ae215497b87c312d618e40a2810312da1a4c34e925d12ea01945ca815e80570fbc38f8a5112e6074c4b482eb01a2258442b92f712d6082c5b2825a80431c7c52880d4803f011400f8aa7009201a45558a2b00de002404e80b906ce46043bc83c700420894019802b01e213945cd8813003627f418280e91496076c1cd83710ab900ce13f80f9013a0ec4166829100aa26dc1fc8a9519ba023c962804109c2077c01989fc80df01a45558a2b07de070c4db846b13ed01a61968a2a803f01145288011066201145288011003e01a2018c0cb006208bc083401f83a6094c166801f05220154020806f05f627e44dc83e701320cd43aa406f95520d9c0074069808a294400881d307de141c129829705d638747c1806f00ea2aa44fc8069137228b48e68323042603cc1234075849627d44da80eb145101be53482fb14d9011649f89031282011449b806f01fe250a037c915120e01bc1f791b7125611ac486406f920e0ba44258253122a0b341b3801f12720a4402a8fa900820d8c49083710a9a2434186813e808b25041de80a709c617844a1806f07de00240468367008a00bc2fb800d0236053c90c87871c3e1c1492f80a50c7208ea037c941014e250c48a91b71256022c42a925f121a05144904067865e28a202dc2ef001a2f346d9837b1d660fba01ec27f03ca0bbc11b80e1001a0554033810a806b2d740c04033803a20040428032802b0094187400f84a600f40078571042a00d402e80030026007c080807b1e723d2486b8376801f094c15881d305f60ed402b810909fa409c06b800f0906005421f8371083623ec03a403d84a61bf402a8291258a01041b1854900de042406b805b068211041b9803d10022742088c27f04a60ec406b8a6f0682236203bc27f0df6094c1d881d300aa01dc17e82711daa294c111407797a601dc30a861f17f201445f840ef852e094c1d88871032e23e41a5808101de1c34153846902b2098a087c1d304ce0d2c1f283a4820f09fc1a4800c814309fc12983b103a6129c0508b6481ff092c14b401984fe099c1d88291016a01545b7917d1f0a006411e40f385a204b2023c26d008d03be136811081db07946b740d3859a034a075c26b02d1003e1a7800e81c3079411940158902005206bc1d30b4d03461298cc48193094c798402582da0092061c1e5175102fe1368462802f32dc58b800d01f205541078c3b06ea005c65d4005800a029e1968914800b241c48685e109c61c0c16a800512562fd41288091201202fc31c88550e090016144890d03760b5421085e109c60ef418e8005231218e4382884b10aa387405f80a707dd001618e893f1272001440b870507de212c70e80a6817f1e3c14486fd1f0624ac48a805f121902ae1178cac814f04cc49f80a702360614056902f1229029e0998367001a0ed419f802f045e373a016c7830f1e024c5cd881309ca006c4fe830501d24a645158a4b04a2017c165802c81171e0c89f83bd122a241c4868071236e24aa040c5ef0a3d019e1cc83b4808f2cb40e583ac8077011c05c4011802624dc01486fb00220ac40018a8d12e600ec5448a2101022a0c0458a61014e02fc52083110156019a05fc1a5244616841f740a7811629840408a83005200441588a8d000625cc0098a21126e0b8416781dd14822bd454d408b81020044014800312e60ac4546803b151246dc1f783670115019e18886fb01ae0b2c1288245039a37740334081810227b204dc2cf0dc6058a040c02900220ac4546803b000625cc06583ef236e2984510846b135900ee014801104fe04f2008c9ad005200ec163897300222a342848080802309fc0f286fb04d606a4197801113a23acc0304081807600a40408371017e27b2040c19900760b1c4b9803714c20c7454486812156217c3c681890236011a01dc00312e60fbc0cc80130052079449b803b151a0204544824f03ee0b6c520809b14c249c4541811f068a4904924843b1046) (ReplayFast.packedGroup 6 0x20a002c0a5003e002448a801d07de001414b858900321edc1b4836b0042482488886b512560054318881700de24e2010c9150032241c14b80eb121900660528297122a0074483873f01de007c05283ef128624e4190867f236e42d42488f2d125602b408d832303ba0b3c15180b10a9d001600f8009122a00740cc83ef126e10840108491000a250c8db892b003211ac4834019815200940164005803e24dc48a801d07de0cbc30787b7128224e4002890d00322484056818d125601c4483401983320062010c0a50012245400e81991b9a0084041802f0e7e241c03c80570052084c18a8af1233249f495d83531e5500be0cc860f0c36371a010c0a50012245400e81991b9a08945e9836918aa1f1c010802f065e1edc486821300723b442e08dc922222bec09380bf049a09e201cc0a506560cbc0388e8b081200ea017c0a50e7e00a414285c104b6087c3598dca805302a401682ff195100860cc841124f90076052801f07de0cfc1c58387010d003e166800e8033008477a834707720dac02340178c72034a005c0390696043c1b482a70591002600e8019003e05c400b800907de002c05690b503a6088c129806306ee051c15889f88017074c11182530546212400580a300ba085418f8ac700ce05ba004c0a5052e03e41d8825303a600c4034800f076a1cfc0048109013a030405a829119ba0dc4241874f087e30a402080cd02320e2c00f800700e600a435e803e805333cc68a8dd3131a020a00bc02902e217441c580a9002e09ac01790cf031e32b2014c38b02e202a401485d1002f005c6594029814a1cfc4fc81710ba227b4272802910b638fc0bc8305219e01d2014c01f260a42ac1f78681006e279200cc36702e20074014801901520664158802513f200b600f83ef186e42d200cc019004b01e44c4401993a2029414b802900321c342f185d9032e0ec40cc82b103ca0124077809d004a0a8c0f184a5009600b423683fb008900b6052801f07de1acc016927d016e1b1c062402d85aa00b2025c04b003e0b3c2368045164a2c743668b32804b007c0cc809d07de02b485a89b90cd600945a5834f22f2085413b804b059e0774102404b803e0fbc85a81a7102e29b2024c0290032065c0cc804905460da4164802516960d3c02b404996ca00940cc805706d610441a783ed0e5d006600f80a5030605c414b8029032e066415886fb044e133c47c805505460d9c00c80b5069e0da43e386071c9a0fbc05082ed020a0b14016c01f034e06941214029814a05c401480a9052e1cfc01682270546183c4e8402d814a00a42ec817101520a5c39f83fb1312029406b84350332027404885071e860ec40e9818300f2015c72e82a3006602b404281590f6e00ec04d8679023611fc776818680530664014809d009100a60168871005100b60b88183005a0126148802982e217440478028805b029441385f703a60ec414b821501a21cfc0da834f0be60a8c1b583970552035c22280e501c648fc06f8e250076058c7c882cb0631007600e804b005a0504014402d80920074025802906ce007c528804b012200b443093051556014c00f80a50f6e012c0488171222229ac904829f0be2014452540538c1e294412d89b68093007c00e804b00a60e1c1c68091014a00440c18a51152a0124065405184260142029c01f07160cfc04180a50769012e02f831500ea0044049822f00d6014c11780c30bca01dc0258993014a0ed4030813502fa08244c84077845e32da035c01f045e030c2f28315070e0e341f7806b06e22de203ac0a503ca05c4008807d012600bc1838075076a00c444480c080eb007c1c583ef070e031c654405f803e0c5437d819905620044049836707de017c0358075145a01dc00d829f0efe29b43ec807b060e460433286530e422d940f481f080f710842ec85eb07a20cdc4dc82a7094a096a03bca4d177e26e203ac01f03ca0bbc37d819905620fbc02f806b0a0e024c27281670df20c9c33f90b5260a1de4056885b11a605d40748369014a0c5403a843508763bd43d48ffb10ce036c18383bf078211646d44075814a050c1ac8a0d055e23a202fc01f0a0e205c2488437034a017c33f91ed2609017e5368a4d00be28b2028d141205d00c605280ca803b007414b402b803e0e2c1d5401d803e02942c481d3005600742f787a300aa0324614803107de0e1c03b401d814a1cfc0158589001e07d400e860f06820a8c04680bd169d0076052801f0056162439f800f00620fbc1c3850703ea074c0c1801d052203442f38051054603740568063098a01bc85f872d1f560c6c0c58787062e29aa028c00f03a603442c58b0300cd007605281f50762094c04f809900660074028805d0212015c1aa811080570d9c052802b0e7e16241f7807b00ea007c54a81a5102e292c535805f145501ee00f8253077a0bac44980af1c3a01fc7c18a2314ba298a015c0a503a617bc0648099076202043d1826b00f6162401580ad06ce02941f789b90226007c54b847d034a29b4526813b11ca0ad2015c0a503a617bc064809900aa0d3c1d88081032e1e8c18a82a306ce02841b4836b09523e142ae82a9100203b410b802b01fa0cd4891816304f640b203dc01f014a0ec40e9871f0a121cfc2f783150f4601540648581013e01ec28f836707de19fc98290b510ba)) (q (ReplayFast.packedGroup 5 0x1400f8013120625cc528897d006e0cfc4b7800b12da0c4426f822f0079002e002801f003621b4160877d12ea1d6400b86d28013094c003c02500030294002801f0026240c4bf83ef001625cc2108a5112fa00440068491000225d435986cb000e25b400d877910ae01644b4825b0011003600f8005014a004c481800b12e629444be81e507de1084008807d0df60e8c00c8bd31b9632a400683150652007411082af05560a8479e896b03e20c0c1e28a548023066400f80a5067e0e1c04181d70085002e12980a5003e00140e9897f07de1414009890302ca1be4010807d0e7e002c4ba81a509c210dc248896d002217ec256885b0fba1ea41d489690f4617bc31c888306bd004601080050622002c0e983b10546258402d836912d60b543fb8b7b1085001e018801f014a09b403e87290e7e00843598e2d1b360ca440c82a701120c8c1a9815d029e02c479e80951f65000600f8005004200a4248800312ea001c15880010d7e004400a87c31126214c3ad913f12e50056002897c802300141444001800a007c00382b1005212440018975004200ac63c801100020ef41a58da9004e0d0c3e4876500da033c0268cb119a610443db83b10065000600980150002008c06d8fd3006a031401692a319a5008e0028973000a17844be4015814a001405d896715b62592008c0a5000a007c0148491000625d4010826d00fa00ac63c8be90b1200540084007800a007c05280290922000c4ba802104da01f401585890e7e002c01d8be918f2001c008cd8300ae37540ab815d066e1b2468b8cf71bc611c423980650752001406c8023009e2f9c5f58013004201b43b08eb501ee00441d184e50fa5001e002801f014a00a4248800312ea0084015803b18f200bc0ab815d1a2e1f1c02782791b5207fc0bf8006805f001400f80290922000c4ba826d00fa00ac01780a5003e0014010849112ea004c39f800b000a007c248897508de008400485b5000200ec062802d19a6053495180fb0c0e1d2a01dc01f000a00e633f897e805f0014052801f005212440018975004209b403e873f001600ac0098163021a00b436384751a1500b663c80c5019e334c7958cb08057007c0108161073a360a014c3ef004b0d9c010c0a5076a007c01280310041009600f8005000625d41c6802a80430fbc1c3802a803b0c1c6988e2d1e7d006605485d1195100561338aca801b0294359814b1b950026002800312c100160098009122a0014006832b06ce029400f833f0716022c04b8014801b007c00c8199045e00dc006811b128648643c6885f21561a04495401986ce029400f80cb067e0e2c1da801586f2) (q (ReplayFast.packedGroup 2 0x40098903001600341978007001225f2006c00512e6004c000800b12060cbc528897c801700144b5400987de007c00282530042224c0578974800f00041b3800e8003001400f8001000e066400486810cfe0fbc01b896e800f008400380f4801300144bf4007803e001401c80018002001c0048199014a) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31988 : (runProg 6 (evenMask 217) (s31988,get4 s31988 0) p31988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h56 h64 h76 h80 h96 h99 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31988 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,(R Z5478 u22 22),Z1031,Z1031⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z6644 u108 108),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R (R Z2813 u23 23) u39 39),Z7833,(R (R Z2813 u23 23) u39 39),(R (R Z2813 u23 23) u39 39)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4326 u22 22) u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1351,(R (R Z5716 u32 32) u96 96),Z1351,Z1351⟩,⟨(R u99 Z2229 99),(R (R Z6868 u64 64) u108 108),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3006⟩,⟨⟨Z491,Z4731,Z491,Z491⟩,⟨(R u93 Z1498 93),Z6046,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z7285,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z722,Z5282,Z722,Z722⟩,⟨Z1832,Z6408,Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z7709,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,(R (R (R Z5533 u23 23) u32 32) u96 96),Z1131,Z1131⟩,⟨(R u56 (R u8 Z2046 8) 56),Z6680,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z293,Z4458,Z293,Z293⟩,⟨Z1390,(R (R Z5744 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2263,(R Z6991 u64 64),Z2263,Z2263⟩,Z3037⟩,⟨⟨Z529,(R (R Z5116 u32 32) u96 96),Z529,Z529⟩,⟨(R u29 Z1569 29),Z6130,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2456 u64 64),Z7390,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5350 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1857,Z6512,Z1857,Z1857⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7742,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3857,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1196 u88 88),(R (R Z5599 u32 32) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),Z6740,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2964⟩,⟨⟨(R Z347 u72 72),(R (R Z4531 u32 32) u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1417,Z5851,Z1417,Z1417⟩,⟨(R u109 Z2319 109),(R Z7035 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3056⟩,⟨⟨Z550,(R (R Z5146 u32 32) u96 96),Z550,Z550⟩,⟨Z1733,Z6196,Z1733,Z1733⟩,⟨(R u49 Z2494 49),(R Z7545 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3313 u96 96)⟩,⟨⟨Z923,(R Z5379 u20 20),Z923,Z923⟩,⟨Z1930,Z6552,Z1930,Z1930⟩,⟨(R Z2676 u120 120),(R Z7768 u64 64),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1317,(R (R Z5654 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2182,Z6834,Z2182,Z2182⟩,Z2987⟩,⟨⟨(R u65 Z446 65),Z4595,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1472 29),Z6000,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2336 45),(R Z7169 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3085⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z5197 u20 20) u32 32) u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1761 u97 97),(R Z6290 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2524 49),(R Z7611 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨Z969,(R Z5441 u22 22),Z969,Z969⟩,⟨Z1963,Z6614,Z1963,Z1963⟩,⟨(R u56 Z2748 56),(R Z7814 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1038 u88 88),(R Z5507 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z6650 u64 64) u108 108),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2830 103),(R Z7841 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4359 u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R (R Z5722 u32 32) u96 96),Z1356,Z1356⟩,⟨(R u99 Z2235 99),Z6876,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3018⟩,⟨⟨(R u76 Z498 76),(R Z5089 u22 22),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1507 29),(R Z6076 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z7324,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z5316 u20 20) u22 22) u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1836,(R Z6424 u108 108),Z1836,Z1836⟩,⟨Z2575,(R Z7715 u108 108),Z2575,Z2575⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z5539 u23 23) u32 32) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 (R u8 Z2050 8) 56),Z6692,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z297 u72 72),(R (R Z4471 u32 32) u96 96),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1400,(R (R Z5751 u32 32) u96 96),Z1400,Z1400⟩,⟨(R u45 Z2297 45),(R Z7009 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3043⟩,⟨⟨(R Z535 u12 12),Z5126,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1593 93),Z6148,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7493,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3242⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5360 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1871,Z6528,Z1871,Z1871⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7746,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3525⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z1200,(R (R Z5605 u32 32) u96 96),Z1200,Z1200⟩,⟨Z2150,Z6744,Z2150,Z2150⟩,Z2970⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4543 u32 32) u96 96),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1441,Z5958,Z1441,Z1441⟩,⟨(R u109 Z2323 109),(R Z7127 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3066⟩,⟨⟨Z557,Z5162,Z557,Z557⟩,⟨Z1737,Z6212,Z1737,Z1737⟩,⟨(R u113 Z2506 113),(R Z7556 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩,⟨⟨Z929,(R Z5400 u20 20),Z929,Z929⟩,⟨Z1940,Z6564,Z1940,Z1940⟩,⟨(R Z2680 u120 120),(R Z7800 u108 108),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4211 u32 32) u96 96),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1323,(R (R Z5660 u32 32) u96 96),Z1323,Z1323⟩,⟨(R Z2186 u108 108),Z6842,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2991⟩,⟨⟨Z459,Z4615,Z459,Z459⟩,⟨(R u93 Z1486 93),Z6008,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z7240,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3093⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5211 u22 22) u32 32) u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6364,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2528 49),Z7625,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3413⟩,⟨⟨Z980,(R Z5452 u22 22),Z980,Z980⟩,⟨Z1967,Z6622,Z1967,Z1967⟩,⟨Z2777,(R Z7818 u108 108),Z2777,Z2777⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5518 u23 23),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6656,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R Z2835 u120 120),Z7846,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u8 Z249 8),(R (R (R Z4378 u23 23) u32 32) u96 96),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1360,(R (R Z5733 u32 32) u96 96),Z1360,Z1360⟩,⟨Z2245,(R Z6883 u64 64),Z2245,Z2245⟩,Z3028⟩,⟨⟨Z502,(R Z5099 u22 22),Z502,Z502⟩,⟨(R u93 Z1533 93),Z6086,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7361 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3199⟩,⟨⟨(R u80 Z757 80),(R (R (R (R Z5329 u20 20) u23 23) u32 32) u96 96),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1840 u35 35),Z6440,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u49 Z2586 49),Z7720,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,(R Z5544 u23 23),Z1146,Z1146⟩,⟨Z2067,(R Z6708 u64 64),Z2067,Z2067⟩,(R u113 Z2933 113)⟩,⟨⟨(R u8 Z305 8),(R (R Z4514 u32 32) u96 96),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1406,Z5788,Z1406,Z1406⟩,⟨(R u45 Z2306 45),Z7014,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3047⟩,⟨⟨(R u76 Z541 76),Z5135,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2476 80),Z7523,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3261⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R (R Z5367 u20 20) u32 32) u96 96),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6540,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2662,(R Z7752 u108 108),Z2662,Z2662⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z5612,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,Z6774,Z2157,Z2157⟩,Z2976⟩,⟨⟨(R u8 Z366 8),(R (R Z4550 u32 32) u96 96),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1448,Z5974,Z1448,Z1448⟩,⟨(R u109 Z2328 109),Z7146,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u76 Z593 76),Z5175,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1752,Z6252,Z1752,Z1752⟩,⟨(R u113 Z2511 113),Z7580,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3325⟩,⟨⟨Z934,(R (R (R (R Z5420 u22 22) u23 23) u32 32) u96 96),Z934,Z934⟩,⟨Z1947,(R Z6568 u64 64),Z1947,Z1947⟩,⟨(R u113 Z2708 113),Z7804,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4243,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1330,Z5677,Z1330,Z1330⟩,⟨Z2193,(R Z6856 u108 108),Z2193,Z2193⟩,Z2995⟩,⟨⟨Z477,Z4671,Z477,Z477⟩,⟨(R u93 Z1490 93),Z6016,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),(R Z7265 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3102 u108 108)⟩,⟨⟨Z671,(R (R Z5258 u32 32) u96 96),Z671,Z671⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z6374 u108 108),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2532 49),Z7689,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3425⟩,⟨⟨Z1017,(R (R (R Z5458 u22 22) u32 32) u96 96),Z1017,Z1017⟩,⟨Z1971,(R Z6630 u108 108),Z1971,Z1971⟩,⟨(R Z2781 u120 120),(R (R Z7822 u64 64) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3769,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R Z5525 u23 23),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u56 Z2042 56),(R Z6670 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2846 56),(R Z7852 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z283,Z4422,Z283,Z283⟩,⟨Z1370,(R (R Z5738 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2253,(R Z6958 u64 64),Z2253,Z2253⟩,Z3032⟩,⟨⟨Z510,(R Z5108 u23 23),Z510,Z510⟩,⟨(R Z1552 u96 96),Z6108,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7376 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3207⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z5341 u20 20) u32 32) u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u99 Z1850 99),Z6496,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2603 113),(R Z7729 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3850,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1191,(R Z5585 u23 23),Z1191,Z1191⟩,⟨(R u109 Z2110 109),Z6726,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2946⟩,⟨⟨Z343,(R (R Z4519 u32 32) u96 96),Z343,Z343⟩,⟨Z1410,Z5801,Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z7022,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3051⟩,⟨⟨(R u76 Z545 76),(R (R Z5141 u32 32) u96 96),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1723,Z6180,Z1723,Z1723⟩,⟨(R u49 Z2490 49),Z7541,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3296⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5372 u20 20) u32 32) u96 96),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6544 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2669,Z7761,Z2669,Z2669⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),Z5633,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,(R Z6805 u64 64),Z2170,Z2170⟩,Z2983⟩,⟨⟨(R u1 Z408 1),Z4579,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1455 76),Z5988,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2332 45),(R (R Z7157 u64 64) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3079⟩,⟨⟨(R u76 Z599 76),Z5182,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1757,Z6272,Z1757,Z1757⟩,⟨(R u113 Z2517 113),(R Z7605 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3333⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5434 u22 22),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1956,Z6606,Z1956,Z1956⟩,⟨Z2734,Z7808,Z2734,Z2734⟩,Z3675⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4266 u20 20),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1347,(R (R Z5711 u32 32) u96 96),Z1347,Z1347⟩,⟨(R Z2210 u35 35),Z6861,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z2999⟩,⟨⟨(R Z483 u12 12),Z4703,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1494 93),(R Z6026 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R Z7271 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z695 u16 16),(R (R Z5263 u32 32) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1818,Z6388,Z1818,Z1818⟩,⟨(R u113 Z2552 113),(R Z7705 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3451⟩,⟨⟨Z1024,(R (R (R Z5463 u22 22) u32 32) u96 96),Z1024,Z1024⟩,⟨Z1975,(R Z6638 u108 108),Z1975,Z1975⟩,⟨(R Z2786 u120 120),(R (R Z7829 u64 64) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1035,(R Z5479 u22 22),Z1035,Z1035⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z6646 u108 108),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u103 Z2827 103),Z7834,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4327 u22 22) u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1353,(R (R Z5718 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u99 Z2230 99),Z6869,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3009⟩,⟨⟨Z492,(R (R Z5062 u32 32) u96 96),Z492,Z492⟩,⟨(R u93 Z1499 93),Z6062,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),(R Z7291 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3158⟩,⟨⟨Z724,Z5302,Z724,Z724⟩,⟨Z1833,Z6412,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z7710,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3797,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1138,(R (R (R Z5535 u23 23) u32 32) u96 96),Z1138,Z1138⟩,⟨(R u56 Z2047 56),Z6682,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨(R Z294 u72 72),Z4463,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1393,(R (R Z5745 u32 32) u96 96),Z1393,Z1393⟩,⟨(R Z2265 u12 12),Z6993,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3038⟩,⟨⟨Z530,Z5120,Z530,Z530⟩,⟨(R u93 Z1590 93),Z6138,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u16 16),(R Z7391 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5352 u20 20) u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1860,Z6516,Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z7743,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1197 u88 88),(R (R Z5601 u32 32) u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6741 u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2965⟩,⟨⟨(R u8 Z354 8),(R (R Z4534 u32 32) u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5854,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2320 109),(R Z7067 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3060⟩,⟨⟨Z551,(R (R Z5147 u32 32) u96 96),Z551,Z551⟩,⟨Z1734,Z6202,Z1734,Z1734⟩,⟨(R u49 Z2496 49),(R Z7547 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z924,(R Z5380 u20 20),Z924,Z924⟩,⟨Z1931,Z6554,Z1931,Z1931⟩,⟨(R Z2677 u120 120),(R Z7797 u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4146 u32 32) u96 96),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1319,(R (R Z5656 u32 32) u96 96),Z1319,Z1319⟩,⟨(R Z2183 u108 108),(R Z6838 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2988⟩,⟨⟨(R u65 Z447 65),Z4599,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1483 29),(R Z6002 u108 108),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),(R Z7172 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3087⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5198 u20 20),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1762 u97 97),(R Z6292 u64 64),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2525 49),(R Z7613 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩,⟨⟨Z970,(R Z5442 u22 22),Z970,Z970⟩,⟨Z1964,Z6616,Z1964,Z1964⟩,⟨Z2768,Z7815,Z2768,Z2768⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1039,(R Z5508 u22 22),Z1039,Z1039⟩,⟨(R u103 Z2019 103),(R (R Z6651 u64 64) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2831,(R Z7842 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z232 65),(R Z4363 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,(R (R Z5723 u32 32) u96 96),Z1357,Z1357⟩,⟨(R Z2238 u108 108),(R Z6877 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3021⟩,⟨⟨(R u76 Z499 76),(R Z5090 u22 22),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1510 29),Z6078,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),Z7345,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3183⟩,⟨⟨(R Z748 u16 16),(R (R Z5317 u20 20) u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,Z6428,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R Z7716 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z5540 u23 23) u32 32) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2057 103),Z6696,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z299 u72 72),Z4474,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1401,(R (R Z5752 u32 32) u96 96),Z1401,Z1401⟩,⟨(R u45 Z2298 45),Z7010,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3044⟩,⟨⟨(R Z536 u12 12),(R (R Z5127 u32 32) u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1594 93),Z6150,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7500 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5363 u20 20) u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1879 45),(R Z6530 u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2628,(R Z7747 u64 64),Z2628,Z2628⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1254,(R (R Z5606 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2151,(R Z6747 u64 64),Z2151,Z2151⟩,Z2972⟩,⟨⟨(R u8 Z360 8),(R (R Z4545 u32 32) u96 96),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u76 Z1442 76),Z5962,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2324 109),Z7129,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3067⟩,⟨⟨Z558,Z5163,Z558,Z558⟩,⟨Z1749,Z6224,Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z7559,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3318⟩,⟨⟨Z930,(R Z5401 u20 20),Z930,Z930⟩,⟨Z1943,(R Z6565 u64 64),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z7801 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3653⟩⟩,⟨⟨⟨Z141,Z4215,Z141,Z141⟩,⟨Z1326,(R (R Z5661 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2187,Z6843,Z2187,Z2187⟩,Z2992⟩,⟨⟨Z465,Z4619,Z465,Z465⟩,⟨(R u93 Z1487 93),Z6010,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),(R Z7247 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3096⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5224 u23 23) u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6369,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2529 49),(R Z7626 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3417⟩,⟨⟨Z985,(R (R (R Z5454 u22 22) u32 32) u96 96),Z985,Z985⟩,⟨Z1968,Z6623,Z1968,Z1968⟩,⟨Z2778,(R Z7819 u108 108),Z2778,Z2778⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5521 u23 23) u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2023 103),Z6660,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u56 Z2841 56),(R Z7847 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u8 Z262 8),(R (R (R Z4379 u23 23) u32 32) u96 96),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1367,(R (R Z5735 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2247,Z6893,Z2247,Z2247⟩,Z3029⟩,⟨⟨Z503,(R Z5101 u22 22),Z503,Z503⟩,⟨(R u93 Z1534 93),Z6088,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),(R Z7370 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3201⟩,⟨⟨(R u80 Z759 80),(R (R Z5330 u20 20) u23 23),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u99 Z1845 99),Z6444,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u49 Z2588 49),Z7721,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),(R Z5548 u23 23),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6712 u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u113 Z2934 113)⟩,⟨⟨Z340,(R (R Z4515 u32 32) u96 96),Z340,Z340⟩,⟨Z1407,Z5797,Z1407,Z1407⟩,⟨(R u45 Z2312 45),(R Z7015 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3048⟩,⟨⟨(R u76 Z542 76),Z5137,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6158,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2477 80),(R Z7530 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3263⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R (R Z5368 u20 20) u32 32) u96 96),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u109 Z1905 109),(R Z6541 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2663,(R (R Z7753 u64 64) u108 108),Z2663,Z2663⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),Z5614,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,(R Z6778 u64 64),Z2158,Z2158⟩,Z2978⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4551 u32 32) u96 96),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u76 Z1449 76),Z5976,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2329,Z7150,Z2329,Z2329⟩,(R Z3074 u64 64)⟩,⟨⟨(R u76 Z594 76),Z5176,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1753,Z6256,Z1753,Z1753⟩,⟨(R u113 Z2512 113),(R Z7587 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3327⟩,⟨⟨Z936,(R (R Z5428 u22 22) u23 23),Z936,Z936⟩,⟨Z1948,(R Z6602 u108 108),Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z7805,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4247,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1341,Z5695,Z1341,Z1341⟩,⟨Z2196,Z6857,Z2196,Z2196⟩,Z2996⟩,⟨⟨Z478,Z4675,Z478,Z478⟩,⟨(R u93 Z1491 93),Z6018,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z7266,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z692 u16 16),(R (R Z5259 u32 32) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z6376 u108 108),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2549 113),Z7691,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3427⟩,⟨⟨Z1018,(R (R (R Z5459 u22 22) u32 32) u96 96),Z1018,Z1018⟩,⟨Z1972,(R Z6631 u108 108),Z1972,Z1972⟩,⟨(R Z2782 u120 120),(R Z7823 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R Z5526 u23 23),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u8 Z2043 8),(R Z6672 u64 64),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z290,(R (R Z4427 u32 32) u96 96),Z290,Z290⟩,⟨Z1380,(R (R Z5740 u32 32) u96 96),Z1380,Z1380⟩,⟨Z2254,Z6982,Z2254,Z2254⟩,Z3033⟩,⟨⟨Z512,(R Z5112 u23 23),Z512,Z512⟩,⟨Z1553,Z6114,Z1553,Z1553⟩,⟨(R u109 Z2424 109),(R Z7381 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3208⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z5342 u20 20),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u99 Z1851 99),Z6502,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7730,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1192,(R (R Z5587 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u109 Z2115 109),(R Z6730 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2958⟩,⟨⟨(R u103 Z344 103),(R (R Z4527 u32 32) u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1411,Z5816,Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R Z7026 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3052⟩,⟨⟨(R u76 Z546 76),(R (R Z5142 u32 32) u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1725,Z6184,Z1725,Z1725⟩,⟨(R u49 Z2491 49),Z7542,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3302⟩,⟨⟨Z920,(R Z5375 u20 20),Z920,Z920⟩,⟨(R u109 Z1917 109),Z6546,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2670,(R Z7762 u64 64),Z2670,Z2670⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1299 93),Z5635,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z6813,Z2171,Z2171⟩,Z2984⟩,⟨⟨(R u65 Z434 65),Z4583,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1459 76),Z5990,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2333 45),Z7158,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3080⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5190,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1758,Z6276,Z1758,Z1758⟩,⟨(R u113 Z2519 113),Z7606,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3337⟩,⟨⟨(R Z960 u20 20),(R Z5436 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1957,Z6608,Z1957,Z1957⟩,⟨(R u56 Z2736 56),Z7809,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3677⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4270 u20 20) u32 32) u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1348,(R (R Z5712 u32 32) u96 96),Z1348,Z1348⟩,⟨(R Z2211 u35 35),(R Z6862 u64 64),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3000⟩,⟨⟨(R u76 Z486 76),Z4707,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1495 93),(R Z6028 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),(R (R Z7277 u64 64) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z696,(R (R Z5265 u32 32) u96 96),Z696,Z696⟩,⟨Z1829,Z6392,Z1829,Z1829⟩,⟨(R u113 Z2553 113),Z7706,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3452⟩,⟨⟨Z1025,(R Z5464 u22 22),Z1025,Z1025⟩,⟨Z1976,(R Z6639 u108 108),Z1976,Z1976⟩,⟨Z2787,(R Z7830 u108 108),Z2787,Z2787⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1036 u88 88),(R Z5480 u22 22),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z2013 103),(R Z6647 u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2828,Z7835,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z221 65),(R Z4342 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,(R (R Z5719 u32 32) u96 96),Z1354,Z1354⟩,⟨Z2231,(R Z6873 u64 64),Z2231,Z2231⟩,Z3011⟩,⟨⟨(R u76 Z496 76),(R (R Z5073 u20 20) u22 22),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1500,Z6070,Z1500,Z1500⟩,⟨(R u45 Z2394 45),Z7312,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z745 u16 16),Z5311,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1834,Z6418,Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R Z7711 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,(R (R (R Z5536 u23 23) u32 32) u96 96),Z1140,Z1140⟩,⟨(R u8 Z2048 8),Z6684,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨(R Z295 u72 72),(R (R Z4469 u32 32) u96 96),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1394,(R (R Z5746 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2266 u12 12),(R Z6994 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3041⟩,⟨⟨Z531,Z5124,Z531,Z531⟩,⟨(R u93 Z1591 93),(R Z6142 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7394 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5353 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,Z6520,Z1863,Z1863⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7744,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1198 u88 88),(R (R Z5602 u32 32) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2133 u97 97),Z6742,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2968⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4535 u32 32) u96 96),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),Z5861,(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2321 109),Z7087,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3061⟩,⟨⟨Z554,Z5156,Z554,Z554⟩,⟨Z1735,(R Z6206 u108 108),Z1735,Z1735⟩,⟨(R u49 Z2497 49),(R (R Z7551 u64 64) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z926,(R Z5381 u20 20),Z926,Z926⟩,⟨Z1936,Z6556,Z1936,Z1936⟩,⟨Z2678,(R Z7798 u108 108),Z2678,Z2678⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4147 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1321,(R (R Z5657 u32 32) u96 96),Z1321,Z1321⟩,⟨(R Z2184 u108 108),Z6840,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2989⟩,⟨⟨(R u65 Z452 65),Z4603,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1484 93),(R Z6004 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z7207,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3089⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5199 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1763 u97 97),Z6360,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2526 49),(R (R Z7617 u64 64) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩,⟨⟨Z971,(R (R (R Z5443 u22 22) u32 32) u96 96),Z971,Z971⟩,⟨Z1965,Z6620,Z1965,Z1965⟩,⟨Z2769,(R Z7816 u64 64),Z2769,Z2769⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z5510 u23 23) u32 32) u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z6652 u64 64) u108 108),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u103 Z2832 103),Z7844,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z244,(R Z4367 u22 22),Z244,Z244⟩,⟨Z1358,(R (R Z5724 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2243,(R Z6880 u64 64),Z2243,Z2243⟩,Z3023⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5091 u22 22) u32 32) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1531 93),Z6080,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7352 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3195⟩,⟨⟨Z750,(R (R Z5318 u20 20) u22 22),Z750,Z750⟩,⟨Z1838,Z6432,Z1838,Z1838⟩,⟨(R u49 Z2577 49),(R (R Z7717 u64 64) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z5541 u23 23) u32 32) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2058 103),(R Z6700 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z300,Z4507,Z300,Z300⟩,⟨Z1402,Z5771,Z1402,Z1402⟩,⟨(R u45 Z2299 45),Z7011,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3045⟩,⟨⟨(R Z537 u12 12),Z5131,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1595 93),Z6152,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2469,Z7514,Z2469,Z2469⟩,Z3259⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5364 u20 20) u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1880 45),(R Z6532 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2645 56),(R Z7748 u108 108),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R (R Z5607 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,Z6759,Z2152,Z2152⟩,Z2973⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4546 u32 32) u96 96),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1443,Z5964,Z1443,Z1443⟩,⟨(R u109 Z2325 109),(R Z7136 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3068⟩,⟨⟨Z564,Z5164,Z564,Z564⟩,⟨Z1750,(R Z6232 u64 64),Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R Z7560 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3323⟩,⟨⟨Z932,(R Z5409 u20 20),Z932,Z932⟩,⟨Z1945,(R Z6566 u64 64),Z1945,Z1945⟩,⟨(R u49 Z2693 49),(R (R Z7802 u64 64) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3654⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4227,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1327,(R (R Z5662 u32 32) u96 96),Z1327,Z1327⟩,⟨(R Z2188 u108 108),Z6845,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2993⟩,⟨⟨Z466,Z4655,Z466,Z466⟩,⟨(R u93 Z1488 93),Z6012,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z7249,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5236 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u99 Z1799 99),Z6370,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2530 49),(R Z7629 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3420⟩,⟨⟨Z986,(R (R (R Z5455 u22 22) u32 32) u96 96),Z986,Z986⟩,⟨Z1969,(R Z6626 u64 64),Z1969,Z1969⟩,⟨Z2779,(R Z7820 u108 108),Z2779,Z2779⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R Z5522 u23 23),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2027 103),Z6664,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u56 Z2843 56),(R Z7850 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z265,(R Z4387 u23 23),Z265,Z265⟩,⟨Z1368,(R (R Z5736 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2248,(R Z6916 u64 64),Z2248,Z2248⟩,Z3030⟩,⟨⟨Z504,(R (R (R Z5104 u23 23) u32 32) u96 96),Z504,Z504⟩,⟨(R u93 Z1535 93),Z6090,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z7371,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3205⟩,⟨⟨Z776,(R (R Z5333 u20 20) u23 23),Z776,Z776⟩,⟨(R u99 Z1847 99),(R Z6446 u64 64),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2590 49),Z7725,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1186,(R Z5558 u23 23),Z1186,Z1186⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,(R u113 Z2939 113)⟩,⟨⟨(R u103 Z341 103),(R (R Z4517 u32 32) u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1408,Z5799,Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R Z7017 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3049⟩,⟨⟨(R u76 Z543 76),(R (R Z5138 u32 32) u96 96),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6166 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2481 80),(R Z7539 u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3291⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R (R Z5370 u20 20) u32 32) u96 96),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u109 Z1906 109),(R Z6542 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2664,Z7754,Z2664,Z2664⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),Z5616,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,Z6798,Z2159,Z2159⟩,Z2979⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4555,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u76 Z1453 76),Z5980,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2330 45),(R Z7151 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5177,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1755,Z6264,Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z7589,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3328⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R (R Z5432 u22 22) u32 32) u96 96),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1950,(R Z6603 u108 108),Z1950,Z1950⟩,⟨(R u113 Z2719 113),Z7806,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4251,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1342,(R (R Z5708 u32 32) u96 96),Z1342,Z1342⟩,⟨Z2199,Z6858,Z2199,Z2199⟩,Z2997⟩,⟨⟨Z479,Z4683,Z479,Z479⟩,⟨(R u93 Z1492 93),Z6020,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z7269,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3104 u108 108)⟩,⟨⟨(R Z693 u16 16),(R (R Z5261 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6380,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2550 113),Z7692,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3428⟩,⟨⟨Z1019,(R (R (R Z5461 u22 22) u32 32) u96 96),Z1019,Z1019⟩,⟨Z1973,(R Z6632 u108 108),Z1973,Z1973⟩,⟨(R Z2783 u120 120),(R Z7825 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3774,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1088 93),(R Z5527 u23 23),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u56 Z2044 56),Z6674,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨Z291,Z4430,Z291,Z291⟩,⟨Z1382,(R (R Z5741 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2256,Z6984,Z2256,Z2256⟩,Z3034⟩,⟨⟨Z524,(R Z5113 u23 23),Z524,Z524⟩,⟨(R u29 Z1565 29),Z6126,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R (R Z7382 u64 64) u108 108),Z2435,Z2435⟩,Z3209⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z5345 u20 20),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u99 Z1854 99),Z6504,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2605 113),(R Z7731 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3855,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,Z5593,Z1193,Z1193⟩,⟨(R u109 Z2116 109),Z6737,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2959⟩,⟨⟨(R u103 Z345 103),(R (R Z4529 u32 32) u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1412,Z5842,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z7029,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3054⟩,⟨⟨(R u76 Z547 76),(R (R Z5143 u32 32) u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1729,Z6192,Z1729,Z1729⟩,⟨(R u49 Z2492 49),Z7543,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3311 u120 120)⟩,⟨⟨Z921,(R Z5376 u20 20),Z921,Z921⟩,⟨Z1924,Z6548,Z1924,Z1924⟩,⟨Z2674,(R Z7765 u64 64),Z2674,Z2674⟩,Z3613⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3883,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1304,Z5638,Z1304,Z1304⟩,⟨Z2179,(R Z6817 u64 64),Z2179,Z2179⟩,Z2985⟩,⟨⟨(R u65 Z440 65),Z4586,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1461 u96 96),Z5992,(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u45 Z2334 45),Z7165,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3082⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5191,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1759 u97 97),Z6284,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7609,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3341⟩,⟨⟨Z967,(R Z5438 u22 22),Z967,Z967⟩,⟨Z1961,Z6610,Z1961,Z1961⟩,⟨Z2742,Z7810,Z2742,Z2742⟩,Z3708⟩⟩,⟨⟨⟨Z194,(R Z4274 u20 20),Z194,Z194⟩,⟨Z1349,(R (R Z5714 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2212,(R Z6863 u108 108),Z2212,Z2212⟩,Z3004⟩,⟨⟨(R u76 Z488 76),Z4723,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1496 93),Z6030,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2381,Z7278,Z2381,Z2381⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z708 80),(R (R Z5266 u32 32) u96 96),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1830,(R Z6398 u64 64),Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z7707,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3454⟩,⟨⟨Z1029,(R Z5470 u22 22),Z1029,Z1029⟩,⟨(R u103 (R u99 Z2004 99) 103),(R Z6640 u108 108),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u56 Z2789 56),(R (R Z7831 u64 64) u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1037 u88 88),(R Z5492 u22 22),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6648 u108 108),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2829 103),Z7840,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4347 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,(R (R Z5720 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u99 Z2232 99),Z6875,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3016⟩,⟨⟨(R u76 Z497 76),(R (R (R Z5077 u20 20) u32 32) u96 96),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1506 29),(R Z6074 u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R Z7319 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5314 u20 20) u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1835,(R Z6422 u108 108),Z1835,Z1835⟩,⟨Z2574,(R Z7712 u108 108),Z2574,Z2574⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,(R (R (R Z5537 u23 23) u32 32) u96 96),Z1141,Z1141⟩,⟨(R u56 (R u8 Z2049 8) 56),(R Z6688 u64 64),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z296 u72 72),(R (R Z4470 u32 32) u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1395,(R (R Z5750 u32 32) u96 96),Z1395,Z1395⟩,⟨(R Z2268 u12 12),(R Z7000 u64 64),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3042⟩,⟨⟨(R Z534 u12 12),Z5125,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1592 93),Z6146,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7396 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5357 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1870 u108 108),Z6524,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2616 113),Z7745,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1199 u88 88),(R (R Z5603 u32 32) u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,Z6743,Z2136,Z2136⟩,Z2969⟩,⟨⟨(R u8 Z357 8),(R (R Z4542 u32 32) u96 96),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),Z5954,(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2322 109),Z7120,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3062⟩,⟨⟨Z555,Z5158,Z555,Z555⟩,⟨Z1736,(R Z6208 u108 108),Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z7552,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z927,(R Z5385 u20 20),Z927,Z927⟩,⟨Z1937,Z6560,Z1937,Z1937⟩,⟨(R Z2679 u120 120),(R Z7799 u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4210 u32 32) u96 96),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1322,(R (R Z5658 u32 32) u96 96),Z1322,Z1322⟩,⟨(R Z2185 u108 108),(R Z6841 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2990⟩,⟨⟨Z455,Z4611,Z455,Z455⟩,⟨(R u93 Z1485 93),Z6006,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),(R Z7208 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3091⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5206 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6362,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2527 49),Z7618,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3395⟩,⟨⟨Z979,(R Z5445 u22 22),Z979,Z979⟩,⟨Z1966,Z6621,Z1966,Z1966⟩,⟨Z2770,(R Z7817 u64 64),Z2770,Z2770⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1041 u88 88),(R Z5514 u23 23),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6654,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2833 103),(R Z7845 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z247,(R (R (R Z4377 u23 23) u32 32) u96 96),Z247,Z247⟩,⟨Z1359,(R (R Z5732 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2244,(R Z6882 u64 64),Z2244,Z2244⟩,Z3026⟩,⟨⟨(R u76 Z501 76),(R Z5093 u22 22),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1532 93),Z6082,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),Z7354,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3198⟩,⟨⟨(R u80 Z755 80),(R (R Z5320 u20 20) u22 22),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1839 u35 35),Z6436,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u49 Z2579 49),Z7718,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),(R Z5542 u23 23),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2061 103),(R Z6706 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z302 8),(R (R Z4513 u32 32) u96 96),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1404,Z5773,Z1404,Z1404⟩,⟨(R u45 Z2302 45),Z7013,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3046⟩,⟨⟨(R u76 Z539 76),Z5132,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1604 u96 96),Z6154,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u80 Z2471 80),(R Z7521 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3260⟩,⟨⟨Z883,(R (R (R Z5366 u20 20) u32 32) u96 96),Z883,Z883⟩,⟨(R Z1894 u39 39),Z6538,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2652 u20 20),(R Z7749 u108 108),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1260 29),Z5610,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,(R Z6763 u64 64),Z2156,Z2156⟩,Z2975⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4547 u32 32) u96 96),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u76 Z1447 76),Z5968,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2326 109),(R Z7145 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3072⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5173,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1751,Z6244,Z1751,Z1751⟩,⟨(R u113 Z2510 113),(R Z7563 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3324⟩,⟨⟨Z933,(R Z5415 u20 20),Z933,Z933⟩,⟨Z1946,(R Z6567 u64 64),Z1946,Z1946⟩,⟨(R u49 Z2694 49),Z7803,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4231,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1328,Z5666,Z1328,Z1328⟩,⟨Z2189,(R Z6847 u64 64),Z2189,Z2189⟩,Z2994⟩,⟨⟨Z476,Z4667,Z476,Z476⟩,⟨(R u93 Z1489 93),Z6014,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),(R Z7256 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5247 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u99 Z1800 99),Z6372,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2531 49),(R Z7631 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3422⟩,⟨⟨Z988,(R (R (R Z5457 u22 22) u32 32) u96 96),Z988,Z988⟩,⟨Z1970,(R Z6628 u64 64),Z1970,Z1970⟩,⟨Z2780,(R Z7821 u108 108),Z2780,Z2780⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R Z5523 u23 23),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,Z6668,Z2030,Z2030⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7851 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z281,(R Z4415 u23 23),Z281,Z281⟩,⟨Z1369,(R (R Z5737 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2250,Z6951,Z2250,Z2250⟩,Z3031⟩,⟨⟨Z505,(R Z5106 u23 23),Z505,Z505⟩,⟨(R u93 Z1536 93),(R Z6098 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7375,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3206⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z5340 u20 20),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u99 Z1848 99),(R Z6448 u64 64),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2602 113),(R Z7726 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,(R Z5574 u23 23),Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z6723,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2942⟩,⟨⟨(R u103 Z342 103),(R (R Z4518 u32 32) u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1409,Z5800,Z1409,Z1409⟩,⟨(R u109 Z2314 109),(R (R Z7021 u64 64) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3050⟩,⟨⟨(R u76 Z544 76),(R (R Z5139 u32 32) u96 96),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1712,Z6178,Z1712,Z1712⟩,⟨(R Z2482 u108 108),Z7540,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3293⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5371 u20 20) u32 32) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6543 u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2668,(R Z7758 u64 64),Z2668,Z2668⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),Z5620,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z6801,Z2161,Z2161⟩,Z2982⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4578,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1454,Z5986,Z1454,Z1454⟩,⟨(R u45 Z2331 45),(R Z7153 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5180,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1756,(R Z6268 u108 108),Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R Z7596 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3331⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z5433 u22 22),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1951,(R Z6604 u108 108),Z1951,Z1951⟩,⟨Z2731,(R Z7807 u64 64),Z2731,Z2731⟩,Z3672⟩⟩,⟨⟨⟨Z183,(R (R Z4254 u20 20) u22 22),Z183,Z183⟩,⟨Z1343,(R (R Z5710 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2205,Z6860,Z2205,Z2205⟩,Z2998⟩,⟨⟨(R Z481 u12 12),Z4687,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1493 93),Z6024,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z7270,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z694 u16 16),(R (R Z5262 u32 32) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6384,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2551 113),(R Z7696 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3430⟩,⟨⟨Z1023,(R (R (R Z5462 u22 22) u32 32) u96 96),Z1023,Z1023⟩,⟨Z1974,(R Z6636 u108 108),Z1974,Z1974⟩,⟨(R Z2784 u120 120),(R (R Z7826 u64 64) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z1127,(R (R (R Z5532 u23 23) u32 32) u96 96),Z1127,Z1127⟩,⟨(R u8 Z2045 8),Z6676,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u56 Z2852 56)⟩,⟨⟨Z292,Z4451,Z292,Z292⟩,⟨Z1383,(R (R Z5742 u32 32) u96 96),Z1383,Z1383⟩,⟨Z2259,Z6987,Z2259,Z2259⟩,Z3035⟩,⟨⟨Z525,Z5115,Z525,Z525⟩,⟨(R u29 Z1566 29),Z6128,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2446,(R Z7387 u64 64),Z2446,Z2446⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5349 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R Z6508 u108 108),Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R Z7741 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3856,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1195 u88 88),(R (R Z5598 u32 32) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z6738,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2962⟩,⟨⟨(R u103 Z346 103),(R (R Z4530 u32 32) u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1413,Z5850,Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R Z7030 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3055⟩,⟨⟨(R u76 Z548 76),(R (R Z5145 u32 32) u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1730,Z6194,Z1730,Z1730⟩,⟨(R u49 Z2493 49),Z7544,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z922,(R Z5377 u20 20),Z922,Z922⟩,⟨Z1927,Z6550,Z1927,Z1927⟩,⟨(R Z2675 u120 120),(R Z7767 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,(R (R Z5653 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2180,Z6831,Z2180,Z2180⟩,Z2986⟩,⟨⟨(R u65 Z441 65),Z4587,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),Z5998,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),(R Z7166 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3083⟩,⟨⟨(R u76 Z605 76),Z5192,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1760 u97 97),Z6288,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2522,Z7610,Z2522,Z2522⟩,Z3351⟩,⟨⟨Z968,(R Z5440 u22 22),Z968,Z968⟩,⟨Z1962,Z6612,Z1962,Z1962⟩,⟨(R u56 Z2745 56),(R Z7811 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4314 u22 22) u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1350,(R (R Z5715 u32 32) u96 96),Z1350,Z1350⟩,⟨(R Z2215 u35 35),(R Z6864 u108 108),(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3005⟩,⟨⟨(R u76 Z489 76),Z4727,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1497 93),Z6034,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R Z7282 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z711 80),(R (R Z5267 u32 32) u96 96),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1831,(R Z6400 u64 64),Z1831,Z1831⟩,⟨(R u113 Z2555 113),Z7708,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3455⟩,⟨⟨Z1030,(R Z5474 u22 22),Z1030,Z1030⟩,⟨(R u103 (R u99 Z2008 99) 103),(R Z6643 u108 108),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u56 Z2792 56),(R (R Z7832 u64 64) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31988 ok31988)
