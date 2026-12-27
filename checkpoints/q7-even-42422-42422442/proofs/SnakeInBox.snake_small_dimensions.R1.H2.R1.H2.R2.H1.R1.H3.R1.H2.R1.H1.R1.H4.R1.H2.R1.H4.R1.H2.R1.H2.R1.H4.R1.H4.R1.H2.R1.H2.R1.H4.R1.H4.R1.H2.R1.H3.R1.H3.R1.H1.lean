import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s40265 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 9076536749378697986056) (lf 57349)) (node (lf 819750800901554310) (lf 1135002774548742190) (lf 7305793448880598712356) (lf 819750800901554310)) (node (lf 1597507) (lf 9150359766565317345310) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 1044920334828765192) (lf 1892581) (lf 1892581))) (node (node (lf 40133315338245) (lf 3260741) (lf 6051198665889813790732) (lf 40133315338245)) (node (lf 6936768500368374268044) (lf 123158389325900) (lf 7674728336952530599984) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 9297969755648862617644) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 1130512368053829652) (lf 16712016073) (lf 16712016073))) (node (node (lf 1204243) (lf 3252619) (lf 6493992582353198022670) (lf 1204243)) (node (lf 1482805) (lf 864786790262095888) (lf 9076861042636729712710) (lf 1482805)) (node (lf 14430150867) (lf 7896161322331974303790) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867061) (lf 882802294390292528) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286299) (lf 900805692213452828) (lf 882786896731209748) (lf 1286299)) (node (lf 417835) (lf 6420241642551826022428) (lf 417835) (lf 417835)) (node (lf 614427) (lf 1135012667535753280) (lf 614427) (lf 614427)) (node (lf 66527500640313) (lf 1130534362313244752) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1204363) (lf 3408159) (lf 8560081958509419560968) (lf 1204363)) (node (lf 3288637449) (lf 1135014320561684532) (lf 1062939679261392932) (lf 3288637449)) (node (lf 97926681115941660810297348) (lf 8264952079822667284510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1130494775330652172) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3244369) (lf 7674584201973245181964) (lf 15944059559947)) (node (lf 91277957880799342247591950) (lf 1008923970718318659) (lf 9076843016143592292400) (lf 91277957880799342247591950)) (node (lf 1925323) (lf 954857684640301100) (lf 1925323) (lf 1925323)) (node (lf 15906726061) (lf 137998776074262) (lf 15906726061) (lf 15906726061))) (node (node (lf 10182981059645553156114) (lf 123158389325859) (lf 9076545759876487626766) (lf 10182981059645553156114)) (node (lf 134702859460773) (lf 1135006070465789968) (lf 9076897090125446414440) (lf 134702859460773)) (node (lf 102762089264516544363790356) (lf 8265006135112823734324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641205941) (lf 1130538758212337712) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8117414155484147122316) (lf 810737553727979550) (lf 8781388851895389683734) (lf 8117414155484147122316)) (node (lf 2056347) (lf 7895990175650529263644) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 7896161336625625464904) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703804) (lf 1071986464089030764) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 8707745983091911983112) (lf 13221568645)) (node (lf 11745468587) (lf 107215269232704) (lf 882796790993584166) (lf 11745468587)) (node (lf 14430052551) (lf 9298023791147809767454) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 1044920335097200652) (lf 15369543845) (lf 15369543845))) (node (node (lf 25839664226315) (lf 3539291) (lf 9002803818478277361676) (lf 25839664226315)) (node (lf 8781442908838841073806) (lf 810733698323546128) (lf 1107999865461932088) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 7084360467899201519662) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 891802896575283236) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136348821) (lf 109964249595920) (lf 891790797451083790) (lf 117110136348821)) (node (lf 65424633159703) (lf 109956263641104) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 9298276004821570879540) (lf 65426915254295) (lf 65426915254295)) (node (lf 113038991888536552793096246) (lf 138005219033144) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1843393) (lf 810742501865848876) (lf 9076734915458884042774) (lf 1843393)) (node (lf 16980123837) (lf 7822284264148849655836) (lf 16980123837) (lf 16980123837)) (node (lf 14832803997) (lf 1117015860944044108) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 7231754255613330292744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3473719) (lf 1044909887320686600) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 1135014321366990912) (lf 8707800042780114944038) (lf 90673421238059478307651596)) (node (lf 44535120453641) (lf 9150593953745941037086) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 936833944174329870) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 3195245) (lf 8707800028486463782924) (lf 783713206178758790)) (node (lf 11879702701) (lf 954849988058529808) (lf 1062957271447437380) (lf 11879702701)) (node (lf 1071978770662473870) (lf 7822284274044454305838) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130857454665904) (lf 891803996086911014) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14429642887) (lf 136352529055760) (lf 7674584206371291693076) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 1117010363385823248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 8265096208204882935862) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440393817) (lf 1130517868967493702) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 99517413499013) (lf 1116987273641484332) (lf 7305703376888051138596) (lf 99517413499013)) (node (lf 4228243487) (lf 9298113862040845713436) (lf 4228243487) (lf 4228243487)) (node (lf 53332690018385) (lf 1130485978969063432) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227913) (lf 9002650693891923230728) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548871) (lf 3211543) (lf 7305658325498614562824) (lf 548871)) (node (lf 8486322024707295297670) (lf 864790095440904244) (lf 8781532974780047196196) (lf 8486322024707295297670)) (node (lf 680003) (lf 7379481342685233922078) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1071941932593037320) (lf 1876131) (lf 1876131))) (node (node (lf 13490004101) (lf 3211591) (lf 666609716570521612) (lf 13490004101)) (node (lf 8707709974640019669132) (lf 138546787221571) (lf 9076680886557006659632) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 7379562415175108132908) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 137998642118676) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3187075) (lf 7674584203072756809742) (lf 12013707411)) (node (lf 31339638464533) (lf 963865983540641808) (lf 1098992666073038928) (lf 31339638464533)) (node (lf 14430134419) (lf 8265105211006091182126) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582258228) (lf 936845489918836784) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1286173) (lf 954848888547205148) (lf 1062930883168370708) (lf 1286173)) (node (lf 1548459) (lf 774704902915325980) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 9298113881832055013440) (lf 1810635) (lf 1810635)) (node (lf 16712122612) (lf 138004279394392) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 882780298319167496) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 963877534855512118) (lf 9003056033251550101540) (lf 7046733833)) (node (lf 125907571875973) (lf 7379517371482252951582) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 85221546852364) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3539285) (lf 9002749775282748817420) (lf 42334217805837)) (node (lf 97318524510351) (lf 1117015863829921888) (lf 107758045659192) (lf 97318524510351)) (node (lf 59928820162635) (lf 1135001672419475500) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980484269) (lf 1044920335768289302) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147925139) (lf 94568939094032) (lf 792711605648752654) (lf 12147925139)) (node (lf 1098981675319574692) (lf 954863182198259728) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 117112149942421) (lf 9150485879449511854132) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 138001997414456) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777399822) (lf 900806791725080606) (lf 8560036930209727168534) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7084360458003596869660) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 9150548940839411433544) (lf 8389402717) (lf 8389402717)) (node (lf 974959) (lf 1108015261108060268) (lf 974959) (lf 974959)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 7674737322161552801800) (lf 11074183301)) (node (lf 15772016811) (lf 963875879145463872) (lf 1044926379994841126) (lf 15772016811)) (node (lf 118210990497927) (lf 9298059819944828796958) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 1071941932861472780) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603750411) (lf 3473761) (lf 76971719983116) (lf 25840603750411)) (node (lf 1450033) (lf 85767007469584) (lf 1062977062656868408) (lf 1450033)) (node (lf 16040730823) (lf 7896017207143898185774) (lf 16040730823) (lf 16040730823)) (node (lf 16040960177) (lf 90170356072484) (lf 16040960177) (lf 16040960177))) (node (node (lf 47830836371475) (lf 116559171977232) (lf 9002947934765865107470) (lf 47830836371475)) (node (lf 93696104730988573316399126) (lf 1117002666804314128) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 7896071254737473241142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775440055) (lf 1130517868833275972) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 352291) (lf 878307491996762156) (lf 6494001601647080685604) (lf 352291)) (node (lf 12684992669) (lf 9298023790048298139676) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 9298122900026426048596) (lf 6510338135) (lf 6510338135)) (node (lf 3227907) (lf 8559919828922833928200) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 1107960283043397640) (lf 10134560903)) (node (lf 97318390292621) (lf 954873077803057219) (lf 9003056034351061729318) (lf 97318390292621)) (node (lf 48933703852101) (lf 6715398563727063498796) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 1062934733740933134) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854089) (lf 3162479) (lf 1107962482066653196) (lf 26939175854089)) (node (lf 1466419) (lf 1134993975837704208) (lf 8707908145663846449220) (lf 1466419)) (node (lf 53331750395921) (lf 9298023799943902789678) (lf 53331750395921) (lf 53331750395921)) (node (lf 13651122103080490516530) (lf 91269867700262) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118209782145171) (lf 711654507528044572) (lf 9076536755975767752724) (lf 118209782145171)) (node (lf 4362543159) (lf 1135043453861691408) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769431) (lf 9298167919530025418806) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295513) (lf 1130531063107223622) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1026919682631049378) (lf 1135014320024813612) (lf 8707655926492527198244) (lf 1026919682631049378)) (node (lf 12953575599) (lf 9150593952646429409308) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 792718755695558664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 666607515399782408) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 8707610875103090622472) (lf 1138821)) (node (lf 7046750245) (lf 98961147322420) (lf 8560181053094384680996) (lf 7046750245)) (node (lf 1728707) (lf 8264925058224903012382) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 698136016963354636) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 3342663) (lf 675616913677795340) (lf 5033287691)) (node (lf 26941189316623) (lf 963886881576763476) (lf 936845485422542896) (lf 26941189316623)) (node (lf 1044949476249747652) (lf 8265006130714777223212) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 1130533258775068692) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 3441021) (lf 9076536752677232869390) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 819754091852234768) (lf 9076861048134287851600) (lf 93089501971846011145191444)) (node (lf 48933972369429) (lf 9298167915131978907694) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641320661) (lf 1044931880975925296) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478164998020038606860) (lf 1008913529384468508) (lf 6125057705276382412822) (lf 10478164998020038606860)) (node (lf 1564843) (lf 9150359765465805717532) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 9150593972437638709312) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 138005084799064) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 1044909887320424456) (lf 4630585349)) (node (lf 7046897673) (lf 1116992774085738550) (lf 792724797640802342) (lf 7046897673)) (node (lf 8412670170696942895236) (lf 9150404802561591132190) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 891797947766325260) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907278172292) (lf 3178841) (lf 7674593209172499939340) (lf 774704907278172292)) (node (lf 105015240155279) (lf 1135030259721961539) (lf 1107993268392067128) (lf 105015240155279)) (node (lf 59928820162629) (lf 9298113870836938735660) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960495) (lf 1130537656955863062) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537312389) (lf 98966985670672) (lf 936826793187803150) (lf 10537312389)) (node (lf 1098981675319459988) (lf 1135007169977434128) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 990909030104334484) (lf 1116991671688069172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150688575524852891828) (lf 16845045816) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12819095695) (lf 1008893184392585246) (lf 882787994900561942) (lf 12819095695)) (node (lf 4094074909) (lf 9150395794262824747036) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 9298276015816687157320) (lf 6241820701) (lf 6241820701)) (node (lf 1024065) (lf 1108016360619688046) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1105927) (lf 3457327) (lf 8781541966586139164680) (lf 1105927)) (node (lf 26941055131685) (lf 1008911876090257472) (lf 1107976775717552166) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 1134993975838081054) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 1130538755796418572) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448974183116652550) (lf 3195235) (lf 1098955282677432332) (lf 9961448974183116652550)) (node (lf 4362477615) (lf 1116978477548142608) (lf 891820484265033796) (lf 4362477615)) (node (lf 16040681615) (lf 7084369475098456277038) (lf 16040681615) (lf 16040681615)) (node (lf 15906709713) (lf 1071946881670430756) (lf 15906709713) (lf 15906709713))) (node (node (lf 10256777044238822162438) (lf 117660831105040) (lf 1107963581578280974) (lf 10256777044238822162438)) (node (lf 135802505322663) (lf 123151745384464) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 7896107283534492270646) (lf 122609976533143) (lf 122609976533143)) (node (lf 1117028513516142806) (lf 1044942876092203076) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1400995) (lf 94563100811308) (lf 7674593222366639472676) (lf 1400995)) (node (lf 1564735) (lf 9298059818845317169180) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 9298167937122211463254) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 6051171642093026263048) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 6051171644292049518604) (lf 11208351879)) (node (lf 103915728511141) (lf 1117002666804314179) (lf 936845484885475376) (lf 103915728511141)) (node (lf 48933166948361) (lf 7822203208151649861676) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032777) (lf 1130493676355878932) (lf 8121032777) (lf 8121032777))) (node (node (lf 44531361882121) (lf 3309935) (lf 6493920524759159963662) (lf 44531361882121)) (node (lf 3691405331) (lf 900814488306286608) (lf 8560226107782356140102) (lf 3691405331)) (node (lf 1513254010118275088) (lf 8265042160611307880494) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577880275) (lf 1062940781927301158) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551422750854) (lf 783715955829489692) (lf 7674593213570546450452) (lf 7896026205551422750854)) (node (lf 66524816023605) (lf 6715326497336932417564) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769417) (lf 7896107289032050409536) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131097) (lf 1130537660177088582) (lf 8121131097) (lf 8121131097))) (node (node (lf 1368103) (lf 900827139535339566) (lf 882795691481956388) (lf 1368103)) (node (lf 12819226783) (lf 6641602572536254922782) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 882790748243132424) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 738665109437841416) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 7231916385199915925512) (lf 1138823)) (node (lf 3825524745) (lf 1008905283517022260) (lf 8781587017975575740452) (lf 3825524745)) (node (lf 46734412128261) (lf 7379508364282998194206) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 738667307118845964) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3490125) (lf 6493992581253686394892) (lf 11476787339)) (node (lf 61026049810447) (lf 1117009268907638868) (lf 1062946276331159600) (lf 61026049810447)) (node (lf 1044949476249731208) (lf 7822320301741961707564) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792233005) (lf 1130494776001740822) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004465157) (lf 3359103) (lf 7674593210272011567118) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 954862082686615568) (lf 1071986461069115480) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 7379562419573154644020) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028069) (lf 1071953478740197424) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12684861581) (lf 1134992876326379548) (lf 7305649325995941199894) (lf 12684861581)) (node (lf 1466523) (lf 7084333436405832597532) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 963880277192048712) (lf 2056403) (lf 2056403)) (node (lf 8389566573) (lf 1071984265065775208) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 7305793433487435923464) (lf 4630814725)) (node (lf 1400875) (lf 900825483422752832) (lf 8560081975002093977638) (lf 1400875)) (node (lf 12027664485213765386246) (lf 7822284265248361283614) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 1130517865075179532) (lf 15906676933) (lf 15906676933))) (node (node (lf 774704907278172292) (lf 3359067) (lf 7674638245168773726220) (lf 774704907278172292)) (node (lf 131404458746023) (lf 1135043458626453624) (lf 114355115524152) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 9150593961442522431532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943791) (lf 90163711868955) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408773) (lf 105557613084688) (lf 1107963581578018830) (lf 14295408773)) (node (lf 31339772698647) (lf 963875879145439248) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 8265105214304626065460) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 138004547862584) (lf 8121147479) (lf 8121147479))) (node (node (lf 1581215) (lf 1134993975838007326) (lf 1107967979624529942) (lf 1581215)) (node (lf 8389107741) (lf 8264961085922410414108) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 1135023662652096588) (lf 15101305045) (lf 15101305045)) (node (lf 8389599329) (lf 6051162634893771505672) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 4764803079) (lf 3506485) (lf 8560226073697495678984) (lf 4764803079)) (node (lf 59926403915789) (lf 1116998268757762112) (lf 9002893904764476096550) (lf 59926403915789)) (node (lf 57729259987013) (lf 9298113863140357341214) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 792718756098211854) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3211625) (lf 7674737324360576057356) (lf 96217938911367)) (node (lf 3288702993) (lf 810734797835190288) (lf 8560226106682844512324) (lf 3288702993)) (node (lf 999913480043151502) (lf 9150404811357684154414) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 130857723298000) (lf 91269867438118) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10671546503) (lf 123158389325840) (lf 6493992585651732906004) (lf 10671546503)) (node (lf 1107989974220161190) (lf 1008922871206674448) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553951382) (lf 963870381587398710) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1112522164304265398) (lf 1130534361507938372) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3020201989) (lf 1008900885470511148) (lf 9002758795676143108132) (lf 3020201989)) (node (lf 532543) (lf 1116978477548535836) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 698136016694919176) (lf 1827031) (lf 1827031)) (node (lf 3482023) (lf 7231763262812585050120) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 7231763265011608305676) (lf 13356032135)) (node (lf 130304007577741) (lf 116553870311459) (lf 1071953475719856176) (lf 130304007577741)) (node (lf 57729796874249) (lf 9297942734051098345516) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 1130500273425743892) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035389073414974177288) (lf 3195253) (lf 6493929531958414721038) (lf 10035389073414974177288)) (node (lf 16308936883) (lf 1008900880973791248) (lf 1062958370959065158) (lf 16308936883)) (node (lf 1843409) (lf 963865983540887598) (lf 1843409) (lf 1843409)) (node (lf 2007157) (lf 1130537658029604902) (lf 2007157) (lf 2007157))) (node (node (lf 1220745) (lf 819740898585133084) (lf 882786895388934164) (lf 1220745)) (node (lf 499763) (lf 7895918118056491204636) (lf 499763) (lf 499763)) (node (lf 778333) (lf 954868679756578880) (lf 778333) (lf 778333)) (node (lf 66528305946681) (lf 1044949473161969744) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 100617059360903) (lf 1008901984982138926) (lf 1044925280483213348) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 774706002426953758) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843811) (lf 936833943771676680) (lf 843811) (lf 843811)) (node (lf 3457297) (lf 738665111585325064) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 6494001586253917896712) (lf 155653)) (node (lf 1035927981531652258) (lf 1135002771931029550) (lf 7674728330355460833316) (lf 1035927981531652258)) (node (lf 565315) (lf 9297933719155262193694) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1130531058946473992) (lf 1925349) (lf 1925349))) (node (node (lf 4899086345) (lf 3293509) (lf 6493920523659648335884) (lf 4899086345)) (node (lf 8707709976289488486564) (lf 136347495530563) (lf 882802289893998640) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 7084369473998944649260) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 936833944576983060) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1543675923) (lf 3277175) (lf 738668407972724750) (lf 1543675923)) (node (lf 31339638579237) (lf 900815587817930768) (lf 1044949469739286608) (lf 31339638579237)) (node (lf 16309199059) (lf 8265096203806836424750) (lf 16309199059) (lf 16309199059)) (node (lf 66528305913909) (lf 1130511270421233712) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302683) (lf 89620667269148) (lf 8707745989688981749780) (lf 1302683)) (node (lf 11584834534455200006170) (lf 6641602571436743295004) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12765570287955020955674) (lf 7896161332227578953792) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 136905775554793) (lf 1130537660848177232) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1335435) (lf 3440927) (lf 8707655911099364409352) (lf 1335435)) (node (lf 7046832165) (lf 864791194952532022) (lf 1071946878650351652) (lf 7046832165)) (node (lf 97926681115943859833552900) (lf 9150395795362336374814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 792710503452598284) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 3375445) (lf 738667310608580620) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 1008923977362178134) (lf 9076861030542101807152) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 963864884029259820) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 1130511268676403222) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645083369476) (lf 89620666875920) (lf 792711603501269006) (lf 10182981059645083369476)) (node (lf 134702859460757) (lf 864791188308672528) (lf 9076870070726705397868) (lf 134702859460757)) (node (lf 102762974726248130400632852) (lf 9150449850652492824628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641074869) (lf 107762541953080) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302559) (lf 819744752982736926) (lf 9076536757075279380502) (lf 1302559)) (node (lf 9224227824150015983770) (lf 8264925057125391384604) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 8265096218100487585864) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 1130534364192292972) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 8781532959386884407304) (lf 10000375941)) (node (lf 11611234443) (lf 954868685058244672) (lf 891803990382542886) (lf 11611234443)) (node (lf 15503794375) (lf 7822320294045380313118) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 1130531059214909452) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 17043571204103) (lf 3318163) (lf 882782497342423052) (lf 17043571204103)) (node (lf 8781505959783715651726) (lf 819740897712504848) (lf 127550328864824) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 7379508373079091216430) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 1130512369127571492) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957683957892) (lf 10939367440) (lf 8560181040999756775438) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 954873077803057168) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 7379562420672666271798) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 891820488761327684) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 123158188507292) (lf 819749701120606252) (lf 1071939182068957206) (lf 123158188507292)) (node (lf 12685058221) (lf 7896071240443822080028) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 1135030259721961548) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 7305541231908302716936) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3211577) (lf 1062924286098604040) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 109956263641123) (lf 1044926379995103270) (lf 90673421238057828838834188)) (node (lf 57730333745223) (lf 9298167906335885885470) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 137998239465486) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 3244397) (lf 9002947933666353479692) (lf 9346855575561)) (node (lf 12953460911) (lf 963857187447488528) (lf 1071964470836396100) (lf 12953460911)) (node (lf 1712209) (lf 7896071250339426730030) (lf 1712209) (lf 1712209)) (node (lf 129757943038128) (lf 1130512369261789222) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 14429905047) (lf 138549404860432) (lf 738671708655091732) (lf 14429905047)) (node (lf 35737953558581) (lf 1135024762163740688) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 9150539923744552026166) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147497) (lf 108862053744710) (lf 8121147497) (lf 8121147497))) (node (node (lf 125906229502117) (lf 1116999921515298860) (lf 7674638258362913259556) (lf 125906229502117)) (node (lf 516143) (lf 8265105201110486532124) (lf 516143) (lf 516143)) (node (lf 6510338137) (lf 738675560167014408) (lf 6510338137) (lf 6510338137)) (node (lf 3260681) (lf 6051198663690790535176) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3227927) (lf 7674593206973476683784) (lf 286739)) (node (lf 3288653861) (lf 864790088998453300) (lf 9076680879959936892964) (lf 3288653861)) (node (lf 1614019) (lf 783713201681711134) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1130534357481406472) (lf 1925351) (lf 1925351))) (node (node (lf 109960357789828) (lf 3227975) (lf 8559955859918876213260) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 138551552344140) (lf 7674737344151785357360) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 864785691555921964) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 1044920335634071572) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 3219847) (lf 738668410120208398) (lf 14161191059)) (node (lf 64325255864357) (lf 1008901980485435408) (lf 1107999865461997648) (lf 64325255864357)) (node (lf 16309182611) (lf 9150548926545760272430) (lf 16309182611) (lf 16309182611)) (node (lf 112434528969722038816768052) (lf 1130517867491098672) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10478020865789331144716) (lf 963856087936163868) (lf 1071938082557329428) (lf 10478020865789331144716)) (node (lf 1548443) (lf 7822194192156302082076) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 8265105220901695832128) (lf 2056413) (lf 2056413)) (node (lf 136905708437736) (lf 129752774836312) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1089541) (lf 3195173) (lf 891787497708126216) (lf 1089541)) (node (lf 3825606665) (lf 1008906383028650038) (lf 9076843009546522525732) (lf 3825606665)) (node (lf 1026937276696404162) (lf 819741998700740638) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 137998104985612) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 6494001588452941152268) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 1117015860944044099) (lf 1044942872669356088) (lf 105015240155303)) (node (lf 44535388921869) (lf 7896161321232462676012) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590573) (lf 1130531059885998102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295408787) (lf 94562496643088) (lf 8560081961807954444302) (lf 14295408787)) (node (lf 1098981675319574676) (lf 963870381587218448) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510330671253) (lf 9298059832039456702516) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 114359611818040) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86441664369572064459407374) (lf 900827138461597726) (lf 792716001547780118) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 810733699934355484) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 9298122893429356281928) (lf 6510321693) (lf 6510321693)) (node (lf 1720439936224313406) (lf 1130538762238869612) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13221666949) (lf 3522861) (lf 891787498916200456) (lf 13221666949)) (node (lf 15771984011) (lf 963877535526600768) (lf 1062940778772758566) (lf 15771984011)) (node (lf 15503909063) (lf 954849988058906654) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 1098963530625744908) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750407) (lf 3514795) (lf 1044912086343680012) (lf 25840603750407)) (node (lf 3288719405) (lf 954848888546885648) (lf 1099005860212703288) (lf 3288719405)) (node (lf 14027382927) (lf 8264952088618760306734) (lf 14027382927) (lf 14027382927)) (node (lf 16040927441) (lf 1044925283906158628) (lf 16040927441) (lf 16040927441))) (node (node (lf 47832447049751) (lf 116553870237712) (lf 9076734911060837531662) (lf 47832447049751)) (node (lf 100617327796375) (lf 1135017065582231568) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 8265006136212335362102) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 107758045659163) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 417827) (lf 900827139401121836) (lf 747687701855387684) (lf 417827)) (node (lf 16980091053) (lf 900805692481929244) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 9150593983432754987092) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 8707493781512778776584) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 8707908112678497615880) (lf 11208302727)) (node (lf 130304007577771) (lf 963880277192015939) (lf 9076861025044543668262) (lf 130304007577771)) (node (lf 57729796874309) (lf 7084333445201925619756) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1071941932995690510) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 3211631) (lf 9076861010750892507148) (lf 44531361898505)) (node (lf 3691421747) (lf 783720896249823248) (lf 9003056050843736145988) (lf 3691421747)) (node (lf 53331750363153) (lf 900815588086579246) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 137999850078246) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 774708756574732316) (lf 6494001592850987663380) (lf 100615985488007)) (node (lf 66524816023607) (lf 6346391615862070296604) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287332425) (lf 9298276005921082507318) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440295481) (lf 1062958374113345606) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1026915284114751620) (lf 810743601377476654) (lf 8781442902787499622436) (lf 1026915284114751620)) (node (lf 12953575583) (lf 9298167905236374257692) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 1130500272620437512) (lf 15101321425) (lf 15101321425)) (node (lf 3244301) (lf 6124994647185017716744) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 9002758780282980319240) (lf 1204357)) (node (lf 3825606695) (lf 954862082686738484) (lf 936838888352776228) (lf 3825606695)) (node (lf 1613893) (lf 9150368773764572102686) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1130481581190922252) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3375437) (lf 7674521151578461880332) (lf 9597722763)) (node (lf 61026184060967) (lf 1008922871206674499) (lf 8560226095687728234544) (lf 61026184060967)) (node (lf 936859236700815496) (lf 9150449846254446313516) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 1130534358286712852) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465171) (lf 3473789) (lf 6494001589552452780046) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 864790088797028368) (lf 1062977062656868440) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 9298276001523035996206) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320629) (lf 1130531061630828592) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 85837127663780156267462668) (lf 1116978477548462108) (lf 6493992586751244533782) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 9297933718055750565916) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 9298167925027583557696) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 138005219033176) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1062924286098341896) (lf 1409392645)) (node (lf 10920724719606016802824) (lf 1135007172595253302) (lf 7231916401692590342182) (lf 10920724719606016802824)) (node (lf 1026937276495052932) (lf 9297978755151535980574) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 1130512367516958732) (lf 15638241477) (lf 15638241477))) (node (node (lf 85771370446980) (lf 3211609) (lf 8560036924712169029644) (lf 85771370446980)) (node (lf 131403519221903) (lf 1135030264486920288) (lf 108857557303352) (lf 131403519221903)) (node (lf 44535388872717) (lf 8265105209906579554348) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 747687708499165220) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147990677) (lf 98960543219728) (lf 78071231610894) (lf 12147990677)) (node (lf 1499191) (lf 900825483422728208) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 1135006070465986612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 127553751547960) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191210140077751713934) (lf 1008913529518686238) (lf 891795194289520662) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 9297969746852769595420) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 963886874261880908) (lf 8389369933) (lf 8389369933)) (node (lf 991329) (lf 1130538762373087342) (lf 991329) (lf 991329)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 9002902895471056437256) (lf 1006706695)) (node (lf 26941055082509) (lf 1008913531800387648) (lf 7305793449980110340134) (lf 26941055082509)) (node (lf 1646665) (lf 7896161313535881281566) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1130485979371716622) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 3309923) (lf 1107962482066391052) (lf 96217938911371)) (node (lf 3288719377) (lf 1134992876326060048) (lf 8560181070686570725444) (lf 3288719377)) (node (lf 14966907023) (lf 7379517380278345973806) (lf 14966907023) (lf 14966907023)) (node (lf 15906709681) (lf 1130534359360454692) (lf 15906709681) (lf 15906709681))) (node (node (lf 10671546515) (lf 123151745048592) (lf 9076861011850404134926) (lf 10671546515)) (node (lf 135802505322647) (lf 136347495530512) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 8265042165009354391606) (lf 135804116066455) (lf 135804116066455)) (node (lf 1117028513516142774) (lf 1130531062973005892) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1466531) (lf 107213927055404) (lf 747687704002871332) (lf 1466531)) (node (lf 4362592311) (lf 954848888547278876) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 9298276029010826690656) (lf 778271) (lf 778271)) (node (lf 3326211) (lf 6124958618387998687240) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 6124958620587021942796) (lf 13355835527)) (node (lf 97318390243469) (lf 1117002671837872200) (lf 96762929283120) (lf 97318390243469)) (node (lf 57729259970569) (lf 7895990184446622285868) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 747682760227078164) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 44533509398541) (lf 3342703) (lf 666610813934665742) (lf 44533509398541)) (node (lf 7717969971) (lf 94563100622864) (lf 8707800060372300988486) (lf 7717969971)) (node (lf 1513262256791027728) (lf 9150485876150976970798) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577880243) (lf 1130533259983028262) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237141) (lf 783712101566103580) (lf 8560036929110215540756) (lf 1237141)) (node (lf 8120639541) (lf 7084261378811794538524) (lf 8120639541) (lf 8120639541)) (node (lf 12691900403601495457864) (lf 8265042170506912530496) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8121131065) (lf 1130538759688732742) (lf 8121131065) (lf 8121131065))) (node (node (lf 3691372583) (lf 954858789453594670) (lf 891802890870915108) (lf 3691372583)) (node (lf 864796144030826654) (lf 6715389548831227346974) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 876645) (lf 1130511267736879112) (lf 876645) (lf 876645)) (node (lf 3260687) (lf 7231862342004387381256) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 7305703361494888349704) (lf 1204359)) (node (lf 7046897703) (lf 1008905279020490804) (lf 9002947946860493013028) (lf 7046897703)) (node (lf 97926681115943860034904130) (lf 810734799445983262) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 738675560435449868) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3539277) (lf 738667308461096972) (lf 13624270987)) (node (lf 61026049777679) (lf 1135023665269669972) (lf 1071953475720118320) (lf 61026049777679)) (node (lf 1663051) (lf 7896107278036934131756) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 792718756635082774) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 46732801187861) (lf 3383707) (lf 747675609374965774) (lf 46732801187861)) (node (lf 99517816152213) (lf 963869282075574288) (lf 1108015258624950360) (lf 99517816152213)) (node (lf 64327403610133) (lf 864790089602433076) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028053) (lf 1130534360165761072) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14832345229) (lf 1135014318951071772) (lf 7674584207470803320854) (lf 14832345229)) (node (lf 2056371) (lf 7379481341585722294300) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1008916274136842312) (lf 1728667) (lf 1728667)) (node (lf 14020088509751603462204) (lf 1130534363923857512) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 9463472261) (lf 3506473) (lf 7674728314962298044424) (lf 9463472261)) (node (lf 3154485291) (lf 900827140743299136) (lf 8707655927592038826022) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 7896071241543333707806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 76971719745548) (lf 15906676901) (lf 15906676901))) (node (node (lf 94568470126724) (lf 3391835) (lf 792710506137124876) (lf 94568470126724)) (node (lf 131403384938639) (lf 711654505045000208) (lf 1044949469739221048) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 9298167914032467279916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958119) (lf 90170355810340) (lf 1958119) (lf 1958119))) (node (node (lf 14295670933) (lf 107215269134352) (lf 7674728318260832927758) (lf 14295670933)) (node (lf 65424767508519) (lf 1008911876090232848) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587159) (lf 9150548929844295155764) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 130852286480440) (lf 8121147447) (lf 8121147447))) (node (node (lf 1843359) (lf 1135014319085289502) (lf 882787996242837526) (lf 1843359)) (node (lf 12953559221) (lf 9297978754052024352796) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 1008923970718318668) (lf 16980386013) (lf 16980386013)) (node (lf 8389599297) (lf 6124949611188743929864) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 8707800026287440527368) (lf 1543626759)) (node (lf 90671650296583557193433100) (lf 1116999922857476160) (lf 891803991590617126) (lf 90671650296583557193433100)) (node (lf 40136939708425) (lf 8265105202209998159902) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 85221681070094) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 3228009) (lf 891789697939456012) (lf 10671480967)) (node (lf 35737416605713) (lf 864777994168942608) (lf 8707800059272789360708) (lf 35737416605713)) (node (lf 1071971074081079438) (lf 9297978763947629002798) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130857723297968) (lf 137999849816102) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12282224791) (lf 136347495194640) (lf 738671706507608084) (lf 12282224791)) (node (lf 1107989974220161174) (lf 1117009263874179088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108003719927611542) (lf 1008906378532192310) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 1130537660042870852) (lf 2039929) (lf 2039929))) (node (node (lf 6778363941) (lf 1008900880973979692) (lf 9076545771971115532324) (lf 6778363941)) (node (lf 4228309039) (lf 1134992876326453276) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 1130481580922486792) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 7674485120582419595272) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7674485122781442850828) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 116553870311491) (lf 1098975073886732336) (lf 130304812884133)) (node (lf 57730333745161) (lf 7084360466799689891884) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016101) (lf 85222083723284) (lf 16712016101) (lf 16712016101))) (node (node (lf 10035389090457605750796) (lf 3309941) (lf 675618013189423118) (lf 10035389090457605750796)) (node (lf 12282388627) (lf 1116987273641295888) (lf 1071965570348023878) (lf 12282388627)) (node (lf 15101206729) (lf 1008901980485681198) (lf 15101206729) (lf 15101206729)) (node (lf 68727597867123) (lf 1130538757541249062) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10067542152) (lf 864780749122306076) (lf 936830091722686484) (lf 10067542152)) (node (lf 499755) (lf 8264852999531353325596) (lf 499755) (lf 499755)) (node (lf 761939) (lf 963875879145537600) (lf 761939) (lf 761939)) (node (lf 8121032793) (lf 1130531063778312272) (lf 8121032793) (lf 8121032793))) (node (node (lf 127005875364007) (lf 1008901980485607470) (lf 1062939679261130788) (lf 127005875364007)) (node (lf 12953575601) (lf 7822194193255813709854) (lf 12953575601) (lf 12953575601)) (node (lf 942187) (lf 1130517864806744072) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 8560027915313891016712) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 747672308692598792) (lf 286725)) (node (lf 1035923583015338118) (lf 1135014320159031342) (lf 882795692824231972) (lf 1035923583015338118)) (node (lf 581699) (lf 6641611579735509680158) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1062934733338279944) (lf 1990885) (lf 1990885))) (node (node (lf 9740205138888510980100) (lf 3342661) (lf 666609714423037964) (lf 9740205138888510980100)) (node (lf 8707655931444491223180) (lf 136352529055820) (lf 8707746005082144538672) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 8264961094718503436332) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 1130517865612050452) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422740499) (lf 3309943) (lf 7231862345302922264590) (lf 3422740499)) (node (lf 31339638579221) (lf 95662612267024) (lf 1062963868517204048) (lf 31339638579221)) (node (lf 14295916691) (lf 9150539919346505515054) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 891809493645049904) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 85767007789084) (lf 891794095985967124) (lf 1269907)) (node (lf 1564861) (lf 6715389547731715719196) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 8265096213702441074752) (lf 1827037) (lf 1827037)) (node (lf 136905708437736) (lf 1130538760359821392) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1597579) (lf 3473695) (lf 9002803816279254106120) (lf 1597579)) (node (lf 3825508361) (lf 864791188510081078) (lf 1107975676206186532) (lf 3825508361)) (node (lf 125908377215173) (lf 9297969747952281223198) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 792718755963994124) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 3391829) (lf 8560027917512914272268) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 1135024764781297750) (lf 891820483057057848) (lf 91277957943850287122137102)) (node (lf 15772246155) (lf 1008900880974053420) (lf 15772246155) (lf 15772246155)) (node (lf 16980484325) (lf 1130517865746268182) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182981059645553156100) (lf 85766403489808) (lf 7231916388498450808846) (lf 10182981059645553156100)) (node (lf 134702322458773) (lf 900819985864507408) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 9298023803242437673012) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461525) (lf 138001863180344) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551816850382935736334) (lf 864780749256523806) (lf 6494001593950499291158) (lf 10551816850382935736334)) (node (lf 1548349) (lf 9150368772665060474908) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 9150539933640156676168) (lf 6510321749) (lf 6510321749)) (node (lf 1139548160517701820) (lf 1099008061853302892) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11074117765) (lf 3440941) (lf 9002893888271801679880) (lf 11074117765)) (node (lf 15772000427) (lf 954868679756505152) (lf 936839987327336486) (lf 15772000427)) (node (lf 13490512007) (lf 8265042151815214858270) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 1062934733606715404) (lf 1892455) (lf 1892455))) (node (node (lf 25839664226311) (lf 3375457) (lf 891789696731381772) (lf 25839664226311)) (node (lf 8781505959783715618958) (lf 864776894657298448) (lf 130849266401336) (lf 8781505959783715618958)) (node (lf 14027415751) (lf 810743595539005486) (lf 14027415751) (lf 14027415751)) (node (lf 16040960233) (lf 936838892849070116) (lf 16040960233) (lf 16040960233))) (node (node (lf 1237015) (lf 5100822544) (lf 936826793724870670) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 963880277192015888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 864791189114060854) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775538359) (lf 1130512371275055172) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 303139) (lf 864785697394393132) (lf 1098960780235833366) (lf 303139)) (node (lf 12685058205) (lf 8265006121918684200988) (lf 12685058205) (lf 12685058205)) (node (lf 1135030266232471708) (lf 1135043453861691468) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3195139) (lf 7674476113383164837896) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 1071931485487562760) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 109962102145096) (lf 1071947978161979430) (lf 90673421238059478307602444)) (node (lf 48933166964745) (lf 9298275992726942973982) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 1044920335231418382) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854093) (lf 3309933) (lf 9076734909961325903884) (lf 26939175854093)) (node (lf 12953460909) (lf 1008893184392282128) (lf 1098986069003272260) (lf 12953460909)) (node (lf 53331750395977) (lf 8265006131814288850990) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 936839992360697894) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488019) (lf 138546787147792) (lf 8560027921910960783380) (lf 100615985488019)) (node (lf 3825655861) (lf 1117015860944044048) (lf 3825655861) (lf 3825655861)) (node (lf 66526426882133) (lf 8265105215404137693238) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147481) (lf 138001997561926) (lf 8121147481) (lf 8121147481))) (node (node (lf 125905692565637) (lf 1135001675037114412) (lf 792723700276658212) (lf 125905692565637)) (node (lf 516127) (lf 9150548916650155622428) (lf 516127) (lf 516127)) (node (lf 6510321753) (lf 747682759421771784) (lf 6510321753) (lf 6510321753)) (node (lf 3293449) (lf 6124985639985762959368) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 747672310840082440) (lf 77978150488493595035746308)) (node (lf 3825524773) (lf 878307492533633076) (lf 7674737337554715590692) (lf 3825524773)) (node (lf 1630403) (lf 7822203200455068467230) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1130537656016338952) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3260743) (lf 9002677717688710758412) (lf 1138699)) (node (lf 1433647) (lf 963886879429279828) (lf 891809489148756016) (lf 1433647)) (node (lf 128106595131529) (lf 7822284272944942678060) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1130531059751780372) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161207443) (lf 3391869) (lf 8560027918612425900046) (lf 14161207443)) (node (lf 64325255864341) (lf 1116988373152940048) (lf 8707908152260916215888) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 9298122879135705120814) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187076642734132) (lf 96767425839152) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10478164980977407000588) (lf 1008895937198424092) (lf 1098959680724205588) (lf 10478164980977407000588)) (node (lf 2056381) (lf 7895981168451274506268) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 9150548936441364922432) (lf 1810587) (lf 1810587)) (node (lf 16712122600) (lf 138004547862616) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 872488965) (lf 3309861) (lf 936823494652919816) (lf 872488965)) (node (lf 7046897713) (lf 1008906378532118582) (lf 9076861023945032040484) (lf 7046897713)) (node (lf 954873085387358340) (lf 7896026205547059920926) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6778560549) (lf 882790748511567884) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 3408215) (lf 747674507715854348) (lf 95118293049483)) (node (lf 97318524477583) (lf 1117015865977405536) (lf 1062957271447273528) (lf 97318524477583)) (node (lf 59928551710789) (lf 8265096202707324796972) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598572) (lf 1062934734277804054) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516339626131) (lf 107213926793232) (lf 8707655914397899292686) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 1008906378532012048) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704470204565) (lf 963869282075770932) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 138002668585016) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671546511) (lf 954849988058832926) (lf 792716003695263766) (lf 10671546511)) (node (lf 8389140541) (lf 7822230220953321111580) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 9150593976835685220424) (lf 6241820749) (lf 6241820749)) (node (lf 1024121) (lf 1099009161364930670) (lf 1024121) (lf 1024121)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 8560181037701221892104) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1008911876090232867) (lf 1071947978161717286) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 1008893184392658974) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 1130537656284774412) (lf 7047274535) (lf 7047274535))) (node (node (lf 81604190059559036492267526) (lf 3539297) (lf 1062926485121597452) (lf 81604190059559036492267526)) (node (lf 35737416622125) (lf 963856087935844368) (lf 1108015258624950328) (lf 35737416622125)) (node (lf 16040730767) (lf 9150395804158429397038) (lf 16040730767) (lf 16040730767)) (node (lf 16040927409) (lf 1130531060825522212) (lf 16040927409) (lf 16040927409))) (node (node (lf 10256632915856606773254) (lf 116561319460880) (lf 1044913185855569934) (lf 10256632915856606773254)) (node (lf 135801968418983) (lf 116553870311440) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 9150449851752004452406) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805995245751) (lf 107762542116932) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 94563100622883) (lf 7231871364596804927524) (lf 1351843)) (node (lf 16980091037) (lf 7822320292945868685340) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 9298167936022699835476) (lf 6510338079) (lf 6510338079)) (node (lf 3285391) (lf 9076428662987640897544) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 9003056017858387312648) (lf 13355786375)) (node (lf 95119232770189) (lf 1008916274136809539) (lf 882802288551723056) (lf 95119232770189)) (node (lf 44535120437257) (lf 7379481350381815316524) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 1130534357884059662) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398543) (lf 3244399) (lf 6051198666989325418510) (lf 44533509398543)) (node (lf 3557187603) (lf 810742494416699408) (lf 9076861041537218084932) (lf 3557187603)) (node (lf 1513262256791060552) (lf 7822320302841473335342) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662547) (lf 1044926383417786406) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 774704902311346204) (lf 747678905762365460) (lf 118208171532423)) (node (lf 8120639543) (lf 6420178592157042720796) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769429) (lf 900825483691229248) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440164409) (lf 1130533262130511942) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1026919682161262724) (lf 819750800632234030) (lf 9002803831672416895012) (lf 1026919682161262724)) (node (lf 12819292335) (lf 9298275991627431346204) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 85221278416904) (lf 15101305041) (lf 15101305041)) (node (lf 3162383) (lf 6125057697579801018376) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 9076545756577952743432) (lf 1335429)) (node (lf 3288653833) (lf 954870335466537012) (lf 8560226089090658467876) (lf 3288653833)) (node (lf 46734412161093) (lf 9297942726354516951070) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 698139315498287116) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3391821) (lf 675616915825278988) (lf 11476770955)) (node (lf 61026184060943) (lf 1008922877850550356) (lf 8707800048277673082928) (lf 61026184060943)) (node (lf 1044945627757707400) (lf 9298023798844391161900) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478797) (lf 738675561106538518) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46731190509587) (lf 3506557) (lf 747675607227482126) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 900818886352863248) (lf 1099005860212703320) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 7822239241346715402292) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 1062946279485440048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312397) (lf 1116999920441557020) (lf 738672806019235862) (lf 10537312397)) (node (lf 2056383) (lf 6641611578635998052380) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 9298276011418640646208) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 1062977065811017832) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 1098953083654176776) (lf 4630618117)) (node (lf 10920940896786848202760) (lf 1135014320695902262) (lf 7674638259462424887334) (lf 10920940896786848202760)) (node (lf 1630279) (lf 7379562407478526738462) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 936825693675937804) (lf 15638241445) (lf 15638241445))) (node (node (lf 94567463469188) (lf 3277145) (lf 792710503989641228) (lf 94567463469188)) (node (lf 96218744414351) (lf 1135043456478969976) (lf 1044943972181000248) (lf 96218744414351)) (node (lf 59928820162573) (lf 9150548925446248644652) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493627318318) (lf 792723704772952100) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14295474325) (lf 100066497314832) (lf 1044913185855307790) (lf 14295474325)) (node (lf 31339772796967) (lf 105558217064464) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 8265096207105371308084) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040562678857908) (lf 138004279394360) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302685) (lf 1116979577060089886) (lf 936831191234314262) (lf 1302685)) (node (lf 4094009373) (lf 7084369465202851627036) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1008922871206674508) (lf 6241755165) (lf 6241755165)) (node (lf 991297) (lf 1130538762775740532) (lf 991297) (lf 991297)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 9076689871766028861448) (lf 1543577607)) (node (lf 59926672416805) (lf 1116998268757737507) (lf 882796792335859750) (lf 59926672416805)) (node (lf 44535120453701) (lf 8265096195010743402526) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 747682759824424974) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480971) (lf 3342691) (lf 7674728317161321299980) (lf 10671480971)) (node (lf 35737416622097) (lf 774706000279355408) (lf 9076689904751377694788) (lf 35737416622097)) (node (lf 16040648847) (lf 7896026214343152943150) (lf 16040648847) (lf 16040648847)) (node (lf 15906513073) (lf 792724804284579878) (lf 15906513073) (lf 15906513073))) (node (node (lf 12282159251) (lf 123156241842192) (lf 6051207677487115059220) (lf 12282159251)) (node (lf 135801968320663) (lf 138546787221520) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 9150485880549023481910) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117028513516011702) (lf 1062957274601717828) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1351717) (lf 954857689941966892) (lf 8560036937906308562980) (lf 1351717)) (node (lf 4362592303) (lf 963856087936237596) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 698134917183275016) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 6493893499862860808200) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 6493893502061884063756) (lf 11208417415)) (node (lf 130304007577765) (lf 1135017065582231619) (lf 1044931877552980016) (lf 130304007577765)) (node (lf 57730333810761) (lf 8264925065921484406828) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712016103) (lf 1130494775867523092) (lf 16712016103) (lf 16712016103))) (node (node (lf 44533509398537) (lf 3482023) (lf 6051207674188580175886) (lf 44533509398537)) (node (lf 12282405043) (lf 954857684640038928) (lf 9076734941847163109446) (lf 12282405043)) (node (lf 15101206729) (lf 9298059828740921819182) (lf 15101206729) (lf 15101206729)) (node (lf 16309182643) (lf 1071947981182058534) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659209) (lf 810737553593761820) (lf 792714902036152340) (lf 10134659209)) (node (lf 8120705081) (lf 711654508132024348) (lf 8120705081) (lf 8120705081)) (node (lf 12691900407449987498056) (lf 9150485886046581620800) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528306077785) (lf 114359611883600) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6912663591) (lf 954870335063883822) (lf 936838887815708708) (lf 6912663591)) (node (lf 1581121) (lf 7084324430306089467934) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 891797947497889800) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 7305649318299359805448) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 7674638242969750470664) (lf 1335431)) (node (lf 7046750217) (lf 1008913530995081268) (lf 9076734923155465437220) (lf 7046750217)) (node (lf 97926090784102505085681668) (lf 7822230222052832739358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 1130493675819008012) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3178833) (lf 7231862344203410636812) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 1135023662652096579) (lf 1107982273275953200) (lf 91276186993368266130636814)) (node (lf 7181279307) (lf 8265042159511796252716) (lf 7181279307) (lf 7181279307)) (node (lf 13429720636300764741676) (lf 1130500273559961622) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46732801122309) (lf 3408255) (lf 8560036925811680657422) (lf 46732801122309)) (node (lf 134702322573477) (lf 1008905279020367888) (lf 1108019656671527000) (lf 134702322573477)) (node (lf 64327135043605) (lf 7822284277342989189172) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 1130537658700693552) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 103914386137229) (lf 774708756708950046) (lf 738672808166719510) (lf 103914386137229)) (node (lf 1400987) (lf 783712102170083356) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1117002666804346952) (lf 2056395) (lf 2056395)) (node (lf 139104664527037) (lf 1130537662458789992) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 882780299661443080) (lf 10000343173)) (node (lf 7181033515) (lf 105564055633984) (lf 9002803832771928522790) (lf 7181033515)) (node (lf 98531217821732469624815622) (lf 8265006123018195828766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 85221547114508) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3440987) (lf 8560081960708442816524) (lf 1171471)) (node (lf 7010555477762724118670) (lf 774704900767711248) (lf 1062963868517138488) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 9298276000423524368428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 882795697320525860) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626117) (lf 109955994902544) (lf 882783598196326414) (lf 99516339626117)) (node (lf 65424767508503) (lf 1116998268757737488) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 9150593965840568942644) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440148023) (lf 138004682096696) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1581213) (lf 783720904101576748) (lf 7674737329858134196246) (lf 1581213)) (node (lf 12953559213) (lf 7379562406379015110684) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1117010363385823308) (lf 15101304989) (lf 15101304989)) (node (lf 8389402689) (lf 6493884492663606050824) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 9002947931467330224136) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 1135012670153392192) (lf 936839987864404006) (lf 90673421238059478307651620)) (node (lf 48933703852103) (lf 9150548917749667250206) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 137998239203342) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 3309929) (lf 936825694213242892) (lf 11745222791)) (node (lf 4362477585) (lf 900806791724777488) (lf 9002947964452679057476) (lf 4362477585)) (node (lf 1071978771065159822) (lf 7379562416274619760686) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1071986469257216176) (lf 882796796832153638) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14429708439) (lf 136350381572112) (lf 7231862348601457147924) (lf 14429708439)) (node (lf 1107986125593821334) (lf 1135023662652096528) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553853078) (lf 1116992771199696950) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147509) (lf 1130538759554515012) (lf 8121147509) (lf 8121147509))) (node (node (lf 29140078338053) (lf 1008913530458210348) (lf 792723698129174564) (lf 29140078338053)) (node (lf 4228309023) (lf 8265096193911231774748) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 1130484879457419272) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 639585919782993928) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3195205) (lf 639588118806249484) (lf 1122313)) (node (lf 130303739076749) (lf 123156241842252) (lf 1107982273275691056) (lf 130303739076749)) (node (lf 114912455614661) (lf 810742496027377708) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 137998641856532) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389090457605750792) (lf 3162487) (lf 8559964868217642598414) (lf 10035389090457605750792)) (node (lf 16308953267) (lf 1135001672419213328) (lf 1098987168514900038) (lf 16308953267)) (node (lf 1728595) (lf 1116988373153185838) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 96767425577008) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 237595) (lf 864776894858919964) (lf 81369766494228) (lf 237595)) (node (lf 516147) (lf 9150296715071022415900) (lf 516147) (lf 516147)) (node (lf 761931) (lf 1008911876090331200) (lf 761931) (lf 761931)) (node (lf 8121032761) (lf 1062963871671484496) (lf 8121032761) (lf 8121032761))) (node (node (lf 127005338427527) (lf 1008913530592428078) (lf 1098968476816965668) (lf 127005338427527)) (node (lf 12953559217) (lf 7895981169550786134046) (lf 12953559217) (lf 12953559217)) (node (lf 876579) (lf 85221278679048) (lf 876579) (lf 876579)) (node (lf 3522833) (lf 8707601867903835865096) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155655) (lf 3162391) (lf 7231871349203642138632) (lf 155655)) (node (lf 1035927981061849222) (lf 819754099167117364) (lf 8560172045895129923620) (lf 1035927981061849222)) (node (lf 614467) (lf 7084333437505344225310) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1130533257969762312) (lf 1876163) (lf 1876163))) (node (node (lf 13490004103) (lf 3162439) (lf 7674512144379207122956) (lf 13490004103)) (node (lf 8707709976289488486540) (lf 138549404860492) (lf 9002893910262034235440) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 9297978762848117375020) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 85222083985428) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 3449251) (lf 7305649321597894688782) (lf 10134659219)) (node (lf 64324987412517) (lf 954858784151683088) (lf 1071971067906162768) (lf 64324987412517)) (node (lf 16309215443) (lf 9298113871936450363438) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389332) (lf 1130512369932877872) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1269899) (lf 107212853313564) (lf 9002947938064399990804) (lf 1269899)) (node (lf 1548467) (lf 7084324429206577840156) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 9150539929242110165056) (lf 1810643) (lf 1810643)) (node (lf 136905708437736) (lf 127553751547992) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1335443) (lf 3490079) (lf 9076590792574226530312) (lf 1335443)) (node (lf 7046897701) (lf 963870386754863158) (lf 8707908128071660404772) (lf 7046897701)) (node (lf 117111478853765) (lf 7084369466302363254814) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1130500272888872972) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3424597) (lf 8707601870102859120652) (lf 42334217707533)) (node (lf 97318524510375) (lf 1135024766928781398) (lf 936856480001851448) (lf 97318524510375)) (node (lf 44535388921925) (lf 1116987273641558060) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 137998776336406) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537312403) (lf 86865915133968) (lf 7674638246268285353998) (lf 10537312403)) (node (lf 846776247694688404) (lf 100060658843664) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 102762974726248130400518164) (lf 8265042163909842763828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461493) (lf 108862053597240) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399830) (lf 864777994370547742) (lf 747680005273993238) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 9297942725255005323292) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 9298113886230101524552) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 1130537662727225452) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 9076680864566774104072) (lf 13221601413)) (node (lf 11745452171) (lf 954870336271843392) (lf 91265371144230) (lf 11745452171)) (node (lf 127008023060679) (lf 9150485867354883948574) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1130533258238197772) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603766799) (lf 3408225) (lf 936825693676175372) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 900805692213133328) (lf 135247849783352) (lf 8781505959233624260750)) (node (lf 14027415695) (lf 7822230230848925761582) (lf 14027415695) (lf 14027415695)) (node (lf 16040960209) (lf 1130517866685792292) (lf 16040960209) (lf 16040960209))) (node (node (lf 30238650327059) (lf 13086851088) (lf 8560226076996030562318) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 1008916274136809488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 7822284278442500816950) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775440087) (lf 936856485035114564) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 319523) (lf 864785690951942188) (lf 9076861016248450646038) (lf 319523)) (node (lf 16980091061) (lf 9150449837458353291292) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 9150548947436481200212) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 630578720528236552) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 1098953083654438920) (lf 9597689991)) (node (lf 97318390292645) (lf 109964249628744) (lf 8707908129171172032550) (lf 97318390292645)) (node (lf 57729259986953) (lf 6641611587432091074604) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1130531059349127182) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 3342701) (lf 1062926485121859596) (lf 44531361898509)) (node (lf 105564995961004) (lf 1116979577059786768) (lf 1107993268392230980) (lf 105564995961004)) (node (lf 44535388905489) (lf 9150449847353957941294) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986913395) (lf 1130517866820010022) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 138551552344080) (lf 8781388850795878055956) (lf 118208171532435)) (node (lf 66524279136309) (lf 1135030259721961488) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348809) (lf 9150593966940080570422) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147449) (lf 1044943975603830854) (lf 8121147449) (lf 8121147449))) (node (node (lf 810742502000967812) (lf 1135001672419401772) (lf 8560081973902582349860) (lf 810742502000967812)) (node (lf 12953575607) (lf 9298122869240100470812) (lf 12953575607) (lf 12953575607)) (node (lf 6510288977) (lf 1130494775062216712) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 6493920521460625080328) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3293463) (lf 8560036922513145774088) (lf 1106053)) (node (lf 2617548809) (lf 98966985867316) (lf 891802892078989348) (lf 2617548809)) (node (lf 1663171) (lf 7895990176750040891422) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1130538755527983112) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3293511) (lf 6051207673089068548108) (lf 1006739467)) (node (lf 61026184060971) (lf 963886874261880899) (lf 8560181059691454447664) (lf 61026184060971)) (node (lf 128107132035209) (lf 7896071249239915102252) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 1062934734143586324) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 8781388847497343172622) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 1135002771930857488) (lf 9003056057440805912656) (lf 64324987297813)) (node (lf 1744981) (lf 9150593962542034059310) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 138000521166896) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10478164998020038606868) (lf 1008892084880957468) (lf 9076861015148939018260) (lf 10478164998020038606868)) (node (lf 1564851) (lf 8264916049926136627228) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 9298122889031309770816) (lf 1827027) (lf 1827027)) (node (lf 16712106216) (lf 138004682096728) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 74772696727560) (lf 2483101701)) (node (lf 7046832137) (lf 1008913531129298998) (lf 9076870031144286797860) (lf 7046832137)) (node (lf 1026930679425286276) (lf 8264961087021922041886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 1130511268005314572) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049477) (lf 3424599) (lf 7231871351402665394188) (lf 95118293049477)) (node (lf 131403519221927) (lf 1135030262339436640) (lf 1071964470836232248) (lf 131403519221927)) (node (lf 59928551710733) (lf 9150539918246993887276) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 1130534358420930582) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 95668450738192) (lf 882783596854050830) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 1116992771199516688) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 1008905279020564532) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 10402594872) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12819095703) (lf 1008893184392323102) (lf 9076590800270807924758) (lf 12819095703)) (node (lf 4094074925) (lf 8264952078723155656732) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9298167929425630068808) (lf 8389369941) (lf 8389369941)) (node (lf 1024097) (lf 1130537662861443182) (lf 1024097) (lf 1024097)))) (node (node (node (lf 7231862348606289805445) (lf 3408175) (lf 8707754990291166740488) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1008911880586788928) (lf 1098969576328593446) (lf 1417261)) (node (lf 15503777927) (lf 1116979577060163614) (lf 15503777927) (lf 15503777927)) (node (lf 7449927751) (lf 1107970729880502284) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961376916589078724614) (lf 3162467) (lf 1071933684510556172) (lf 9961376916589078724614)) (node (lf 26941189365777) (lf 1008892084880637968) (lf 7674737355146901635140) (lf 26941189365777)) (node (lf 13624729743) (lf 9297969756748374245422) (lf 13624729743) (lf 13624729743)) (node (lf 16040730801) (lf 1062939682415673380) (lf 16040730801) (lf 16040730801))) (node (node (lf 10256777031044682629126) (lf 117653515821072) (lf 1071934784022446094) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 117653516156944) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 9298023804341949300790) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 138001863344196) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368227) (lf 94568939356204) (lf 7305658340891777351716) (lf 1368227)) (node (lf 9298023808193998979228) (lf 8265042150715703230492) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 778327) (lf 9298276022413756923988) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 5534662808028219293704) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 9076861008551869251592) (lf 10134610055)) (node (lf 130303739125925) (lf 1008916280780783688) (lf 891809487940681776) (lf 130303739125925)) (node (lf 57730333745221) (lf 783720898263105580) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 738675560972320788) (lf 1908841) (lf 1908841))) (node (node (lf 26939175837705) (lf 3285391) (lf 6124985643284297842702) (lf 26939175837705)) (node (lf 7717953587) (lf 864785690750451728) (lf 936857580050448454) (lf 7717953587)) (node (lf 12396644407632368042000) (lf 7896107279136445759534) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443662515) (lf 1130531060959739942) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 878296495806578716) (lf 7231871355800711905300) (lf 118209782210711)) (node (lf 4362543157) (lf 6641539521041959993372) (lf 4362543157) (lf 4362543157)) (node (lf 66526426865737) (lf 7822320312737077985344) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131113) (lf 1130534361642156102) (lf 8121131113) (lf 8121131113))) (node (node (lf 8412526040113556504708) (lf 864786796906020910) (lf 9076590807967389319204) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 6420241643651337650206) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 137997836550152) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211535) (lf 6493992579054663139336) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 792708304966385672) (lf 1597573)) (node (lf 7046832167) (lf 963869282075697204) (lf 8707800041680603316260) (lf 7046832167)) (node (lf 55531042086981) (lf 7084360459103108497438) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 1130484879725854732) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3457357) (lf 6125057699778824273932) (lf 13624254603)) (node (lf 61026049810471) (lf 1117009263874179139) (lf 1044931877553242160) (lf 61026049810471)) (node (lf 1044949476249747592) (lf 900814488574951468) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 59930162339885) (lf 747682760361295894) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 46732801122323) (lf 3539325) (lf 7231871352502177021966) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 98961147199504) (lf 1108013059601662040) (lf 93091568025196665124454420)) (node (lf 64327403610181) (lf 8264961099116549947444) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 1130533260654116912) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345237) (lf 1134996726765027356) (lf 7231862349700968775702) (lf 14832345237)) (node (lf 1466539) (lf 6715398554930970476572) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 954873077803089992) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 1130533264412213352) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 1107960283043135496) (lf 4630683653)) (node (lf 10920940896786848186376) (lf 900825489529700416) (lf 792724799788285990) (lf 10920940896786848186376)) (node (lf 12027736550504451858498) (lf 864777994974527518) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443613413) (lf 936833944040112140) (lf 16443613413) (lf 16443613413))) (node (node (lf 94568470126730) (lf 3342681) (lf 7231916387398939181068) (lf 94568470126730)) (node (lf 105015105872015) (lf 1135043453861691459) (lf 1107994367903711288) (lf 105015105872015)) (node (lf 59928551661581) (lf 9298122878036193493036) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958123) (lf 1130500274499485732) (lf 1958123) (lf 1958123))) (node (node (lf 12147925125) (lf 105564055535632) (lf 1098956382189060110) (lf 12147925125)) (node (lf 31339772796951) (lf 954868679756480528) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098999269653250196) (lf 9150539922645040398388) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 129752774836280) (lf 2023543) (lf 2023543))) (node (node (lf 12953313437) (lf 1134996726899245086) (lf 82469278122006) (lf 12953313437)) (node (lf 8389107757) (lf 819740899189112860) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 1117009263874179148) (lf 8389369885) (lf 8389369885)) (node (lf 794689) (lf 5239505895649074839560) (lf 794689) (lf 794689)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 936823495189987336) (lf 2617319431)) (node (lf 59926672416781) (lf 1116998271643877440) (lf 8560172046994641551398) (lf 59926672416781)) (node (lf 48933166964805) (lf 9150539910550412492830) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 1130494775464869902) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 3178857) (lf 882782498684698636) (lf 11745222795)) (node (lf 4362477613) (lf 783713199668314128) (lf 936856480538820676) (lf 4362477613)) (node (lf 1071978771065159878) (lf 8264961095818015064110) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15638077617) (lf 1130500274633703462) (lf 15638077617) (lf 15638077617))) (node (node (lf 14429642899) (lf 123151745310736) (lf 6125057704176870785044) (lf 14429642899)) (node (lf 855784546461073558) (lf 963886874261880848) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999917328870719638) (lf 9298059833138968330294) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1117028512710705334) (lf 1130533261996294212) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 3557138469) (lf 954857684640227372) (lf 8707610890496253411364) (lf 3557138469)) (node (lf 4362592287) (lf 1008892084881031196) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 1130480481410842632) (lf 1843423) (lf 1843423)) (node (lf 3449251) (lf 639585917635510280) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 639588116658765836) (lf 13355901063)) (node (lf 103915728511117) (lf 1135017070347386952) (lf 1062946276330897456) (lf 103915728511117)) (node (lf 48933703852041) (lf 9150368781461153497132) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257865) (lf 792718756500865044) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035244958226898321416) (lf 3359091) (lf 6124994650483552600078) (lf 10035244958226898321416)) (node (lf 12148170899) (lf 963864884028997648) (lf 1044943972181147718) (lf 12148170899)) (node (lf 1712329) (lf 954858784151928878) (lf 1712329) (lf 1712329)) (node (lf 9224480056519836713138) (lf 1130534359494672422) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237129) (lf 819744752848519196) (lf 8560081965106489327636) (lf 1237129)) (node (lf 11511308769138242404404) (lf 7822131141761518780444) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 12691900407449987481672) (lf 9298059838636526469184) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528306077753) (lf 138002668650576) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811120685952352403462) (lf 1008901980485435427) (lf 90165859516452) (lf 88859811120685952352403462)) (node (lf 4362543153) (lf 7379472335485979164702) (lf 4362543153) (lf 4362543153)) (node (lf 942183) (lf 1130512367248523272) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 7674584199774221926408) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 792708307113869320) (lf 1597575)) (node (lf 3825606693) (lf 1135006073083625524) (lf 1044925280483475492) (lf 3825606693)) (node (lf 97926681079912863791333380) (lf 7896017198347805163550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 747682759690207244) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3211601) (lf 7305649320498383061004) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 1135023667417153620) (lf 9003056039848619868208) (lf 91277957943850287122169894)) (node (lf 5167996939) (lf 9298059827641410191404) (lf 5167996939) (lf 5167996939)) (node (lf 16980484331) (lf 85222217941014) (lf 16980484331) (lf 16980484331))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 8707610878401625505806) (lf 10182981046450943836164)) (node (lf 134702322573461) (lf 1116991671687872528) (lf 9076861061328427384936) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 7896071253637961613364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641205973) (lf 1107982275759226928) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121506572181645) (lf 783715955963707422) (lf 8560027923010472411158) (lf 121506572181645)) (node (lf 2056363) (lf 7822203199355556839452) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1135017065582264392) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703836) (lf 1130538761970434152) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 8560172030501967134728) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 105558217089088) (lf 9076590809066900946982) (lf 90068884478223274941366282)) (node (lf 12027736550504384708614) (lf 9150449838557864919070) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 137998105247756) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204107) (lf 3473755) (lf 8707655913298387664908) (lf 17043571204107)) (node (lf 8781505959783715651750) (lf 783712100156669968) (lf 1098992666072973368) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 6715425586424339398702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958063) (lf 1130511269615927332) (lf 1958063) (lf 1958063))) (node (node (lf 117108525670533) (lf 109962102112272) (lf 7674737325460087685134) (lf 117108525670533)) (node (lf 30239992635415) (lf 1135012667535654928) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 9298167918430513791028) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 138005084799032) (lf 7986667575) (lf 7986667575))) (node (node (lf 1843357) (lf 878297596391964716) (lf 936831191771381782) (lf 1843357)) (node (lf 12953559197) (lf 864776895462899740) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 1135024762163740748) (lf 16980353237) (lf 16980353237)) (node (lf 8120967233) (lf 630578718380752904) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 9076734907762302648328) (lf 4764852231)) (node (lf 90673421184014633310388236) (lf 1135012667535679552) (lf 8560226090190170095654) (lf 90673421184014633310388236)) (node (lf 57729796874311) (lf 9298122870339612098590) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1130511268139532302) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745353871) (lf 3178861) (lf 8560226075896518934540) (lf 11745353871)) (node (lf 106114751783085) (lf 86866519113744) (lf 1044942872669519940) (lf 106114751783085)) (node (lf 1071978771065127054) (lf 864786791067549742) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 130857723101360) (lf 1130511269750145062) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12282159239) (lf 136347495456784) (lf 7305649324896429572116) (lf 12282159239)) (node (lf 1107989974220062870) (lf 1008923970718318608) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 1135007169977614390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 936857584546742342) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274414894044026257412) (lf 1116987276527599660) (lf 7231916400593078714404) (lf 88255274414894044026257412)) (node (lf 516151) (lf 9150539909450900865052) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 698140414741495816) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 8559928836122088685576) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1140924421) (lf 3227973) (lf 8559928838321111941132) (lf 1140924421)) (node (lf 130304812884109) (lf 123151745384515) (lf 7305793455477668479024) (lf 130304812884109)) (node (lf 128106595147973) (lf 8264952087519248678956) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 891797948303196180) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10035389090457605734408) (lf 3211639) (lf 6125057700878335901710) (lf 10035389090457605734408)) (node (lf 8929043885775664726162) (lf 810743593928343568) (lf 1107994367903858758) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 1135002771931103278) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867093) (lf 138000520904752) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 253979) (lf 878307490923020316) (lf 1044916484390191124) (lf 253979)) (node (lf 516139) (lf 9297870667660967264284) (lf 516139) (lf 516139)) (node (lf 680011) (lf 1116998268757835840) (lf 680011) (lf 680011)) (node (lf 8120901689) (lf 1130533262801600592) (lf 8120901689) (lf 8120901689))) (node (node (lf 127005875298439) (lf 1116988376039227438) (lf 1107975676205924388) (lf 127005875298439)) (node (lf 106115624304816) (lf 8264916051025648255006) (lf 106115624304816) (lf 106115624304816)) (node (lf 106994141370981130044981282) (lf 137997836812296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 9002749773083725561864) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p40265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x511e156938ea88b152c2d054438bb21682a20c64f0d6950fe32793bca87b065402180b284d70aa41358099049950eea189202a8730164a0954378dde0e8aa15c34d06a20e8a9d6c6b70dbd10ee90a93ad087550a636991e2a83b242c46885fea75b1b4c8f1867f845647d22aec1cf040d10ee21d855d0cfe48749d691d1042a23eea1491e2910723ec44148fd921223f29d6c43b0aba4eb433fc65d081a3b1c8fa8219045647448f181cf040e0814a08874b0e8a0a9c228867f283a18722aec43b0aba50dc8e882152856478aa1bc43b0aba4eb69d691f48abb1574a1ad1d1286708648fa455d8cba073c103855d040950c632e847f285f18cc34153ad8456478ca08942e8abb484c7638ec506aa0d348fa919b045601548f19385286218cc3189203243600c42ae93ad010950c68fa822b23c6466c02a92130cba01f434182e308fe480c3bf8031167a02140bd836f0fbe2c7c485832310fa157490d542fa43250b63d4921c8877485c21d91f4a8574874a14c6cd284f1ea490c488780b2101429f88870879509644493be910f221c446890911de1f7440680850006054221dd20d00b2101410c822b23a2478c0e7865f040a504414692190d0a193c21d888f118623c647886b4a74f143c9d354178da6505aa11c55323354e9e28b851b24064e9c8b054218ff62082a0fc249074550762508690a75b4eb443e541b833a050aa0cc0310ab9505e1fb91e2a82b243c46385e8a8271014329853d08795046157938ea81f012c0bd426984ee09a41d1540da6ca22229ebd3d710f5502e47986b4a813184c395455d880618ac28b84208873101421c455b8ab6163c2ae54078a021562a02c6eb0c7a1872a01c17922c1500628c8420a7ff4fdc9fed3f902a14fee02181952799053e202843d029e4fe6198888ca7ef194c2a1843c8fcb230c3f2435f8cce01b4228435d86ba0e3c1af53f580761d5a9f9c5010a694fc602d808f00191fc648087f0866323bc406432d86620e1c19653ef8bb211042aa536380f24d8a9f6c15d0bb615629f5c1350b8214ca9f4d3e71a4a0edc63d53e7875a0e9c1d48c808e6b073402281e68e5f1cd4302872ea7cb244c423c8f5108d4f8e38087031b114f8626f84d701360382425c87910954f7e11d82a28a5314a42d053dd8dd61cb29edc3ed06ad4afe95f93dd27b64c0a9eed2bf25754f6e3bc930ea7b31ff425e887911354f5e484888727794afe95f93090eee4ae295fc7810eea4afa9eac09301c11d5e04980b48eab1d543068756a7a7073c104c669041110ce20585b90865217e483885e825f102c302850b086617040978532a7a30a0c145824301654f3e3a9875106aa155a9e6c09301654f2e0c3818101654f2628186f6a78f22249e2c90b11f14f0e0e8824300514f0600e861ca77f195c9dec40508754eee202806508794ee617a83a2a76f073c332861ca76b175c26c53b380ce4e7a9d8c0f301ea3f329d7d3af16421bfc58c53af8e021c0c5ae53ad92161f7a9d5c88712121f72453c907114d4ea630e87930de216829d3c04b08614d7e0e2935f03bd4e96201841e886f101421b53a39212221a376c7930dd94e86201862508d6107a376c6ed0b414e7e120809901c14e7639487a2817705742ed81b2816f02dc00880baa73713a407d44c38e4a1c5430e44bd897a15f426153998f2216fc38d87a6a72f15243eb88228f4b1e443d187a50dd618dc30e5395809610b23e3c00d0f8e1f12401c63308551f463e88802a727177c0e153918cbe081a9c7c1cf0cbe08129c6c2fd074522d617a83588f9b1f3445a8572a7174ca45ec80a717214e2620584329cdb102c0e6804d00510c8618e8321074520be31c84328003001c000882e8fff242c3ff48e9921223a247dc7d111f539ae7368e6b0b414e1e320804d085d4d664618882801314640038001001120be09193590ae520ae485882a8fab1f544174805916e047c3ea8804813b061c04e538585560a9c1d140098ae60024459890b014a1ffc08f538391de22d269bc30d1a6d4e063d78cb0a6ff1ebc64f537b89964dea9b9c5b70b5632ea40fd373103d4df60d0858b07454dee26482c2a6f319a41035377839e08229bac0df05854dce48d88c4a6e304fc0978028a6df04ac09c8028a6db073c3358208a6d71a4c12e47eb90fe24043f5480191de2002471c90111c54da6375872aa6b34d643ff53678f221e929b2c90b10f94d8e3358206a6c3238c480887e9157246c45548af8ff6231a421c90f10851f5e3eb88aea6bf220c461882c80130024000841d26bb15cc9adc87d26b3242c459535790ae241c40b535590fa242c46c491190ae241c488535384820afa9a8c6010ea54d3e9988914a69b19843a9534b86c20e5c163534983a2074c1d1534784820a1a9a2c389057d1f663ec87f901f5205643887fb921e20523edc7db0ff54d0e1d683a9193d4d064388855921e215299fc40f0822168249fc941127e00a299ec4ff0a914cee17a933984820f0c1d148cf82fa16dc0c74831921220c23e1c7c3119e17fa428c8f510a1213648d884c820f041c01453378a0214ca486c90f12194cd643793339236207a413c8cb104d246648d8918a6631f6c40d532f82fa028c0c8932d81f64cae40a890f0fed4ca69948ca7014a2bea994c0a301522d4a993c691073a1682992c4a109ad) (ReplayFast.packedGroup 6 0x4de60e7835526f11f1620287c4a82f1f1c44454158b2e157a7fbc0091fee08c48fa5401851a03429d3c8c7114b243c452521b88061894a0048fb8346070a295c81507f1143620288fa821b1bb42d0810d0a1914a629585288843100c210426b8d1a09aa90bc3c70745082603a81cf06aa082290ac64b277934de10d91d091ff035c01448fb8a7e10f247cc1cf06aa4d8a468c5210e0f5054452454f8a9e5112269c4d30b411a5620680770aa61142004d21528521974206800908a647d4a1391d1038e505c03684510a72508c9098d370eb623ec30f86330c6218bc901921b242e100c28b93a7243a1b9ca2786550e8223fc48588d110fa23e42ff84230d2a1c1aa27c02b01154e9ea1391d123ea485447d86312436484c31992030a2e34dca14800908a61974206941700da1144a11874b02f2513a47dd1f5284e474490a93a7243a084c47d53a7a82e05e49099429081a00242298d37242a1e0c90d93a70cba505c03684510e9647d4a1391d12846513c020842ea89f486c8fa9161065a14d41868d149a6f50a490a865d0012114c341941723ea484ca27921b0ef248543198d36a89f50a490a865d0012114ca28543b8d6a17ec3a05417a82e509e90a94290cba10340048453039e01e4228943b040a081c3a5921d0d7e509aa1dd4290012114c90a865d23ea50eca2786830c62486c90987791a6f05e469b543ba42a50a47fb8009242611c4a1d5429a3ea515ca2d8ff700d64744034919b0672483432b81c700ce44240288405242a484c29f945323c61b3490c829b2851514ea2b806b28a5516e906800908ca484a470c90b11c1515ea2b920ca85350a40fb54578012484c22b920308a6119426f8ff6a8a7084c8e844df8082022a26dc4db0b22137aa25c62b0a3a1c2aa1ac0d10fdb24243f648ed920223b2a19c2570c5212dc7625429906a21b4448843e90cb02340684277923621941c14009801209dc0368079282f4744a198ff684ef002413b9214a7ff040c9f8c519006e048a850c5d70bdd23c6375875084ef483413b806b23a2195c8fa806923360ce4202805127e1221e186851d024514de2f893bc84ef3fdc13b8075286909de7fb91f504ee14da3e2c543067a4ffa29bd19b23ea014400e920d1fee484c10c91d10a6e08ac8f145378a7e197c20286d30d9a485c90c864f0d0a221c21e8333111e080c461828d11e1107e1e3832684ef05eca25800f003201c488480e3214206540594009a42a09dc7fb841f0a6e05dc32e840d090e114429c919b242647d404587c5008200f401d920322c24284a1480090eb61a0c3188d288a6f09dc7fb921502ee14da69bd2132406458428c91f524360cb429a8d368a6f47d4906853723361f14909853f00c61234901942928051f1619983390f8914de29b94529a5345848fa921b065a1de46944537a3ea018c0458015008200f490191610a6e1d6ca0b921323a214fc32f82070666204229bc08b007a45840209203002a018c20292130a7e14dc8e8833928531dfc40845378cbe081c34183330c3e201a20fc2771fee485420f865d081a121c228853723ea058c9f9942923a1515636684dca7e7073c9b145378a6e19742438179081a11448fa93f323a24e44a14d42316494fce206845122c2484c2ec81cf26c61d2c2ac850101162d0c020851924054e463a5835c8a6f47d432e840d090e114429b8553243a484c3b694310d06480c318921b0a2e36940ba93f28a6f47d48cd84870a6e474419c945a8a6f47d432e840d090e1144a278683240618c490d92130ef2145c6d2817927e5107e13b8ff7242a14dc20f47c5a3a2073c9c8453782ee1f1229ac5350b0e14da3e2d20d23361f14909853f23ea123490180630eb651548e88339285151563e2920d2336484c29f848d240619e4031875b039e081c1999429a8062046081851902a215cc408886d116d1f168cd920d0f8a4744a0bd1f50672195c031840527e3484c29f843d111a23bc40681510206500a3e2c65f039e081c8cd920d242614fc5a287678e96156a20fd21504ee107c7fb40cd8cae01940e38405011e0a449f887d30f9e1f1443688c31216224441987ef087a07dc0a580cc8863102c218441fa3ea107c30f8767091a480c314862b242e486ca0b91d1042650a2a0bd21323ea073c32f8207040a1b4c1f694170efe2cf41ff83c102ee0e1c1dd93dd06b51d9e8fa86830cb648743b38b48883f514ca2a90a123ea4834202806328ae474432b833928b6123490992030a7e00d421e8889121621f420f84b7042650a490b545ba3ea022c5a48b25007a0dcc1ba8b1516660bd41dd8326a8b34f6c1f68397057951568fa920d080a00eca2c91d101161234909920328aa466c0ba9161006e1464210942590fa242c0329424a8ab0194202833928a95166a299457a41a484c32f81cf040e0ccca279203080a018ca2ac53f100e500a694c30d1a51514e0bb919aa8a318c4341544f8cbe1234a174807806e1464081842102a221ec21dc909100d09de90a8277087551362cb8554a89708648e854498816011c217542d851a1ad2a11c33b0672508c90e4ec790fa146448588b30aed09de13b90a1289250d2762c6850d3909de13b94348cff040c0a842778cfe478ca089219285a197c0e78205054e081c7638ec5285609dc0cc80b6a89303bc07191e32212)) (q (ReplayFast.packedGroup 6 0x23dc0bb817912064e76881910d043643fa481c4db120646548f9915b23ee472c32b853f02062d140a780c70d7e33ba481d39d00b6518c8e791d522ae474c29f864b020610e45a2888d066219fc199814f018e1afc481546380b60ce4a1f821b24224594901853f28bf2234198867ea73b4e748cf545d94c6516e01d808aa8af06fc2eb944f89ba334e04b80b29207334c0a58cee91ef002448191db11ed4f3e32d878311e123de00488f709b61b34a2f93cea3b7298c01d909f80da022a6ccc1cf0cca15740148d5185f6043a487c90f23f2472c10b91dc94c751740bb80091206298c838910521ea442c2598d51220e14fc6cc508fa81a10f2531c17923b6509c004945d120605dc26d88d5264e14c4847920f240a428c8ce9163080a017c01a80e7011e12cc0818a63289d423e0bc9427211e427c29f8b4501da039c3669098a13f480484f945722bd423e847919722aa515e25993d78a32365a8edc00902ee517448191db28c6016c26d945b28ae483c902921f214600d49bc864b27ad516e07680e72132516ca34c06b1211515e481946328ae14fc5a25463a11e467c8cc91970c96017c01a93d726f15186450887ea3b70024a2e890302ee01b41af88f502f20d74a31943f00b6476ca3054678436425aa30d22b23aa0d04a3051dba3b647c48ad91ff2396100c312834128c9476e10d91cd22ae476c2018625067a51962a08806a8c7467c8ca939d84364642481c90300da23bc9ce920508d6487a6a8d0f500da0d7c47a911121fe0d042a0835d1aa151862a08d50a8bf01ac26f545da88a01040bc88d5264e10bc216863d0a65516e85290970436426aa2bd21123e6086c8e7806b28a7199435f8204a89f1f2445084f0a88f235c3394c2998520db4623544580da137aa1fd1f7243e086c8e9533ba67647fc3b491f8a8734674a14c5e70aed509e03688eea79f4f3c9e4845d280b479410991d2a80701049fbc633085d4f3e8f9845d23ed3b0e7608ec30b410036198800ca6970fb49a545378a6e4e929e4d1cf23e6084c8f053bf8f8221ea48dc91b23e54e7623a8469240d4e5625184dca70f198c228537989664e829b6c78f0dd61e329b1c639085d4cee3b6878124554cbe3ac86eb0f1d4c9e2c7859709b1486e251802892374784116921091ef23dc907845f243d243e48591e704264752485c21b045a4722484c2af120f199410249039206483c22a9204920711a422e920091ab161446a49019002003247bc47508ba484247ac66b08a123be32e845091ab162426c410da67e0432066c0e50199234e33493ce829f018c0a748cb876a4cba097c013025d230e3ca93269183102ca0248bf880a4fda44cc7912739063e0be818e834b05fc0d241a982fe06a20efc1c503bd06460be8190832705f40c9418b82fa062a0c6c17d0319106e201841a883b100c20e44238806108a0d5c17f0355069e0bf81a683ef071c0fb443d880a10f221fc405087d21e6237933a905321e4414481d90f220723fec8790ff921b646588988f9721b43e547d390da1f4a3f3c86d0fcd1f3e46187ce911f230c447480f9186203a44bc8f5112d20e647a88388ff323d43fc4857920e215a41bc907106d219e4878866907b243c41e4895921e2252374c91b0dd121a648d886890b7246c42d48bd91de240a11fc901047d228648088a08fd3242c3f447c192121f02374c8f70dd117fe46a85fe9177234c2ff45839182160a45cc8bd0b0521ae45f858290d322e42c148679176160a1c1c86b070520fe4348382907b219c1c1423f907a08fa3e5c83f047d00363e5800c8f931f2400647c18f8200323e7c7cf00191f4e3e9800ca433017ca1f435f881a0d7a909c465287148363c993c8a40701949df40bb830602ea8fac40b272920be205882e9007102c401410f830a043a37bc7930ded09360e8824c840b073c1024203839e080a0d0c181034107be0e681ee83db07340f641e9839a07a20f5c1cd03d508060e78200885b102c21646918f2a1a423d1c7910f451e863c887a08f3f1e443cf4451881a114217fc1d305fd079e0e681e68367060c0d947a78f221e9a217c40b085d10ae205842aa3c701d49bc46958cce1a52135c1d104d547460389446a33701e49b6516188164e1a884c05f00ca43fa7fbc39707220d6269bc153005100267fb81770011187e18f83a2851701ac0e782ad040900268cd800900c648347fb861f0cd6016c88491f500d6073ca138205055a478a142c28507120a2a694c58909b900260049212840f01ac04540098012187c7fb806b040e114c23784df240529c6064814c90fb11bc90d461fa3a2002410d91f4840f00248fa8d372426466c8fa80090f023fdc103806d081a073c335940326c6081419982af055a21f422885390bb213742cb84a10ab21d2c3a68a710c3a187c0bc91611a52201c31e920290fb500c1038ff723ea120490180090c4a073c103866b1fee01b410282af2432191c90987810ce621f446c5403a3ea002411691e290fb242c43e933b2805509e1168008a8471afc370533b806e486a90ec021016120d631c944890370fb499d480d90360e0c465886a8f8b21b441a42079fee05e400491f51a6e483400491f52426118c8b0864b080a3fdc0e7806b2846466c081853f0f8a10f490e888d0cd223bc406867f0666081aa11c1771fed) (q (ReplayFast.packedGroup 6 0x100c2f091a128ca459a2f0c6490c4a19cc46c88d726ca23a447e88790d6a45542fd85410e8113ce46c867284f302443f9827900b613cc47c920e89e709e402d87f3012201ac48488f708a600240bb91a3233e468433484f3040909e604882c900d623dc22980090bc244248c8920f11da189433586470ce602240bc820511b2235c8b1828d26ca1fb401b93a126f20344851808d04f117860bb87f3012201ac48488f7120a48447668ecb2456467c240866b27e6481c102834d06a24e1490183fd08a60024044817922ca146401b85e702061784a1481890966070ca2b90a4920b05dc3f9809100d6242426d809100d619ac9f9820507da480c15382c9101623dc4848453001205e448284f3023f3b4476991a122ce50ac28c803710f2040c76383fd1102177c0e18801023d2416048806b121248bc32389048fe702440358909059223dc2298ebf0fe6016c0bb84db233e192440586250ce623649b2887902f2455275fc2c900d61ea447647f382ee0244035890909b602449f9873700d619ac10283ed06b60bec1468333081a073c47b808902f200a404680d10fe60cc475f919f22ca4fe433f4ebf8e6e1924482c8f70112024403582c9039e114c206866b27e6202c1028625051a0fb41ad82fb0052023406887ed288d23b68f28909244514b6296938890170244035866b11ee1204229800923be3afc75e890927e608149048333051a0aac153864723e6039c84e803b02ee05e4a2b91972406457402d880b24160666a1583fd0332070a405c5410cfe202c40788ed120a50ea8f9c06b12124824279c28d23e613ca901c5dd036547ce323889d114223a446d86b50be619ca8e7c75b267623c48fe5191a41e121c90f48f9a44a23e48ce515f89d2189446c88d726ca10ec9d0841b000615840a851578f024772538c4b32871224625388688fd721e4276d3550ce502462768091220243fc109910289e7179c27947c58c52023c01a825701561fac9d244ed812223dc004817702f2243c243848d22be517427691c922ae474c8e680ed0a3214fca3d44ed91ee114c0bb915f012251742028179121e12342438657240613b4444888b111a2244450833127061f14538853f232251dca3e9470a3234564109915aa2bf23dc048890f090e4f22276d1df042647c2048c09109da440c3bf910a89db024447b8453287e121c24684ed239e474c8e6805f02ee464429f8439111222343ff833102f2472c8ab93ff06ce19fa276c8f7287e1234243809108a613b49079205080a195c9018889111a224419887c514e301740e3817702f247dc8ce91630672040c01b81f714e21f1a276c05d11ee114c8f9920311162234450833111ee1234229800922be1b4c2f384ed09621dfc8fd547d801213cc2b4856d28f72d5c46a93270a6147ce47b84870efe47caa3bc657080a01740e38103006e1f1c05f814ea87f0244a3b943ea8f348443c091f2a8ef1deca3ac77f23f1518625893a0a87351842785109a41e1204902453b8efa47da048c8f708a60244243848d0a7643fc8859107220a442432b817721ea14fc21e888d270650e2a38c5190ae550e60bc85730a3243b2a14c57726b6107229dc8f70122123424384530a76473c8e991cd00be05dc8c8853f087222349c181790ae6466628c91568a7723dc0488453001214ec8cc920311221f1444683310cae101402e81c702ee05e4a1491f7233a458c19c8037020607dc53887d2a853480c4469383287214fca145439a2aa1464a1c539d8a3210728ccc8f708a6480c446833100ba1234902915f82ee05e4a38919722ba14fc33f453b91ee0244243848d2402483c229800902ee46640bc91f322be0ce429d4091a87e02449ce5195a706223275cd4130a7a3ae2048c091232a47548e7805f239e23dc229864b277a4e8c46b946f23ae1b2426d54738b761e7aa35c8d52141465604888f708a646548fc921124062234198805d02ee05e48cf91650a7e51aaa37c6210ce5465604888f702ee114c004821b23e64654901853f111a4e0ca14c5e70ae93ae644693830ae9024604891d511ee12048e691d30012114c418817922ad20c62f38ec681230244886821b2205047e0c4811e900b21e4a3745e1900a15da048c8f7090251cca1f800908a605dc048817923f2467c19c91650a77040c01b85192852100c02e81c7116622c49b287c7087620c4210814d0be203240fb4091801223dc2298481287e51cc0bb805d038e086c0bc91951d72100c8ad8103006e21e428c887b11021f0440093830122023c9ff811f0aee15cc1d885ab0322178429d886910253b1e7638878a8e7481c10d91f0a8e3465c19c91f0a8df4de4840546d8efe4772a31c5b90a6105260a487c684f312c405a827924415036a069379806a4de2a2cc3ff070e0d5aa02c62b08414fe690f85412455476e8f2854123dd298e2ee83ef0365240e31387990e1923de8ed88f714c600ec0bb890321ea442c883853f00c605e48768207220643fc19c86570cfe4fe421e49039206476c47b8a63007605dc0048179040e5164a31945d28da50148fb546d80be14fc21c8b45111a03b419891dd23924564a35c3390cfd518e48191db28c55166004945928c71b3426d5459a3e646648e7833923c203b41488b2528b22c0aa2ed1952322084c8c94903920601aca2e4903a3b6) (ReplayFast.packedGroup 6 0x1b7435d864894e3114c8e3853f086a454c02e92a3091e4c4407684db0cb22544935864980d610d426d820502f20a34324495180ba2544951414d80ba4a8c0a6926b12a3084c966414d80ce0334875803b012601747d58fa9120e4c7c48d865f040a0ad405a93cd07920a0a066c0cd22a60534033805d2546022c01f922d043e4b320a6c0cd22a6019c02e92a3029a4c042438485263e1b7410b850b24d5053698d91c7019a454c033814d086a14fc2ad8951120e4c7a4a8c48d091e4bb498884b3169d241e02e92a3045a4b320a6c45300ba4a8c0799311090a241c247817926024bb498f918f00c614fc01a864b211e21f2066c14d238e05e48c7810300664b34043808908a601749518fab1f52087c9168951263e121c48d9301019a49aa4a8c05d045a4a8a48dc65f0c6a24162ae820503da206c0f548118c8207b23f8c391050d053602e92a3259a087c916803f011601ac109926a80bb0174935806b029a1fc448392ed263611bc48d480780b60c2447647f1a6224c6c0a6805d24d601ac23a8469263e20fc976414d80ba49aca34932300d6201c8a9814d2602017c90c888b0fe22414875808f12a24c4407380d1051a080419981771022471a4a8d31b00ba49ac035890725da05e48c7890521d600cc403915328d24c8c0a69301243222249b2887d12371b5c98f49078082122c0454905900e454c02e926b28d24c8c0a69301243222249b2806b02f2463c01d808b120a123c245931f263621e4976490580ba49ac4039469029a136a44ec64103d52046403915300ba49aca349323029a4c0490c888d066205e48c7810300be054429f931a829b01749359469264601ac0bc918f029a43ac01d808b0902121c976931b263e191c312887926ca23644088672829b017493593f3066601ac0bc918f100e454c0478033029a121447a808b0a72010401f816325da48b48e38403038a016c006c103001a05420a6c05d24d651a40bc918f100e454c98880e7029a120424392ed26364c7c5388878829b01ac47a85d902ee05342ac480584e607aa02ec177100a4c7c8e3805d260201b4243808b007e48b410692cc80bb05e48c7931b113a201c8a9805d0cae143429f888d066219fc19c92cc9203143429f87cd8f9a223247ec103011e00cc20294170a1923e601f81e6913b114c98d889d263e118c2379301288a4bb244ec89d11ef1b5c98848ed806e100c081890127fd2276229931b08ea11a498f940325d921962ec8554906301b4405c4870115201e44f8067100e4bb441f931f0082022c2409301263620c42298177238e018c29f850d111a0cc433f8333259a086c93582ad0401201e966889d08a6019c7d58fa910ca48b401f8807263e202c418821b21d649ac14582ad0c0219ac10081eb03da4c0417a827104ce0e8c1a791c700c613dc9de940d2621201e01f889d08a64744243848f0c6a49ac98d9301262207ac32b827321d612cc403889f82f2463a403c7f3100e21ea44ec067011600fc91692cd10cb089c106931f23a249aa41fc041091a022a418c6450c9a0a2c93548118f024b32405c0930076202c91682730169202e11392cc900f4e8c2868177238d201610d92cc8fe700dc9ce47eb96c22d942b08b5a85770aec3e0c66526ed142e15d8906823f142c379810e8123002447b8453023e024488384870902442c88687c12209024608f809111ee114c88587eb221e193c0bb90f500c614fc286888d066201ac0bc90ed220619fc199833d0aba19a488847eba216101403584530cca1574199817902ee43b487a80630a7e19fc198888d0a1a17c43258807221a1234882450d80c614323e0c17921da440c3c08830823f23dc048811f00d6197c10284870d7e136a324c05f0872254444593270fe221946cc45fd87ce0ffa29bc035096614da2fdc847107d178643388c68a6f13c444f889d26ca4e8c29b411f8bc2047c02f8009086a23dc2298491008217ec07691e723ca455c32593bd111a4e8c9c188d728de47a431c93890a1e05dc2b9853f232517ee2fe921f023e23dc02f80910bf61994035845302f205dc2ae9165233e0ccc29f945f087117ee2fd811e8bfb047c21a88f7092217ec08f80910cca017c47b84530c964ef444587f10082102c21a806b02f205dc102828d01a202349938d988bf710d426d45e1823e10d4048806b1212136a29dc2f5064d09e63348204823f047c48d809127e601ac335820507da103408f8278854f092430e4279812201ac0bc81cf11ee02240bb86bf05860e5c1238029021e06662c7814d8b2e137208fc11f11ee053429d9190829b0244a3c866b28ea1e043ba91ce823f02440358179059223dc2298279023e44248c8920f11da458c20186250cd64fcc323803702ee19cc1028333233a235c146805b020610ec474814d0d6a02fc2fe87c0823f09e4048806b121205dc26d800901ce02440358179121223dc22984810cd64fcc102833307da0a9c901811f1d9a3b2c8cf9165214a481c02d88110076515c0cc93f8823f0244035866b27e608141f69203054e0a340bc8909059223dc229880b0c4a047c02d91a122aa191c3f5411f866601ac0bc890908a61784312833300d605e44848453001202242fd811f0c8e19cc46c936510f220147378e7128ae06622fdc625245e468c8b486471d8e457c33945e18c4a)))) (q (q (ReplayFast.packedGroup 6 0x8546f154b9a972088c10b8eb2a9733b2c1058eeca96f0e2c1ce8287296606140c38ef1296e00a40e694b8a96f0e2c1ce828729663bc4a5b94b984163b3aa5bc60703d552ce0c28187039e00a430394b31c8a52dc0f58ecea96f102c7aa825313a612cc7be82230d963e52a59d4b304aa274ca5b94b92977088c72054b9881609544e994b71c5a12c43658e36a96f102c25b84b51e8e52d611186cb1ea152ce303840b2966095c4e984b703d63af2a58c38b073a0a1c7128185030e52c40e780290446181ca59c1eb1c3552c671282171c3d26fe0c28187137e26f401454af84aa386a44cc5bf078e22623e6c53d0f9a504aa56c0a9032152ae2b5856d169152a6208840d0aad529e2ed874b02de1562a52c3cd0b86523c9b3870f293921ce42f887282db059c0b68028a947172c0be85ab10cd52862808530a93f091c161549d8d4a1a7c30e549b8e2e1c9c30e54998c1a180439848cd8b56524a3fec0fb0ffa2332a4bc2d9010603faa4ac677088e1242132c5970b22156212fc26506f6097aa0ac5d9282a1382a49c3b501460642a48c5c10e36523e1e687a2a80b170ca02548d82660cb2a43c3a9059a521aa45c6130e65129e2bf84a70a410b162ec844d09c10b061628391058152262ec81570ab1521e11d8260a90b04d42984ff79fee0afaa41d27b23464772a40c5bb26cd51fe3348202a8fb1c1418a547b824e51e6284810ea8eb00f4045547187824d9aa32c5870ab1517e0388200a8bb4fcc26d54578d2a23d41ac4319875e075c1b98318a88f128c04e54458c7607aaa21c71d065150fe31d81e8a877209c429543583e60a72488c911062550a61c08312a84f21249988192a83718fc31d87a6a82f1a7c3d2540d8d3216cc3cd5405879a4d9aa00c8571089113e22784daa7f31c743d153c983e21cdc1ae53bd8d4e1a8430e535d87964d729d5c4a70a3d4e7609d8532a737217c411535d8b7648ba99dc63d085d4c8e3328202a63f1414087531b841e48e2454c81d11514c4614382810c7607b2980c13306554bb62808556a59b1eb46d652a388961872935c1f3068948be3549366a45b19843a8522b8dda1cc2912c3970505488e1c88282a42f229c28f521187d20b0a905c2eb04ed0c1e1838262a39f473c25d5207875e16b405491f38236064a8e7c8971031471e4368914a34718fc0f450a780964d8a7e5c0a90d323f2c85382252199468631a81e8a33f07a40f38601001e08128cec0a7018e0b3c0d4939b23231fe4412518f8a3200dc9ae8420a2d318d401f81eaa2cf121ca13410780de041a8b2c7310e560bd490b410982120bfa15dc0710575457e28e94048643004404c832103d9142e038850aa2af09dc4208260a2ab01140f550ed8c8243b28a9c00f03d9444637782fea21f010ca0d510b840a206c2ae506f801e07aa3f6c0490c7e0c940f647df915a15123eec047085902ae320804d2711017605592a3259a0174115906e829309341d140ab8156017483786cd221d033e04287df0fba4e8c3f693bd0872033c2fc8148a20f184c3018730a1db013421850eba6aa4e92847c2c90db93eae3198489289121ae44b886a9da718cc88844d3899e134a47bc62d27491fce09d832a8fd30bd41ad40aba646017483780ab00561fa498f88f70fe643ac023804500864bb4916918f041e0884316926b254647448a980530dae4c4407580850fbe4d94066931a91ef23dc76992a291ef01748378221245a0134976847126351fce02e906f0fe64a8c11592cc8fe71fa498f802b001e01748378fab24d6083c916804d00924bb48c788f71f5649ac3f993010ca2017483780571d9923de02e906f01e223da3f9c05d20de1fcc07880e32622132c8a947f380ba41bc02b80850fbe1f749b287ed211e454c265931109661fcc98d508f80ba41bc02b808f053603427d5c05d20de47449c79153051a014c04780e3010a50d43ee47e980ba442c83740aba6460174837908f21d602ac88787e9245a01748378fab1f524b341158219254649ac48d807921d93b4e769931aa1db1b5c980846126213b4e02e906f08ee23da3f4c05d21da41ba055c05d20de00b47699301220e454c02980e3010a1f7c3ee87e90fda443c02e906f01c6023c02980ab245a083c935807928024e3a055c05d20de00b47d58fa90c6a07ac12780ab22224bb425993110dae4a8c10a926b00f2246a888c47f085d441e02e906f22224c7c88392a323a249ac10c92cca22301cc02e906f043a08bc93592a3055a442633582049da7017483790f526223b4c8a99109221f4c7c885c2312599442688386d72545441e02e906f1f563ea410a822124d648b4038891a9da700b40718ed2a1eb193c02c802d01e23b3676693bca11f0174837908f245a43b611292cc9da7014c769508fa59a0174837822b04624a8c98f82730c913b4e90c8ecda756021275fc8a7117139c631f81ec9b330bd41f6835a94e316142ac495187864d1a483c157021d227e01f806b1235192631a81ea829b1404a2140cd8a32108202ec177019a43ac01d805d260201b4483880b263d01760a680cd21d600ec98d84350ab601744a8820724d5017602e92a314e24c7c324821724d5192622991c70a7e454c02d8a71263e192c21e888926ca1924988848b25da21e444f464994e2114c8e3853f22a6017495184e301da) (q (ReplayFast.packedGroup 6 0xe4c2c685ef07fe070a780c2131bd93b461158ed89c9f1c3c3d1496f925a393c46f8e0112de0e74768839309960b0c10a91091dd925be72788df1c0224b47208ed1030a061c4b78f991ece193c70080ef005a3d4422d8f009e1308ac7994f0180b23b324b7ce6d12dd3bd632e84e09dcb08841158eba9da31b1c3724e879d0e116c2388f629d0f3d0c2328f4c9d0702a45754e778b3e165426b4e6b8446378a727c92d045e08b46f6492d925a3c4477e8e4f046237a2727c92d1e223bf472781cd1cd5393e4968f111e1a3bf43728e4f1d061e040c281870052102c2068f011e0a18940bc81771cee3a6c29f918e9d0700fc735c2271d69393e2378e4f1cd539fe205840d092939ae229846f26c63c02727c0411e0124b67128185030e24b4727802908163c0446f8f0909663c3478485950b1a17bc2f38a809ccb1c6c3d14e4f839e3b540e68eb5041a3bf2496c6e50da2393c780892d1bd23c342388015002e1b947128f09096639943628e6b1e323c24786838b0b2a163434085ef0bce37043d487ad1e3e505c6e14e6b9e123c342ca858d0bde179c6cd4e658b3e165432c865d09ad24b63728e4f125a3c32725c60b0d5924b6780803f007a39dc1c5839d050238940c0858d0b36146429886d11e1212cc7328e4a91bf1b44372c92d0dca237c7808e4f808237a40268e4e91bf1b947128f15125a06042c6859b082612dc46f82591d6a012473b8f0d0a621464732cbd301462d3246fc6e51c4a3c5425b892d07160e741438e65009239dc209858d0b36237c7864e658dca389478a84b7125a0e2c1ce82871c9637a4727ceb5044a3bf2725ceb5007a39dc72583091df9392e1c583991cc9273607984b315e526fe22b8f8a8dcb1b9449689bf1c0a00fc767821f1e6d26fe37287c491cf11c47c547c584563cda372c92d07160e7414386e50f8a239c12b89bf0082392c72789d3139a123c1118f509c9f095c25b8af305a61afc6374e4b8b361634020803d0a6200fc47382571c9612dc64b8ca11cd63a1c72784691cfe13247414e6b83022e241c58399023639961938c7c9c97010412b89d3296a27367a394bf01e62bca4dfc38b073a0a1c49686e50f8a239c4df89cd096e274c3658e4a9c9f115c64b4e4b844638024e6c92d0dca1f141c5839d050e239c4df8257099a37640728af2937f37f412b838b073a0a1c2ca858d1bf212d42f785e71949239e6ea8041007e00f477a8e1b0446390436594bf1c2a38b42c6859b1c7a237e298851919411f163e287d5845638a23e2c6e5125a1f5446f88e70f8a08bc2668e648f8b08bc3e28f51009a25be1108eca8f8b03bc22d87c491cf13241178f6691bf1b8c3eac2210fa9230e4618f5f08ee3d8a461c46108ca3dd23eac7d50456085476c47d584561b9432c80ef04ae24b41c5839d050e081446186b90fa91f1625b87c491871b2c1c5839d050e002425a8af28fab142c32c8017030a0e2c1cc81871cda012431a91a1276e396c791832b096e1c4c3e284530d051b963ea822b1c523cec2c6859f125a16542cd88c3073a0e4c4b782bf0faa0884117822b11ce0b0c0158015002e0e2c14380ef0dca237c25b89be91bf095c57946e58dca3d443149433096e116c472935927491b96327840504ae1a1432f8ebb1e4618d43149433096e187446f89cd0dca1f0a473c04d1d751f5649687d511ce104c4e98e49843e37b2473c7d51baa095c1c5839d050e24b44b78e490d0a0a346f89433096e237c4748af32882392a3eac92d008239243ea89d3043e3c8a3eac39d072625bc496803f1dea16342cf803d0d0a0a34015838b050e16542cd87d51c3650cc25b88df15e623a407986b50012193c9bd8ec28fab087c3ea84b71c511f56314868503022e2434e88e511ce4d643ea842303be046c73d4e499c92087c79d4e4b873a0e4c6ea8df501e64dec6fc4e499c1200fc76849d393a601340208de293a737c401f8ebc937f3d0c26594be92df25bc4df89d31bc652f411782050cbe3b2a4e9c9bf12de52f41108223040a197c70049bf92de26fc70d8223041639049c78e1e937f24b41c5839d050e25bc77a8041137e274c75e49bf8082088c10589bf096e3d449c78edc92df061c0c28e6d125a00fc1c5839d050e25bc6ea82151c3e081432f822f1c8125be12b896f13a712dc4dfcc6f05a62bca4b7cdf1042a3b74102865f045e3d42496c38b073a0a1ca608ee507160e741438185072616340c394b31dea274c4df82bf039e00a4735892d1c9252c4720936713d21ea43d687991c9e278c3c18e4a925b0604496896e9cd73bd40c0896f1c8a24b6052892c937f3bd44df94b70b3e06142ca81871cd6073c014840d09c13bd677a94af1c893bd612982571d9d39ae735829505223bd2735c59f0b2a16342cd8e55052639aaa5bc18703060382a59c38b073a0a1c78a94b71c493b961c5839d050e3b9478a8e25296652de75a8259030a061c4e984b5096e3c24780840b0052073c3048ed5085e122c1078de8a9670e2c1ce828729813b961c5839d050e52dca5994c3298252e43658ee4a98306140c394c0a987387c10582171c3619247204ee5830a061c12b89d3297e12d47368ee504160022a60c1eb039a181c01449d3830a061c4e789d3005152fea5f84b5096238b2a5fce37096e3d1aa5ed4bd041608846f254bd9d66) (ReplayFast.packedGroup 6 0x50e4722839d071606042cd803d007e3e2c2988e8f051214645e68d970152326249fc187030603841568ef1043a0844702803f1d9d0abea1c86e528223e540c38183055e03841568ef1043a52d2157d4b31eaa50e472294111f2a033c7be839d030a0e2c0c38e69127e11642398f6b1c0a10342648029055e0a247d0493fa87239140c28187127e038ca5ac08b1c093e8673481cf1de20e740c083931f420b1c14d892f12e2028c4de54b3a96650447ca8187030a39b4767840b0052073c1088ef0a967061c0c28e6d1d9e50447ca804104523812a58caed01522c5aa1cd4111f2a06040c39433296202c41398ecf045250e2a58c03b008a38141148ecea8ab011c9e55433873a0e2c0c08187016602dc0228282a8235044a199439a8b63812a19d41128663bc410a820f1e2a3b3c0228273298150ce0678f7d073a0e4c32f820528661b5c9bd543390161f1478a5411819e3df436b86e494cb38142328f8a9017167c2ca91d128221382159c185030e073c03c8028819f138c2cf82b310163b3c0678e45073a0e2c2ca943327960a0c007803b1c0a083c778890909b90acea2a94391e2a202c76784e30566019c702807114c90ace2cf8595030e060c07082b309ad51560678e4528723c54a198187030601cc17080e0a873202c0678e45073a0e2c16482832867060405b5417842a38129ebc0bd09b1202e0678e45008a4f2a067c4e3013e033c734880b1de201c47b386e49017202c70282191e6d3d9e15680711212505a532c20f1de1202e0678e6909c6167c04f859500ce50cc37282b3055a3bc426b840d28aa3d5425982af1d9e08447ca8f8b08d2202c7c594551eaa16342cd803d1d1e299429893d694cb121c1088f94855f06140c38f66819f0abc271859f019e38142ca80bd09b251547aa84b301ce114c2438f9528724de2157c4e30b3e027c0678e050b2a02f426c94551eaa12cc03686e5081a13741578ef1030a061c5328029007e3b3c10894b294cb2994366846b1f29515603680411f5a1204304842e855f033c70280bd09c6167c04f859500d61b94a3484dc819f02f4271859f013e1654a2a80cf11be01e426c40cf817a138c2cf859509ba515401680e7011e52c415780531212398403a8f6b1d5a101406754b38d9a3e52a58c4771f15515677880bd09c6167c2ca9441042a515478a54af88a60212a29c5d303515106778821d1f2950ce0c3818300ce0382a0bc59f0b2a398426b53558ce64d549bc53a19e022cec7afc7b516c93c063db87b31679398603c91089c6f21c41fc4dd9a6522b426eacdd91baa038c0738df89bab37540758e369bb3376470880f11cc1387e0c08e098306070a6efc8df001e0e741c58ddf1bb201c470f8f01050e38246f44f019c3e237c6ef8dd900e6167c2ca86c50da2135a70fc8df1bbe37640388de51bd2085c7004ddf9bd2237c6ef8df500f24e82704c6492979377e6fe8435017a167c2ca84d911be387c6f280751bbe14fc2ca859b086a155c6ea8de9139a0e741c58f01052a38243638f5e9e03237c70f8de500ea377c2ca859b086a155c05e839d07263c0416186c70a7e37546f489cd073a0e2c7afc2871c0a095c57b4f0191be01d46ef853f0b2a166c21a8557139a2c2270fcf011bd127364e68f5f1c3e03940748dd49c3f3d7c4e688df282e37547088071042a387aa0bcf5f139a03bca0b8dd8887f195c21f5417939a03bc7af88df00e203cc6fc8f5f1bca273446f800f073a0e2ca5e82171c0219243688286a7433c046f24f5f939a237c03580671ebe039472d82131ca93d7e71482131c3d273646f839d0b2a0e4c2cd8e25139a39640718de900d201ac0368e9b057a3c1478685570a7e39de76a8e9b07260e640c18efd06ae0ce461680c719a9273603380711bd23b544b7c2191df9237e372896f139a237c496c6390082122c21748df91be24b47af896f274200fc73b892d045a088c75d53a19cee25bc4968185030e00a41168f79881a16542c6859b02f205dc2988e7b0aae3a7c7918f271e5e14647bac53f15213d7e0e681cf297139de4e6896f1cee3d1e27b808a9cef25bc46f892d007e3b2c10f8f3291bf237c4e6cf5f28a6505c4b78f5f039e24b40c28187139a3de473b840d005200fc716c223001127364b78f5f039e167c0c28595030e273401f8f46939b24b44b78f5f282e38b40e78fad073a0e2c1409433139a3d441118ebc9e8f00a4718c40d09ad38b61278e311c5a3dd2718c03f298138b60e78fad1c5a38c42358e4104a63b2a718c1cf1f5a38b40c281871e8e38c42068029005650cc079825309663b2ca1c93a0a86752ec70d54178b3e25bc7af86e50b2a18bc32f855d282e135a7bace3704a60022716cf751c59505e1c9839922ce121c3418fb182c61d2c1ad4f5f873a0e4c0c381831ebe3ec415f80e09f633d7c0c381831e9938c62cf85950b1a166c71882531d853eb60c28187081601040144f5f925a3d7c372859f0b2a52e436284dc96832d0456380a915e13e6635f82be9eeb094c75e4f5f92de167c0c28595030e073401f8029081a13644b78187030a073401f8029081a167c2ca81831ebd3d9e0e6803f00513d8e1ce8393030e060c07084d5057d3d7e07086bf09ad3d3635f80e09e8f10d473b4f438d8a3eb49e78fb09e3f1c3c37b496f92de16540c1838b0302))) (q (ReplayFast.packedGroup 6 0x21f643e8ed11da921f610a896e819f0114067480b819a202c6f48e491bc5202e4058ee51d69202e11282211df9167e00686d30b3d1b960a2817a805f0134017459f801a03342cf82078dca081c40546e59bda1b94700459f819a00bc36a87c5001e24242cf47c58f8a38046f2821b1bd920b64168de31bca08346f6459f8b2a167c7b384dc8fa3220ca2547c58f8a1f42416c82d044a0864759482d9db2083c75d480b9e6608a475d42078462081a3e8cf33043a3b623e2c23104323bb2372c2270462378a103ce01044a3b2a067c63b04fa07aa066c17702f2033406787c5040e123424387d100d6202c37247d18b2a166c2ab839307320d5c47387d104260ce4106887d11fa14fc043882c91fb167c2ca858d0b363c140408ec290fb3c340408ec8905b06140c38a27145200a23e8c59b0b1a14c40c281871ce63ba477087d11db9081e06787c50b3e16541c983990b36081c045835700ce01b42ab88e7105a3ba4770853f11fa3954317839d07160e4c1cc82bd1daa087c75981ed03d60cac13e86f9139a2cac584833d052a3d0a416c8e70b2a166c2ab839907260d5c1ce8213067224b415e887d105a396429f8e77165524b62cf859511fb1b3427048e79d2e084c1068e9b01023a5243ecf0d04263ba2416cee104263c123e2c82d040e1f1476c482d9e5e39ec74f81850b2a16342cd8187091a121c2988f230aae3c9c3e8c5190a7e2a44546808700511f1674f8061038e3cbc73d85950b36022c033806d1cb6155c793853f0cae1f1449688351e5638a422e88fc8f8b3cbc73d858d0b3614c4791851908ae3682067c00f00761b4c46f40cd819e00fc06687c51e663b2c1068eec8f8b1f14113821b1d651f1675d82111db1033601d803f008200ac3e287d11d3e39ec797800f0076237ca348f3b0c8e0104791802b10fa11bc43d93a308761434793910927e6033415683330a72396c02d867e8fa3003c01d88df007e01f41138e951cde274c3128ec90f0211bc8c785390a7e033476047c587160e641938ea91d163ccc7658e4102060c247a8862d1d1606042c6859b0a623e1c9f885190fa22c645d6882d0146077a067c185071616341cc859b030e033c7458f330f8a02041938ecb041a0c2477681cf00d63eb40148f510a623e1c28c8a148f8b3ccc3e28f1104263bb2067c0cf0f8a239c76a821b1df9239e11682171db11f1603586e5a796237a157c4910115033e0c281870102033c11382111db2073c0358fad1ef200a2067c59f030a16542c6859b030e3a547378ebb04363acc0e7806b1f5a00a42988ebd081a52a476485191eea3b0a066d4690b3e165488488f5055a121426e4081807e00be13a9444801b033c7be800d005e3b3c0408e05091e3e541138f36810300bc76782251e6d00be0178f55001a114c0678f7d0102003c0158045007e01243728e051d1e03347b584831f163e5443c82af110a1f9c10e80851de2014c88482ad1cd10abe040803f1c0a003c02286e51c8a038c49f8e68819b033c7be8081001e0114372800d007e10d401786d70929020606687ed001a114c0408f95019e3df47c584831ed6123c7028059019a3a3c0178f550a320abc2cd858d0a6218d41c58f3705663ea437593670e550ace3b687cc855f1d6c3c187cd00b903360678f7d001a02047ca848f1c0a120c7b58059005e3d540188f8b08a606040c38fa5283222143f380850dae02cc4e64081839a00bc7aa800d019e3df40c285950b1a166c0c380811c0a12147c58f6b055e3e942978517019a021c0ba80291d5a52a47ba40cd819e3df400680811c0a3e2c157802f1eaa12147b5864b0c4a0734229818507160e640c38e8f006e033443d93a30a1a3ab403480290c0e0cac0f642af801a033c7be80811c0a12147b58f8b005e3d5431284531e6e1e043f68e8f231e086c29e853f1de23ea48f18eac810319bc0408f6b081a0acca204081805e01f4337800d086a1252017c0cf1efa00342458e05091224f47ca400d855e2d040068e6900e6019c532400d96820abc0068ead00d201dc532400d8f8a3d54157800f001a0204702802f1d9e19042174081801a239c5a087c51eaa0204a2a8e051c8a00cc4df48e7855e01b45a28f6b028a3bc42ca83930732166c7c585571e6e0d5c29f83391655003615788e71c0a01b47b58405168a3bc40e387c51eaa0144a2a8e45011e05e47c58f371d1e14fc19c800c968b2d04157807900d629965328f6a96831f147aa82af00a2239c702806700d601b40348e691de23dac75694551f1605e40e386571c8a23f474748e7927a239c7ca493d84623cda473c7c51eaa0abc00780cf1efa3eac36b839d07163c5414382210c923b3a3e2c2af127a3c54473806b0f8a3812473c93d1e2a3bc4a0b8ef1127a3c5447382af073a16541c9859b00ce01b40348e69057a3dac7568f8b0aae0a4429f8cee927b239c15785950b3624f4702806700d601b40348e691de23dac7568f8b0aae195c29f850d168a2224a3b89bf82f23a3a49ecf37019e3df411886d71f29239e49e88e71c0924f6157806d137e3daa157d4111f2a52cc7aa82af08de3e2a157d4391c8a50447ca86e529663d54157893f1cd2023c312803508060e741c58181179a38140718b41158e24f4144804903c23a3c58a811b0226108402993be979b0abca598f550b1a) (q (ReplayFast.packedGroup 6 0x21c43fd953193a6370a767c3c31d9e0c9aa97c07d02f554b63d8952b8f6a374aa94c36929fd52362e1948d034209f43d355278d02125aa92c71d1c89548e0538dc2a873028c44c8a8d29fa1a4ca1c55218d522a32a75c72329d5547e088813b031e16c46e6551d8886124a227c6c3005223fc227551b864e0e8c0ea823904b554661248f8aaa2f139ca4b4f679ece155aa8ac6a92809544e2208492aa2306d4631550fa842274aa84d33f0f493b363fd95090756274c42183c729fa329439480a31d995436088813b031e062c2d880a31959542e29589d2aa1316fca7e4ecd8f4e0cb43498eccaa0f020c07b55058386060c0ad8a9107de0e8c1ad8669048a202c102550390e2540616e83f8a9ff0fe46f683ab171d53f61d58f2713a637a465254fb8756274aa7cc1f31a2153de5f489d31b8153d667880c7188953ce0b8817aa9e3110426d54ef82c211242ad54ed89ce105425e412589b64fcc1634121824a000c09054b582760bdca5a54eb83aa0cb2a5dd4bb17c553a6a6a94d90385539e0ae8de4a9cb4e5c0e154e3896e4a9aa70c9152662274aa6fce1f103553761f78a9102b607c414e80bd2405536e1ae8e610ecd53660c183ef02b60d6c76594d78f2a09141d154d58786078c3908328a9a7105443684bc9e57174c79554d18222233aa67c6810f1534de0ac8d36a99b110427b8496a99702ec0ae817b2993019c04554c796f6031c5d154c58e260caaa61c1f3222953061e183a3064e07849e154bf8e4219ec3c754bd83c61c8419647d98fb22092a5dced9196552e65ff8ed916f552de63a8ed91745505ea0b8c84a96b054c98f519181b64642a59c14b0ba20fe4a56d335034d52a61b483f8a91f14049f55489810619c411b548187c206a2a3bc1b5187923fe06e88fea8ab061417b933881b30a741c0834881a70364069544b83c204dc1965445a246517c9185441818e0f847765439a90e50a64238818a8330f0c1c78391064e07349de861d0db61a4413985890341505e76c8bb8a8230dd41b48d66a81b2ee44e98d5aa8072e8c4e98cfaa79707849e653c182ee125285fc699014e42fa761d2770f3249ea136c3c304da3b0a9dfc07504094e76395832aa6c34d8434e533d82664cf4a464f8785c23aa47c3539782b637929a2c32d267b227429a53018d2218728cec3d507ae30428c8c0d50051457e1b48cd6a213027c53250f584720e8a7d6c1f306d248c27d5c39707120e7415340d381a600a27d4c2f90ded1f463e88e5a9f4b0ca4195804903d53e864ec89dd0c393e562d985b717ad3e2e25086909f0f09041e193530586254414181cf012601c4a1981e1120a4ce430782f700513df61b48a2e9ef306040e14f7587864ce49a482f90c393dae0b981b29ecf165c26b4f63857e3cec1614f55808e1262153d349054e0e8a7a8c0a518993d0e16a82db18e93cce1ea8f329e7701c42ae4f378d021b82799c3d319ad3cbe205840d09213cae06381a89e4f2f744e98db49e33343c0638c60865f3b3c1974f1584e602ac2e081a09c63103c7184f1191ae4e8c90c4f0da66a0fe2784c04727111bc6378861c9e0b01ac1004efd813209320a0c14103413bc634c8ec89ddb17440d44ee987ae06a2772c2450d21201602288049dc3052c2e881a69dbb04ec29a4ed98b6e524a768c61d1d9607ec1ac4ecf872e0a2237ec6fd28393b360ea825e9d971d143a4861c9d93029c1304ec789c601f407f4ebb9d761b62761c195064d3b0635b86bb0c393af609983c503413aee33086b70c393ace27b86e09d5b176426e4ea987860b840f18e9f84820a0a74dc4f70db13a5e220855a9d2b1ae435e861c8643061c1904c9987c2467229bc4550a6d2eb62eb8c98927b0fa45d6457d88f624f2253c57d094d3a3e2378ec69c031c8c7004e8b8c7a10aa5a2c5c9168939ee323946e9cef1424a444e738a025212737c3c5260139ae23090f49217089c48547cb83921f2a11fc1c9047d38f61da8e3c951b0f1c5464a6587722992496c06d125923de01c88f69cd311c4a0c4e5b806e457a72cc3b72819395631a81ec917f018c45f4de58bba3792296c63d0a592276026889c9c930f04a404e458b86523a720c48d280523d603c88f49c7f50a412d4e3d8b6a52b2712c5b50a5652b2702d161106a0a0209fc13f0341380617a8141065537b61d482db07f137a62d8949293a716d44e94de587e2037c0d94de39c7e38f42d04a6382de298a6efd397034d36860d4919101f9326627c8bcd89ba16242f74bad85c64d141ff4b458ac24cf25a0c72327392a460ad83ef06ad2a3638e87a094cb16dc0c84a29977a02946b64a2789f217ba4dfc9bf09b9285609a81a093a702940c849bfa7aa01cc26b496f85a603ea49fc3d3059a08ec1fc8383066a0a7249ec62528321dd4276492d890a516a296c04b0a5923f6334855c91cf121ca01459f830a061c2cf48c382ee1562441c06709b121f60398f629017007c9e047d58e96058c2ac459f839a011401440518dd61872016c00d0b3e014401680cd1bbe37a470080cf1cd501460168051046208bc77e40519e123c42016c6c51016033c0668ddf005a3c641158f3a805b033440580cf1bbe237c43e80790faa014401647d59e0a08ac79340518da2230a016c64f019a202c0678ddf0faa00b446f8051139a3b323eac7d51c49) (ReplayFast.packedGroup 6 0x27c25a84b30b060dec0a0879b1b0a4e2428a916e821b043417a815b2a962a42086d5492a0a33946a581f30306293c529952907865534aa7810d03c60784133831b29ae0e8c3c98de71db6187411886751ddd0c6e18d831d29961e22086d5052a5207ccaa783db2a0a293c52983c30bba3e1ca8281b5178a293c529952907860ba41cb810d026e512c37c94e10512027c532881310b605ec0a2815d06921cfc6c5410d85ee0e6c0da81830bba464405d81b302b205cc014832d09461c8c2e2810ca43717748c881b309ba056490d4f87864e04a40b981371f0d553e3d68d90aa9b54141e1954f03c2099c5278a532a99553ea828a4f14a654a41e181b502f22f14193832d072e1be4a708ecf00765532a70c5b707721a4c3cd94e11af955360c1817702f2480c8c882f7021e16641d154cb85f20c743c786810cea532c3ac554b86b619a4102807124055526100945f2a8f01d490155458786078409e8326aa8700ec140554181be0af2a94d5051b260f0ca94953f87ce0b941ff55318e6e1eaaa94d52918c654146c983c31ad20f74a9f83ff07d234443ea8f2b018e0b4c41088250ff6214414e837b037a54c45f5553faa0a0b946c954339036273601689cd0d2650caa60c3c30746530409b93c2aa7b01bc9cf553b817a54b635f82c2aa5354140dc8d92aa4701ac13c551b80d615727bacea90d721af474a87931ee9543e9cd83488f8301ac3e0550587ea14aaa7fc2e129fb09049ba4ea98d4e3aa29bac3f126e905062e08140847b08f4358829ea9f34c9c2ab54df85d20c9aa08d47f2336080403a855a9efb0bd4a6a881b0f2654ea554cf2b18c51f56a7c8d688a571f542958aa905b61ed472294050e3a1aa465c4aa98a5604cc3ea83c70b86068404f81b50f6a3914a02871d0e2e1c9c34986a919722ab45548c611efa3a5465c83a9013e0f64a6f8ded2822033c29d54df8d2621bc43893331086514c12f8261017a075411c8327071e0bd416182c70daa51727bec3d91a1e3df4a43948d908e2092a1ccbff1e5631d2289cd611ab630bc2d68513095a174c2c1515f82660f1ca4650cf81ee086414e4f7d9a1e3cac630426d830209b41d1452b85ba14aa766c9d329263292764c23b1d9114ae8af94e50faa14ac8af80b71d9a2f5c5c78bb9014e1ed45f48a8d0d4a1a4c5c7898d13220f64a1c836905d20be46f690b51d2a21bc43886d3219e216c42190cb0f52097c10883449d9b1f54295915f07b23b3443894ff28220f1c38e87a30b12161454686a528723df40e9838f072e0be4a4e8e950cea1e1c3348667057e1b5426b53758d7e4dd2a6ec6d30f1d534e27394d2a9b332946568c9d24f30294a76515f8faa1ed429583d905ce457c17a943924f22fa2a1cc3c70e3a2a343528fa4a4f314ac1ec87d51d9a21c4a7f889929fa206442382f5016e0b9c4e687b524f20f1c3c88d0f19724ca4a6c823b04b60fbc112951b02f23ef28afc0b722be2ee45eb8b8f06d2029c85a515f9d9a21c4a7f941122be50e41b48c849d9b1fec93c950d1d994d165ff8de918a949e61d583a9171d14ae16e87d52a4214aa7c3d191036514ae3ea8f870faa4d1493c82f50d5204441e387910a5653640c1815b15220fbc1ad81cf074619a4122910b003e01c4a4d81b30b0a1e9a295c3d90a5549e608883d9282214ae3da927917d20eac295818aa68b1f543c8934529be1f541e3934505ea0cac39387170f225412a6cc3d906ea2fa46878dc118c20eaca878f2a9f0f382412083c70f221aa41708ea9050625440e681e103860fc499c82f91f0e02cc0128e94a68b0f64a0887b517d237041d5950aa4f31ed45f480a51b811f561ec87b1155e2acc9a28181078a04cc3ea8cbb07520b6ca91952b24f20bd473783270e421c4c0ea94d91a220fb476887950c160a9aa6cc23b29ba210412d52798f6235a49a287d519760b6c09995232a562acc55783d92a520da46f6886f10ea4ccc3fc94e90e421c4c74a81b518c6174ca2981a7017a05140a5952f1ba203fc2ec84e309ba136c25082650cce18723eac2dd2a5a4d1409994bd0f620f140c08ab3155e0f6493c82f51c02536473783271b9a318c38980ab02fe174ca9d8d111e56031c41088250ff2370c3ea809f04e6033c07d84e309ce1b8c3408dae8fab06842c385852a7a13fc3ea8dd0aa7b16b443384ab00fa020c6d7868109ee1262255c0f7095603f2a9dc2f510360fb43ca8ed0a4f354b43d893451ad204cca5e83c515662abc1b4952904820b848ba92791cde0c9c39180ab1b9a49b428c9272a4f30e3c17c8e9524f20afc7b187a90cd249f2a94cd6906d20f6468894f9036a318c79580c7104a4ccc428886f053a547e1bd83f8a9d7176447a5345a9d653949a254e999761e3c3408daf2a2e370a9a2c7b129d254b46b48beb07b24d145f58cbb05b60eaca8f87fb10e254a2a99c4e301fd4d1665d83691bda21c43fd8de91b9a1c8c9a254eb8f622faca748cbb01460b6ca9683ab07b2344411d953305ea537440988412a1a37a412d94eb1b995376999884d1e56537463155338f6253a465d82db2a6554e6391813b065954ce6b494f905ce0da4918947f264649f43d49278a9d354b43d88ab3155e0f0ca7482dd0f6254cc6b455378cc21d62a74c2f529d154d639b86af0f5554ce5f583ab07b252a43d88beb0756))))) (q (q (q (ReplayFast.packedGroup 6 0x4341c8950514a6293c1c794d509560b24a94809f14ca20643fc88ed09c613dc28a80fe93ef293c52984ab0a2213dc47649af8886136a476cebb0f1914466c28d73086235f40528415215d12ae3668675047d0506a82807f03ea0b24672810d07a20e3ca9483c3187a0fcc0e1817f018e174c7958133104a208c4148d7d064e1fe43eb85b304e609d478a81411b0a0d4c0bd814502c6362c27f85830956020c6b984f70932124c34084351b2215942a3435382fe01f46d080f7095612cc25a858325c214448c141f580fe541408681f507de352c0d781b1071e54a467282d321f2553c06080c505a607cc9188a4d11da1b9404182311f9e35ca0fad50500fe33945278a53021a0f441c8838f2a520f0c61e83f30386031c7958e6f0266208441286f91afa0c9c48687f910a216cc0f182d303ea552c0bd835300de532c349879b06f61eb41518d910d5e1c4c11f890b8cea1e320fac3c300fa05dc07b835d013e1bac1438141277a1d2439541478f5a343a03fc10d07ce01fc8cd81f1121654a4101932328fe517c1008f050cbe0064007807507ce0fac0fa83d1028d07d666b8c2f018e1a1a0a3c1bd0dc202cc0a381f50d0f0b4caa941f5a98e031c16984f7189a311405280831f79051e6088ea90ba6204c99981a70296505203fc10d07d60f9c1e8952900fe335c6178f2b10421fec0de8bb90772503203fc10d07d6242c0fa8f5107ce0f441c8838f2a5206f447989f713f227ec4fe8c1117463aa43d6817f0ba60ee44098d0f26665354a2981a7018602fc0a581471a1201fc07480e501da1f2434390ad200a491401d84f70f9702cc00c945a8d0f2464127833d066e1eac13b86af0d0e08fc3e5864528151f2628387430e263ea211fd3bd1f16187203fc919049e48c4476833d066e400c3d5827700fe1a1c11f87c891e70b4c889937d2462031c06080c5135e23b4372808304623f3ca7a48eda9aa0f0c180817702f24694193832b22d648dc0f0872311da4e2491941f5821a0fac1e8952903e607d460881bd0ba605fc1278ba31d520ee4409933126662464a2981a7017e0d0419f87ab07061a1c35a87cb11e53d4605e810d12160f9c7bc81f305a6511416981f32a521eb408683eb017a242c1e8838f078606f47a89453104220943fd890d10a20a74152837b0f5248fc7ca86e5010608c491c94f70f061a0419594d1179d3e561e1806702f2532c19586930df23e543cd4f5185a607cc6308b7b1ea2019c3728083046231147e7c68124713d469ea8f5121553de605e810d07d60f44a948c1128a620843fd81bd1d532e8c1dc940292170fec086d4c1121654147e78a4f14a604347bc81fb1d5244aa7bccfcf2a0a53f45278a53021a3de4485810d298254147e782412a523d8c334865f0f5a1e346c854fda98253f408655478b2606caaa0c6690f19242ea828fcf021a53044859353149e294c7bccf791ee9242e086890b29830b84086543381be0b1a895d4330f261e5430e502380ea37927e7c10d05be557a76ac2f506ad242e12095408dcb0b4c0f9900283ff245c3cd415fa04a1e64811415381660a02086c10d2a0a55840a9805199ca293c52983c31f9e0b4c0af82f5034a30f40e180c7030204cc73794d7064e078c372807503fe01441ad46e5840a197caac832122550696aa382f5040a19a40ad835a82bf339416982030402517c32f80752256031c9018c3c82a75414ab08ce5021a054c6a5815985ea0d5c529817705a655340d281c302be05540c094c082a75414ab08ce5021a07cc1698153187a070c0638133222645ac0ac806f00ce1b948d241599daa3b5c1e1939f27aa0e8c1408141063a3614055923d0a3a48ca0a9d5052ac233940f9810d05a648c41b68d91149e294c48581530036003c0ac9563a322480a485d23f067a469439f815d1b15054e08695052ac233941698ed51dae293c52983c312160e8ca6b94c129aa04a40a9811f0c3a0c9c32d866104de1b6a485d50519ca0b4c5278a532a520be448587830cb648f43cc93bd2475242e918923912160c743c75561821a557e1e183fe9fab3f5483a80f1224d5576aac8def045a380aaadc5850b121382895cfd52256448aaaccdeb1dfe08c47895415a82a34227e7cf0500d60bd47e7554780e2551aaabcfd51f7a039c80e55558b3a1382aa9cfd5288a44ae118912aaaa3400c88980e321555536aa68efe86430c84070554d9dae08646f5554ba2263f5410c9122a9974e7c9ea8286a1f3448c87c833922254df60638f19185e07cc1b69230a1fb11042ec84d69ecf17647b3410d85ca043287dc66900e2081218dc0670116004407041a585ea2a42086d505021a30f40d2831b05ea070c1e1818102660c9c139826726f93f3e10286691f0f05dc1ad431b99ca031c6a582031e0a0804a2f865f00ea0c6c0a594111b150c6e7e790fb046243f20d2d505021a339461e80c707c2293c52995290636352c17a835906ae1cdc0a28163034a362c41385d1123e1eac3d686af1b22535476586a1048a3e2a18dd505021a30f4672831b038607cc06383e1059204cc79588251046214442f82a50dca1ea406c4515810635ca18dd50519ca043403e81f32a0a30f406383e102fe0b24a9483c3038605e46be85b32a9e174c79594bd1b422084412882909ce24343fc88511ae603dc255829d0112) (q (ReplayFast.packedGroup 6 0xee411d81d903b6204c13b884d05e20bcc11e829f0fa61acc2ff431d83720c72192cd1118ea457c34c8cfa863b40dc31f805103d6004400780e1064a00fc0229027063a22740ea8f5107761be47bc907506ee1f14102860d0c161cac12688630746166c2c6853090c716642c585308f8b014476a835902c61bac3a893cf0c1609343e288631cba0e8a431c7c521e2395c1d1437787ea0ddc102938f0e921e321bbc75b06660c041ac878306ee44d4879912f1d1e44ca1bbc37710c64d9487790f1843608647ef50efa1de445c88e8879223540de31f805103d6004400780e1007e01140ea86f904023e547a88f7920ea44b40f99115206e1b5c878515f9a222e8c63a94b701462064423825ea1d712dc875513981e23f5a896cd69282e30bc895c81322330f8c87cd3331e5543c60f9911d04623f4a83ad4c7018e318ca5c8bff07722064051823b108e096a81bd073223203c47e9502787ce0fac10080e107f63e567a895511f2a2e8c63a80a3216a08647de4f959ea255440f98f949f9f028c83a4f95985e031caa54f799a2231d4a5b881d122e396467d4f5185a60b6463a4ef58a12155a704c6932809377e334878691e71cf4338c4ff0a2717446ef426d9dea070a0d2d32b01fd05669ea800f2799053e0a791e7263640820a7c8f3043a08a48e4410d8ade15946b98d8b0882155a03fc8e311b50146028810d00fe1e44295826d029e0bd40ac81c303062a4499c81a4829f0144170807f07861aa4a0287a1021a14ac03f87291b0a1c9c38b80512a4209b40e18e09178a144c1cb831f0346352c6c8836d19ca07cc5278a530e7655247a8925122da493411f87550cce196c08a86b30a7205749219249234e19c40a74513821a14ac03f8a4f14a61e44289813702523bd60b9956284db0e3c0ac81c307de0fc413641598786170c0998159034109b635483c30f421aa4a0295210e2e1c9c6c88d4b06da33940f98391071e293c52981c3178a06c439d8f51047e35f4052826d1dea020c6b98f7589ee26ba7a8d323269a494277ad03728fe4012136c3c31e0a05e4856815984e60c9a028c10d0a56293c529805100fe1e441369455048205648af944b038638240698f750585056603f805104da1e4477a85c30d52056277ac10d048201fc3c883c31c124ce418e86a9050509b6028810d00fe0f0c1c783f11de905661e1815904da38061cb831d050505661e18285064a0682028ce01021a3aa403f83c30a56339402881591a9607cc918836d1b221c748af944b247a35f40e18bc5014a42ac9e69203246e05cc196916b04fa146c9cc8d849e2b274c052837b219d38061c7810d00fe0f0c70083ef1deb070c2e1813303420c9c13e94049d77038c80b4ea985ba0b4c6724e01872201fc1e1810d0d525484a028283050e078429580b319ca352c6c8801905a607cc1b68201246129361f483fe93ef488c1ff48f39fde0844801410d8786043416fc3e905be0ffa289c3c30746099c193410d83720432155c3c30e4e1aac3d0410d85ca01fc15583c30d520ffca02839107ce0a0c1438c2f03c202cc086801904010aae155817f00fe0f0c354889907fe50143d0839107a20f9c141828719ae078419280ab018e3cac16993cd21e220a4896851322490aae19982ab00fe080c991865f05731aa436d42ab821a01fa0f1c0a5031904360de833307861aa4a90889926ce0ffc3d085850b120e3c1c887170e4e0a0c14381cd03c202ac05993cd004a04346878d0319f60db40d7934d0e7649f489c92b101da105496084f719e106be36d86911dea1872086c33303e623ca03fc10d00fe0fa41f881c3021a01fc0d782b707da4fcc15c82ab2a0a0fa41c8838f2a520f0caa281331cde078c19348fda7e605ec467c55b00d623f20f1c1e31afa136c27b8d7322c2020caa78d73149e294c3898723047e36140fe865f082a022c814903f045a4062288c3b913a506be03f95052a5204341f483f1038635f41e1838f02660c9c73782e114a6293c0f187ad1b221c4c74a82c10e4602ac0d744ab845608bc10a9248835f0e3c73787231b0a294c0d785111ae6020c20a84ab203114461c78e6f0e260f0c099832703c61a0424a878d0cce5062255c083082a40a41a9c213200d06be1c7954500ce022c0a0c6811d6501fea82807f2a52553c03f950502823984086835307de06c40d781b51a964c8ca3f82011e0a2f142ad8019001e362c39f84db09ee35f40598d73014a020c7e64353821a0e3ca6a84ab2a0a01fc67282d302820f44a9483c3187a0fcc0e180c70ba63cac1a795450266380441288291afa0c9c6c293890ff216cc13a835302f512aea82807f2a52553ca82807f19ca0b4c0a08e61021a12ac1f781af1a96080ca3f8f050cbe156c6c5873f24fa409c11892a0895704341c794d52a0a01fc67282d3028239840f883d1072a0e4c1c89529078630f41f981c302fe031c2e98f2b28560d3caa28e6f1c02208441288290ab635f49c486f91b0a24344288d8b0b660a9414e84ff06f6160c3cd84ad0f524a220fac3b9119d05060fa950500fe3394086838f2a520f0c0a083ef1a9607ccaa781b5178a12ac13a94e10df20ca2255c10d071e5354a8283c30956512c194832b04e604ec28885158d021e3a255c10d071e53541c895050e2612ac391871307860a240f089f68957) (ReplayFast.packedGroup 6 0x204c40c884704b6075419681370252051c1948385149e294c136414785d20bd413b83db1a9504361dd810d028e06e404c83e3064a0b3c11d833505d208ec1da817d04ee20f440988211db22aa219ac0a3076a0144194832b03aa0314a86432580a232ec3d68cb8828f04341dd809900a206e419083e306ee0ba40a3823b01460ed40be805104ee204c76c94e8828f0f8c65d937328720ee441087fb1d990436688810d028d0c86194832b026e19243c7410d80a202647a88c751a220eec05b832519f60754196832902f20e3c3c783ff0da63f2a04cc099021a0c7e2958bc4863b01442958c9085e314ac672410d863a1c7404c831f064208ec16780a3076a1c9c38b8729078e05f4028852b14a6293c6c283e31bd2204c40c82f104ee211c05e80c705d2098412d8c3d0d2607547608327016e177438e8d91078e05cc0d9839107de352c39d93670e52361438e8d91149e294c2c38589021a138434890e90cce526a190c05119221ed465c431f99ca1ed4687431d813208f2178c3e304760b3c4098819109a1fe4423829d01ee083c12d426b8f62344211ec0510a56364c37c8c9119ca0b3c11d81491af9076e25888f682930edc72c93e51de103f673084da813306e404c80fd02921c9c38b87290e3a0eec02883e304760b3c3c880b7035e076c5bd94c717ae3cac05388250ff2214407b829d0432083c83b909b20de0c820edc3e304760b3c3c883b5014607fc4098819109a1fe4423826104b61a4c9b385850b1216349a481db13663134a8b8c4503b202f476084f709b9076e06381d9853a083c07b41af816e0b3c1f381af17d22ee45eb80a703b506be1f380b707c608ec167817d076a028c0ec81af03fe204c426829d21f230bc19a827683ff0ed46f48f26835f031c78c836d185d052607e87270e2e1ca438e8d03174637a4409933318220f942e981a7028a514c05e8819112e1fe445585b10146343c4fe89f90776014476080b719f606bca8b8cf109ee136c73084411daa34240a48cd6835f174c687839107ce335c0a48d09035e076e1b681d987f642d20d7c5d919f627f44fc8ec1017a0b2407681d90d264d9c2c481ae83b312f425f8415093633c427b8eac82931cf427f85650296152207ec051171e02dc0288ca518ea2ffc1f08f2b10421fec4e9837b104a21443fc80a500a231d45ff83e1018e1c9c3c88f5101ee0a7478a81f103e6083c85a9077190a426c1fd8ed500de0c82062d42904b503061139238813720740ff409983720c741dd809905ea0f9c193809b02e60bd476a90fb06b5026e37c823d01320f9c3e2809b063a0eec17a83270df21f141f180511ea205e40b98ed503e239841bb80fd1faa136c36684970291026e0288f51298e031c6318bff29720ee411d8819108e3bc46264099847a0c740288f510776031406080bd28be076c89683db06ee07cc178831f027605e441681d90132026c13580fd0bfe1b34343849701064b3447645ff81363fb426b872b0b26184c77e83a281fb138c27b80fc84d70ddc05e834904d605262ff88ec8137167404d84a1029117fe35786c9054a17fc42988271e550266265807301c202641d18e211dce03c46f3426b817a0d2447680fd09c6135c2c985c7074608e413585ff035250ec14e45ff97fe2dec7e58c4c81fb03ec07e8083193a028c5e7434989ee549a178c31d07760c9c17b82f905d2074c02880c1017a076c8968f5107b607cca2f80c5047a17fc1ff8f79204e0384012809b05e213547ca42f185d244b41ed80bd06ee40dc47681f3017a41d47f692cd01063eec34383490d0619741785075817a138c26580fb05e20d2281bc4f721fa53ca813c06f02f53fb631b86310db13e5635786cf0d9a3b0415286870c7a213c04184910ff62f3c6cd85111b5d23b66d788ed2a0d0bc60f982f109ae138c07e808325990bc62ec82f09ef302f40ed912d1ea20f6c0f9837700fa019c0bb80f701fa038427180110136022c476834905e243f4220934d0ab523b665d80a317d50bc61ed8f2b05e2208439f87fb297517fe18e83bb064e0bdc17c839703a60304062872107fe17fc0bd806f02e203842ec8025013623b43c687470aa6187435b86910daa4c92476c6d30d9a19d49804687a00a3fb4113900e8bff014405e81db225a3d441ed837700fa019c07e80e109c60044012809b01161a043c688ed0d9243f4725875886932ffc0518b7a85e30f6c795882110461fec42f94bb02960d22060c23d063a01447a883bb0182076c89682f10406080432f947f00ea3c14300817b0c1a04ec3c6872a85e307cc2ff9113222a43fc8398fd306da089c0bb911d21ee1b4c19e911f224209643c18cb881830144a63817d0d0e44b406383db18c62ffca5c82f101811a1e6888cd707be030439187ad1e31031618e80511ea20eec1c78327018a02f4a2f81db225a0fec0bc81d983e61b948e482252461031618e83bb071e0c9c09d83d1047a014406081db018a07c4101865f1e0a0fec34340c587f605e47ca40c180a23d44a63817d1ef241d489680c7018a03040ec4f798df21f160288f788bff07cc88a822521fd0dde3fa933315521fdc3fd87f526663caca5c41db99ae0f7c0ed42f384762032178c3b90476204c13b813b29bd08f602880b683b7344460894b72842514a0ecc1c503e6318c5ff89b1268a))) (q (ReplayFast.packedGroup 6 0x1f1417b8d4b07ba014485f8d7d013e293c5298c910132049405e93f511fe514c02388251ef21fe4a8b8d72824b0e5c1c781250daa3c620ffcfcb0386034c1e3809904da07fc17a8aa883ff14ac6a5805119222f14051809901a622646be80b703fe20643fc95171ae6377c6c8836d0e76434ca7387549bbf1c7428a426d80a23f2c6ef852b19222f140518a530132070c1f880d3078e1e440c1934921ee0bd4878816b293609b287bc52b1a9614ac0288ddf19222f1405180d3113235f405b81ff216a20641b687f91b22545c38e85151ae543d61958049065143c617a81fb1daa0d640d6866105811f160ca87c4a17f006400780b4a047089412f4fd58ba60f940d34729878e1ca42df87a69f9b0f94a294fcb81320fa406983c705c60ffa7bcc4f72a3923de7b5803f064d04b622988f681a7034c7bc812c9553060c1f6815b15220ab4aa3938481a72aa404c939701a53af670687991c0d2aa604c80d307da0bd47bc81c31cde14ac0c083c514a6293c0b58ed11d79111e2238496847b0f4c1fc40d39ef214ac5548f790a56364c0288c91047a026406981b5178a3b6440c8897178a16dc051807d010635cc34080df0bba1afc27b84dd1afa126424d869908261302069cf79047a034c0e1852b00a20b2404c80831ae613dc7e542c78c6a18c4196423d9ef23c5404c80d31ef214ac0288c911b260edc6a582c90d7e08f40e18bc507e2037c6f294e701463b640bb8d8b016e35f440c873f1f9a211c8f18ef104720b1a11ec0990a5601446488d931faa36148118d7d047a35cc7e5c6810d7e364c7e582f90a2a1c843c686d90d5a182c25090fd0eb1408e27b8d7d047a35ca7eac72326793f2e09983c519223f541938d7d1226075442381ae9ef3026417180d29ea311047a1c5d929f123f606f88fc9bbf0b747a848fd8d7e0b0209ed45d0581034e878812d21e214ac7a190f101a63de404c805119220f141f6818105ea05ac0998321064e3dac3568d7d008a42fa069d0f1025a43c42958d4b1e8606d461e83dd00a23244069839721ea02642e988fd027a1afc15f8f630cea377a09ec2f9072e074c09e48fda1e23c5209ec6f914a61c8474a82c3017a06a4410890d1f95034e87880d3025b14ac6c940d3a1e23c5487a90f11e86026447e90f70d7e43e41e28329039a0cac096813d0132034ca4f82c1204600a287bd0f101321c8438990f7222643e474a51138f62293a87bcf4321e202641e290f5030205ac02890f721f31ec452950f7a0ea1c4c390861d0cea1ab436d48fd813201442958d4b187a0f7447e50f5a1e23d0c04c838f07a20fc42958c3d0a56364c02880991e2a23f61e28133064239bc5278a530e263a5447e8821121a3f5247ec5d31a96514c0d380bd028a052c16088fd1b153f567378fd5192143c67a183c5149a0262877c247288d41d60e881cf057d3c9e47f8f26a06f12840a65027a4ee477412c90b49f2b4e6c1a14f6b864e0c840f54f439e8614ac0288c91178a028c04c81c307e23e54813903720ea3dac1c49374a0eb02641cb9374a0df1cfc3d54f6b830609b419585931ed540de06f8098a04f3d0c028852b1922364c5e28ed9103a245c7eac6f91f9739646be4ed185ea1c843898ed082d71e54a0f416582d605940144f959e863de6028852b1ea30b646484f4381320eec5264f278582527c0fc80289e330b0c15e86650ab93c5675e8ecc9dfb555c7ea80e301d642e2766d52b1b253af63d8954e9553553c6c94a7d83e20d5a476c63b065121b626e84db09424a8a41dca7d150200a23e2c32122aa0c9a2ffc5c31d790c86193863f065508f6053869909ce10549ec80fe83b30514a974099847a0c84295832119ca01446488099280a1a4c1bb8d7d014e51dc11d83e3018e3cac410882510861fe442881d904bd08f611e81b501310bc644a88a5097615fc28f423d80a20c8404c82f107c617fc11e87c50a5630f23e2c17f047614ac7378d9305d20edc309c31f1e550bc619082f086ef3d0c1bb8ce4847b0c8411e45ff99220dee3d88cba864306f404c431f904e0e0a18ec3290c763e920d7c0a70d32097a04cc31d01320c7a086c26122ae21242c0886d097d02660868099078e1e843528051063a2e3c3d18bd7014e02dc4c8898d035e1b2436a86d31f4a0be417a949d17720c843c38be90e760db486943218b12161433384d6835f043404c83c711320c745d18051171e0ffc1c783eb064206ba1bbc2d5059e324218ec37b06ee04341e3809911321e8434985ff06390dee1bb82f084db43d41364377821a0f1c04c88990f421a4c1bb837b0bff0ed405182cf047607fc2a4d42904c10dee1bb8099021a0f1c3d185a30b1216143d086a50d3e1a4c44c805107c60dec41081b928710dee0288ca513b227743fd889503c65364088832b09ee0be430e8ec10886135a1bbc10d1132014463a80a303fe204c40c9333108e06e404c810d078e1e8c3d0869300a231d44fe89f90b1216143528c110ba60f940d480bd06ee0ca40ea8f5104bd0dde1c782f907fe3b0436a84dc821b043418f810d17460f8c5f58051171e0edc11d82cf03722dec795882110863bc45eb410daa0a0432136c3b506520cac0ea811104d90cd605183258476096a136c0c50315051e998883a821b05f404c8051021a364c6728c91076e3b6405182cf0476) (q (ReplayFast.packedGroup 6 0x5706939901f044a4792adfc63b0d5956f680781a085ef142417b55bbab762e1c16a8b80ab770b6c1678b98ab73517c13c87e8ab6f169c2d28b4cab6b4cc471e55b382c63b52870c25504a64382ad8d161085647d431e832cab5f407410c9234a81318dca0486acab5b18c431a8328ab3f567c5a444318c6610c2ad5c5a90b4a3622ad4c73b0e7e3632ad3c5ab0b4e16945e9432f809a0cba629d5a70ad215b462955a798ae158462e55a59f7e405c079902c9c030f0c700557d876a0b5c712500f8b0a55f2255c4ab201e085c1169004a01f12ac80782132061568ead1900d04163fe2ad1c221042a474a104c2090aa956860528b6aab3f13945a94907885e005430e46178c12185c35642f785ee241a725c6011c9556760ff80b2ab3716a42d585a717b52b5656a82d72aed56662d485a716a9565e008800f01c156562748d6cab2716a42d585a517c1538ea7192bcab231fec71e558fa5de4c0c2339056a89b513426b55758c7210aa784c6391e11309eaba8c26ab1b0eac1d483ad1725562e0369589807e022a8fcc81f034d475605380a316e93fee01f94c88d0f3fec8fc91d5042208a434351f99ff608c410d8686a3ab3fc410e91ca9ff73fec8ea820d044a1a1a8ead249041e40c27fdd1f923aa08647fd5239826e04a48c8432f8786011c025832ea043408491892390462400a810d5892042086c80b5589843a086493a5571aae236342b68d82ab0f04a409b88fe8a97152c269558582ba155aac1c06f00e23b52ac0c0a5170d55ae1678ce2a4cb55ac93254ab89d6367a5a1d4ab16b615c45a1556781d203b482b5265aace31ac16c8b0085230a541489264aad70b74ab5557f85364a6aabec58909ad55eeabe82dd2af555f656b82d115b555ee1698c06aaf342ec12c91e4aaef2fd416c8adaaae755cc6c3856b1ae955d61ba83691861309e61f836d184d33ae27584e919d555ce2b8856d1add49ae1ed926aaae315a42b08d86aadf165c270556d86561bac9cec321273955ae16882d715d555a62e48544aacf0b4c1658aeeaacb434cab0d4211dc1557e00d800f028517d638885f4a793186430387308bf716fc2fd429f8ba64ccc48c884d034e1eac14f814527914b362c692cd0059555e2df84c30f45554e381942aaaa30baca3b54198c7e1cb269acd35283234fa69ac7011a6939ce2e08e72a2ff507c8bf861ca6fb4df469f554d9ce207b431d87a085ff07b400d860505fd552e010801b01c11bc699f86f10b4155261b783731b2145fe405802501c144d68b6917f0422456a881d1152206084489a554789aa1334248554585fe0e8aa97c6ab0e321e82a95c1d723b954a68d1943f0f3d549e8558fbd043a42f2a8ed1e50ef6479aa86c6f305fd541e175834787ba0d1aa82c5bf26cd47ce1d885b123e553f60be817f16f553e62df852ea803500412f54f78c6e1cca182c7230fe50c0e0be8303060a064aa7ac173034104fe2e083c9015e04faa79c44b0ab553a61089058a0df0f7c83754e1818e3682795c3e31e55537e2ed94069a6b1bfc69a54dba34650fc3d054d9878217f2a68c2eb2855531e1e08e64a9830e9c1d48c7ea9771d0c2838554a973407c8108463203552de3a187472779527e2e0814ca753199c9d4547d8d7e1b6aa3bc23b075e20f2a2ec3b30f35514e0bc81a0821b0bac0864e4f8796393aa1cc3cb074550ae1d8831521a5507e011801d01c129f61c082e914fa0a72a0cc7031b99482e1ed920aa82f0f6ca0ac2eb1019445e1d890d326ae445a37ac6f50a120bfa99cc6a90a561e821b5d3391a420dac68b5339a82a0dac99c54159b220d9c6a5540d85d60c4aa05c7b118c534a62c28d28a65f4cbc3c654038042004c05953f58df20c5a837c5cf20dd4f962208496a7b31b8c26686daa7371e442df850109a6155a75dc2eb06c63aea9ccc7fb21a54df61b18d68a6e72054869534582b6480a9a0c74b0f19444e8898aae8e1b1c3469f4e658b7e399218ac11b06294cf601d80b286d70d8c1b58d3ca6730dc46b353358e361e2298dc1d5062d4c063758752a59b1a4ca38521d8cba18722fdc71b0f3d0c1618483050bf6096a887c043243a443a181c3af06054b0699a8ee08fa70f4c6f6425184a209da181c813103209dc423811987020c0c12d4113822604643e952a3868a1eac0f886af12790af60fc82bca5430d2c15e528984824d1c911c283241b011472a51838e2248320ecc11103b1457e9998fcca17f028c85f5157807e07b287cd4211f990a961f28813266643e2150c2a506fe0a828aac74b02c6536a896c63505094486369878c866b075c19a511f82c61764a035117823651f287ec6310e6543e6a9d9452a1ef197c79d50f18e3e1e3a869c3b10b62046c0c750bf83ae42d439a91dc9dc30f747704fcb8ff6063a408c04d10213de640b885706210d1e0a585d1068e4e6c0d34a4d85c6293275dc3f926820c4a554c6310e591c363d88d208e131c2468b836f1a951c261b283691a4117fe052809a862b4d5c18a45f58e3e187204dc5b70772026c532452b850e0a0c0228e7084db008c00a80b283ff01140218326824b1c342fa870881a7431c81680e32261026685a8ebb2245014602880d3078e07fc2ff809905ea1f1204ccfcb0a56034c0ff8e4500a206d42ff83c7280a1c5c5298a4f293a1c9c04c8e95187a) (ReplayFast.packedGroup 6 0x1b5c02e86810e561d844a68efb0dae0174b2386810c6a1cac3b0921311124d941158a991cd23c9254cd64700ba3bec36b86810c6a1cac3b0822b1e7d1d862cc858b0a5e164c21a87370aaa3c0c78787611e3927d628b8dc6929b08ac798405d9df61a0436b96470c6a10d42c58599039a1cac2978a9913ea2534368805c929b1e541cf87930b260e543c885990cb6234c30e86d10d963e347d382bf12992a6621a87930b2616647818f5d11a6085476f49f58d2616642c586350e5614bc36b9647086a1e541cf87930b260e543c881cd2ce6196c469861d0d960afc4fa894d1df2085478e49f59e1e0854775494d8a2e2a6454f894d13ea1de41698ec2ace73bec2cc858b0c6a1cac29781cd1f263ed428b86770f2a1e4c30e8771153159c62cc858b0a5e164c21a85551f4e3d5c7c6876100b91cae3c987910fda218c395564b896e378a77dd6472c961b5cb38865b1df61ea47904efb8cb6197c10a87a91df559c631a95550f2a1e4c1c683950f22073430e8a7707fe1ec451d564b8d96591c36b8f1b04563cf2b23c6d12c8e10d42ce8593091e1b2c7fd84e08ec3145c3b0853d1b8d591e31a95550f2a1e4c2c58791039a1b2c70587a91c1e196c30e96470fda4f3c3c194a10e55591e3c88e0d1d7a29dc3408ab90ee237faaaac4532c9655548b09648aaab59c403385932c96167426c967100ce164c00f964b0f2a16743c981cd2aaa591c7b486352cf21872b23d6712c9601ac771821b2c8d5556b38806b2aaa118cb23821b1dd5591eb259646aaab59c4033964b2ce61b3c2c99554ace759c4033859300d6592c2ce96732cee59e632c84e0acef3c4c777967584263cd2b39d671003e1e543c981cd2c72187431a8f5308ae3e22b38c03f2ccf114c045564b88a6592cac59666acdf597c0e686412bea59b677782151e25592eb36965f2c963d4c0e686412bea3bbc10c8f34acdb592c23d8231043a3d3c0e686412bea3b6ab35d3a91f251dae3b58f24acd31b547815667839a592c6f986412bea379cb2f96659c06598e10d8deeacc3379c10b8deaac97592c237847308a6562c6ff564bacbe114cb25958b1c05597e0e68635243957d63ca8793081a57d237ec8e10dfa1a6ab2ec53d086d596e3ba8dfeacb33d6c3ba8f4ea43b1e543c9840d2439595e02282730ead59563ca859d0742164c2c58f5d1e8a594e20693a8aca3086c779564f896e4e92b26c4c91c15592e2388f88ac9359246ff8f6508b63d3ab24d6491be611947a2564988ae11c46fb5645ac8a3d3c2358f76ac8f3cc42318f28ac8b11bc23a8f48ac871df43b18f40ac8305dc755563f9e52019476d563d9dce01947b0563b8ed61da479856398f2a1e4c0e6840b0c821872313c6270a2e12c420d56378c4a188c7ad563584aa428aac4c06b2b11586631e96188e8314f43298740ac671e0c9ee52a1872e4a829fcc3c70b764fe29afc62d26bd58c619c8a06ac5f09cc44e45738a7e15ca9ddc657277549be22b926ea4f749ec28b926cac5b06ec624562ba3fa47c428b91f6ac531fec0fa5035a052145c81a5373a6e60fe2b13c20d2015577e80c8457203540ae8148457205540268048457200d3fd67f984571fe9516e22d92048b1f163c2f75033abee516a808c3bb2bbe0ffa7fed6271ffa40cc1069010ac4f589c112821923ad589e8fd820f24954d7e9af8422ac4b01ac102562391ea58863a593f293ef0ef44fb561fa0c61e64833561d915e17a2b0dc3c10f4158662dc9336ac2f07d4a1081a6ac2b0bd43f956138f662b42b08c7b7158923ee2ef88faac1f0ec40c7560d80e24e3aaf7d5ef09b5454e10182010c02454aa97c1e703d2003c300855c85730b9415c41e38b6a078aa42c5c1290936ae1d58daaaa330f2ca9750ef81ae43ba360c6c12a3124fe1ce802d0d260e2c143485390a624fa71fc3af1c7d38961da8e24a8af01dca2b560b97aa15845e9560987be3342a26c5d9289955fe81e846b20c10a46148911b229e0a4c8944291852255fc91b55d7876a06423b3c1630ecd37261c2835a9b570ed4aeb42f785ee36ac2b08da685ef159c2b58dc8825304a417b5607a03a083c91a435386a6490410a902886a708ac1a95605a03248cc10c926cac07164c26c56018c7a4e22a40c0c7290157fe77e80e901ca03b47e255fd87e60e8aafdc5930b3a1372afcc5d90aad3ede07a80f31f6d55be2c7956eabef006400780b0abeb19ac30e55f39a0e158468655f19b1215846c755e5abca4a42af7cead08a157b68f18554abd708a4107925e8497092c3485567aace579407a8fdcabd340a422c902aabcf11cc93652b5a556116c95a4f119e2239ea197c32f085908fe30e8245047d5796ab39144abc7571cae4d03d2b924182af0c60108a14d161f79344abbf0e3c1c28328abbb082c110900aab970734ae553cb87860a0c9e58286abb7170c3d3555d92520b2c4975559aaba5562adcc0712b7157662c9859d09ad575e1dc8c94abab13a42758bcaa44b02cc0f0922503fd5706ad195c0aba716ac2d38ac8aba311cc96b47298d521ca2ae7c5ab1195251e4a384e512815576aae822b045e3cd2810c26d050112ae2559020ab9b0eac0c855c7ab8e4b7c22d92f6ab97074414155c988b2412aae3c46708e64b42ae2c5a70b4a35e2ae1c7b31ae955de2d385a519ed2b56abb82dd15a9)))) (q (q (ReplayFast.packedGroup 6 0x3e0c4a68f7f0c4a55542ce8593006a4d9446c8f2d04361ddc7738e7b11a63e024a6c27512993696127865300ba017c4478f7b0c4a55547bf8da51f021a146f08e39096e378e9b080349bc3017c02e888f1ef609cc4a6c94d1e15369602f805d111e3dec21a859d0b2636924fac6252aaa16742c9863f129a3c2c13a88051efe38e425b803510fe238c4fa824f1d8a3e046d2c8d31b2f3b9c10d8f2c93eb18fc0f5803f1e5a08c46fd494d845a3cb2447c05d086a576402f805d0c6a55543ca8793071a0e543c881cd0cb218743668f0b1e5a0ffc1fb8a6114761eb43408a5a80bf194c02e95550f2a1e4c0e68da500be18d432c861d0d8a1e4444784b11115223e3668f17111e142c77982131e71017e6d2805d00be253406782751c863784709805d086a142c6cb80451bc63b5c11789f51bcd378e022805d086a087410b89f51bd5365e71382171c41253602f8da500ba10d42ce85930dc6234c4a68de11bc6595c710821d1b2e375a6f1ce57043639726f0c4350b3a164c9eb494d886a16742c98e43008a09cc3ab84d880bf3694329805d086a55542ce859300be234c4a68f971dde18a4a128034929b164c2ce843500ba369446986532aaa4de46f0887b27461d6caaa87931c2e4eec29c922d2c85017e329805f1b4a555413a894d1bc23c4cb3a8e670a163bba6f0c64b0c4a4d524a6c05d04ea36944a68e171bc6378270bceef0efa3b6a6f1c2172ce9378678985379dae086c77f405f80be039c29b494d886a16742c988d29117299c54586810f5a2a12329c05d086a222c7a9894d0ca63d5a4a6c94d1b4b10d402e95d8929b2534349888b1ea618d43ca839f0f260e340e686590c3a005c0f58da50d9a0a1a6d2c88b1ea618d42858edf100a3c0c1098f24929b0174447c4350b3a580a445c05d1e9255543258da51cbe2534445888f114223746d38f0304ea3d5ca378dc71c5e201431f96589b8f12d407384f084eb1e543c8863b04ea1ab26d3c22d1e493696337805d086a365c6f9821d1dbe142caec4d97807e27d603382ae929b017c90a48d38a16136245fc6592bb122f67c680cf1bc5218e9db95d88e833e9c0678e4c8e5704cc05b469d8d02124201ac0352c9d194e36295d88c5712c425985739d22033c70b450d8d023cba02ec65300ba5554315850d1ea6380c02c869d0ae61fb4746851902f61f3479a8f9f0432478c77745738d3a01742868f530c56380c3298435092a55542c587910b3214bc7ce85171cd2369c43d888127464e0c90985731f3e3aac8f18eef042a3c4c36a87991f2d1a7602e850d0ca61d6c2be8f9d0ef23cd2286c62b0ca610d43c985930b3214343ad87750ed215f47068fb5043a234c77c457d8c7e1caa286c64b0c56194caaa857d1be608741178edf1e061b3c36a8f591eae39ec46b93a3242614347ae91e31d4515f634e864b00ba194c21a862b092a55646f786d515321d042be8f3e8e83555431f87ed100a218c73e87411c551a76325805d0ca610d431584952aaa08c410d822d0f0255646f98de71d861a7431f87ed100a218c6ee8dd70e83146425b8d968d3b37cc21a84950b1616642978e0d0a2e24046d28de123c61e2a315c65300ba555401f862b0c7e1fb439581eb0eb61a7445e86250e8239f410d822d1cea39e436a946904e63a447498e171cf600d487548bdaaaa0174329862b0fda18fc395869d0c961d6c79288bf043608b476f8f0328d23d6473d88d72746143475191e32cba3d723a0d55500ba194c01f862b0fda18fc3958e7106021a7443c887b2746220440093f1000e485234ec75b1ea63a3428c81771d5614fc48085f1231d000629e8001056518ae329805d2aaa1a747a98f9d2c823cd43bc862b0a7e463c0bc8e8c8d3b1d0432995550c9622f42868eb11e7e086c11687811df23c748f186d528d23e9c34e8fae917b555444788dd1e7e086c11687811df23c7436a94691f4e39ec7d74741ac6e192c32995550eea1d044a6850c8e831d040bb87619d32086c75047418ca61dd4b1b864b0b32162c297805d2aaa398c3b0850d111a22f44fa85171eba1b9c3a0833d1e4927d629f8593086a16642aa87851b8d1d862c984350ca616642c5852f2c6e398c2aa877500ba55543c589f5045a1d8436a94691d1259c444788dd1cf6394a4fac593086a16642aa8f4113ea3c923b0c7611e413a2602e86530f16164c21a85990aaa1dd42c5852f0daa51a4b38869d1ca73ecc7ac89f58a7a27d234ed637007e55541c6839b1cf6486434288d911c2394c0ba832b03da079c300824f04e60a2c34e8e13096e397a729c39507360d6c72982ad1e09398e32586532aaa19a48f18e630a1a3a841168e9d28d20a2c75792191ca5398e32987750c9655544a6c88f11ba19ca45fcf251eae08b4b344653aaaa194c45f894d1e623e4c3bb8231043608b46ff8eeb1e1e19a436a946905163e347c78f111cc539be73780b6917f01747c488bf0c4a3d3a45fcea711b24d94aaa8f4f1e623e4431f87ed1d1200dc9d288bf045a3c3a45fc59d0b26162c2cc86d5117d3a9e32595551f2218fc395875b0ce522fe7c688052c95194e329805d086a55547a78f891e6258ec312821b0ce63bac46b93a3117e3a9c9e082312b1237fa761ce070daa37aa54fc75b0ebe1cac7c84a999e7208c4703494d9f12017677d96470c6a) (q (ReplayFast.packedGroup 6 0x17e02e965f1e8a18d401a95550f2a1e4c3c881cd019e1b147198f6f0966222c30e865b0f523dca002c03509c601740028df7007e0abc01a84e30b3a164c4414005839a001402f807f1c0e18ec13a95f52cc1038e10b8de680ff07ac20d8fa300fe3c5c10b812480ff07ac149841b0ae6391c0e687930f2a10347d186630c3a18fc7d380e30c4a01b401f80352aaa24241398ef303ce02dc03f8301026613cc315457383d60a4c20d8fa301c6189401a937926ca2364aaa86730c9a04960928ef2883710343ca8793039a18ec13a95f50c3a198c78d82171ded0a4e20687950f2607347ab8f590c76198c30e41eb839a07ac7ab863b04ea57d478182171dbd07ae32380352aaa1894071867311b24d949bc829310f207ac3a087ed0ae50a4e2ce85930b16166445e41ebaaaa191c01a862501c619cc46c93651cb6145c20d81790c55038e2068793039a1d6c2be80e30eea1da47d38fb50ca6199c9de40e3881a1e542ce83a10b26162c0e68f8d1f2218ec3af966a80bf001420680350f2a0e7c3c98395039a3e5c7a980cf0c7609d472195f50c3a3c4c2598eef0cc603cc7cd82bf05262c12002c40d006a55543ca8793039a001402f80e31ea63e6c331861d0c7e3e747c48627110220040bb81791d563a3479a830d27fd038e0718f5903d63b7c10d8f2483d751a46d38f0281c700d403684e301c639840f5869b92120ab4afd41eb81c600d434984e30dba049635f8e6081c7038c77b821b1e79038e01a84b10c4210343ca8793039a198c30e863f00fe3be42c587910b3214bc3958eea80ff193410d81cd0f261e5420686630c3a18fcaaa807f26ca3cc446c81250ce501feaaa841b1e62145c70b405f800a1a4c206803509c655543ca8793039a380c7058df30cc612c430e863f1c1a596c02f946f11b6228403f96631bcd01fe03c89090a1637ac6ed80ed09e1017e701864d1bce01e448486e2800b00d4aaa80051c0637cc02f8deb00fe375c9bc887f1142371c6ed96631bce0ab4730407f806a1abc27196572bf5017e01a86af0d26017a002c0e30c8e188401a86852aaa01fc31f81eb000a3d6cb2c8e7b11b2235c47088e90df6397cb2b8e2f096a1e6434d46fb8d6a0a3414d8e611dbd0016aaa807f0c7e038c32380050df62364092946e8df7555401a80050df612c4310803f073623849b28ec526f2093c7268e6f03cd1bee6cb8626800b16642c5852f006a12c420186470c421a14aaa87911f22001420d8a791b7221ec9b287c311b21beca3740058962100c32386210d0a555479887771cf623649b286fd000a51820f5c6af0d26138c36e407f81c600fc01a86af0d26138c0f5888f007e07ac1278621006a0174aaa81cd0fa25954717876b096a39ec03f8ec48fa300fc0f5824f0b2610340e6858b0f2a16741d093a90c8e188401a955509623b1447288e126b223649bc946f1ca21da454f40e3807e00d434286932aaa3d4c31484b101c63c4c3e881eb100a093c6f18e428fa318fc7ce80351ea612c42c587910b323e24297872b8a2e1e646dc40e38d5e00d402fc4e3211d00d602e805f006a038c39588d31ed11caeb2f8df7091e1b2c4fa8f6e81c700d402f805d01c63da402e8f290dae08ac78345f79e52197c10c8ee281c700d4b2f8f530bee3cd410c8eef1f12597c73082ad1cce014c0e695f50c7e3e740189555071a0e6c73488850fce02140718da51c8517de01a805f2cbe3c4c10a872b1ddd00d601a805f0bee01743e88f6f1e5208b447b47d18fa259322fbc5f711d523de3678f0691d701746f045f7806a017c26482311e7904963ba87811e7d00d602f866f11ee240caac805f11ee384c48186470bee00d4092936511d608c470bcf251e623cfc43c87ed1cf923ae02f85f711ee384c3238903006a04949b282311e4a39a479841258c8e1a14475821d0462385c76d40358bee1884aaa8def006a236433987811bfd00d66f985f70c421a4caaa9365278a00d46eb8273100a1cd431f8dff060238343c085171d7a049270bd42d1cc1384e481805d1bee37861188f289b4b09cc05b87c50e69240e2fb862100ba55543e88f451e0e3d9479487811cf623649b293c5006a21e47198e8104e61fb439a8f710602145c4814d97a6ca1dd446c8e7a93eb00fc357859d0b26532427048f780be23dc3e882c9129b19bcaac48f780ba23da2fbc05d0bee3db436a8f070da23da447bc22d1e5117de0e6965f0bee3e5c31d86d52bea3c4c777821511a71f4470145f78bee1b543e88a988bef0e7c1ca85f711a63b5c10e87d11d85234e10b822f1bce1f46242958a8e570e7c1ca85f7a6f6398202fc05d039a3d84b2f8f7b00be3dfc31d82752bea3c2c10b8ee680bf17dc7a4805d1ec2597c7bd86252aaa1a4c3958f8300be1f447c08e7b11b24d9401a8e39111f09cc36e47d180ba3d84b2f8f7b0fa23cb2395c05d1ec2597c7bd81cd0c7e57d46cb45f780ba3d84b2f8f7b071a0e6c0e6872b1c72194c7bf85f71f0618fc3f691a32bea23dc773821d1bf51f46116823104363c2c6fd94691dcd194e3ca87912b7d17de7a484b70f321be47a4858b0f2216647bb852f0a2e36e2279c6251cb61f449b285f709e5017e3ba8f7680bb017402f888f1ef625346d286531c721cae02281eb0e6a0e341cd872b0641194e02e865300be223c7bd843513ea) (ReplayFast.packedGroup 6 0x7c2058567154e1d9c2ae8a35205640241b281f3144204845024273877a2932034c06904e50ace01c935e84eb103420595c883d7102c20894f8824b102c206964903d601a413a845708ca37c409242afa0720a4e237904c84eb07ac034840b081a592413a8df5024909d60f5806908161034b248e87024907ae205840d2c9207ac1398125881e10440924273881a102c139903d2096115482b4273881a102c139846108da4b42139c40d08164b5c22d92ee83d710342058e871bf9076e2eb8e30824b17b42f585a080d301a4206840b024a40e422e903a824b11a422b904880d311c4034412385c22542090c3bb1499038e05291ce810b25640288a1c80ff0d4cb024069881a102c23b8465259d00ce6fe8dff203e017c7fc8033201a084c817405f843e40ba02ec03b1ea9013637583550eb100d69bc846b09d900ce0e7861d1016005c482402f8a624cec299400588aa50940ed4001800a0abc00080351e5a3ddc00296392aaa00bc7bd965f0cb6197c019402f800200d47968f77000a58e4aaa802f1f02198c332866100673d84b1e82b31f0900be01a80011e5a00bc1168f0a805f00d4000805d0fda3a14026800510220c0444e824f2aaa58bc0178e391efe00cc3108e7b11b2237447087ff0fca3b140908123014a001c08180851d4a05dc6fd405d800200d4796804d1eee0014b1c8811060255547c1862300be3e040348e7b045a01747bf4069806a0004aaa80052c7220441808f77009a3e0c311838d07360cac337864511b24f1438586e71f0a199c7b089011d4a05d424b916080bf198c33286611ec258f403f8f84809b00d40008f77000a58e4796876d0f023e1432d8f7a800300148b080050002038c24481ea80030014092847d00d20a4c13a80e3000a204402f87ed2c721904026955500024e220d9c7470aa90006180850f0462086c6ee8df71bce00043348e0e824b09cc02f8005102255543c890ed0e460492034c29304ea0014408804d2aaa164c1ca858b073616642458ffb2b12562c04590ed168201a497683570ec206cc6d48d55029630a2149c273000a2044aaa858b0f221664149848b21da2d04092429384ea0014b1c8641039a0a4c278965f2bea106c70144f19bee17dc7b4429384ea0014408805f0fda58e43c9838d0f220e6c14990ed273a122427895411ddd13c610c8e02852709d407180051022017c3f69639060255542878723052612247468e0300023e7c334841b84323bba149c2732aaa1e44092427581c60014b1c9555052637bc13a8f352cbe196c32f84890bee3d04b1f90ed0a1e1f32149c0e3000a58e4322804d2aaa122cac5808b21da3ca4034850f12023a8213ac0050c8207346f782931e5257d413a4293800a37bc071955500b20a4c7a087cd055f143c0554293800a58e43348275843a3b6a139c00509f645820f5c77f0ef63cd2071c0051e62038c8b041259b5a043e3d78db081c7122c2448dff04623e2202fc00501560014408838d07361fca02ec02f1e1500d6002805d09c600d48b084812bb100d602f8035000a58e433280e3021e00bc29b410f9de6086c79c40e3842e08b476d407f8dce504c9e3870a80bf0174002805f091a00d47cb802f1e2609d4271864108161e543c98f350426218c777405fa2c2001202ec05d000a19040e6805f00fe37dcb2f95f52cc2380a03fc05f00ba001403f966f1e0e08ac794407f929a017e02e8035000a19040e6802f1eda3ce4b2f95f52ca23e5a02ec035000a58e402e802f1c0e3ce454c82191f2e197c779405d886a138c3ca800508161e4c3208863006a0014b1c805d00be01fc78b8f13019e19647138e6b1e3501fe002963900ba017c071865900fd038e01a82151de63bdc0678e6b1c41017e21a84e3117e380a02ec66f024a598201ac4e3000a58e42ce85930d2601740f58273006a380c6f5805f09ae19940714035800a2274349839f071a07ac14384e3006a09d4002963910220134205859d0b260e6c2cc81cd09b21b0c033809301c239b491c8d37021d00d601a8275800a1204ac54273800a138c139963883d7138c002963903d609ceb2f88be845f1c8c3c741eb800a227417081eb09c64584b1c83950736125c11786691f0e3c12117c4e3000a1a4cb1c822f0cc21b62117c00503d658e4320840b0f260734760866c83d700148b0805d0c820734afa84812cca379a02ec4e3000a58e403e91610cee017202fc6630db901762218496806b138caec4005806a138c02e805f1cc201e434d805d2cbe0014092c07d2ab1017e002805d2cbe017cb36821d045e3b5a03fc2151ddd017e02f805d2cbe001401a955500fe3d4c018862909624e9443f88a109e20174b2f8005006a03ac0788e672cae390a03fc005043a08c476d405f800a01f402e965f006a138c24c805d2cbe001401a84e30b3a017c13a8f97043a3bcc730866b00f2242415695ee80bf017c02e965f000a07347898f17043a18ecafa8ed680bf0174b2f840d000a1e4c0e6822f042a3e5c77786530cd64ef202ec05d00be3da46f0800480bf001402e8f45006200d4aaa81cd0c6a017c7b6862909624e9443f88e3024a093c762807f1edd049602e80050c6a1e543c981cd0c92005c2fb861c800b00d4271805d2aaa073400286352cbe3d1402f8f6d0962576403fc7950f26196430e87911115))) (q (ReplayFast.packedGroup 6 0x1ecc4ca42238f6613dc539401f83b6021400f83c10372103452680330b9613dc36140c1921e030410f822304164922060c40b041a030200fc1db010a06e400f82e30b96164c4408966803f007c30a86070d5a1b6c01985930d0229da30cc6810f19184e0bf83e50c25183e12c82532529103e3d989e2881b20041e0840d003e18543078607081e186426b84db0bba29348bf4801881a007c30a860f0c0e103c30c86ad09ae136c2ee917f05c61b7a3e8c39f0fa11cae00495dd2c0d007e00f869d83b60212286d1cb23ba08547f8440ba462084493a401f803e20043db869d10c5007e35f81bd0f66200400f89610a1a00cc4a0401f804a005c05987af10fe2004206801f0372038446a840b066a2814545899b13760294063907a88172004206801f004a06e407088d50f5e172c205888128e21b14248872a9103281454589e9193226ea43fc8010f6621fc2868a8509d2258243fc94709d213ac5334805900a13a4520487985b242e240fc3bb0bf9200640084f70066207a431c7b70f66296a40fc7b7147520163db893a90031b3c365860f003e005c40083c10d7e13dc1ff83e726ee022c255480189ee1fca3fec2d903ae42623f9c0330f5e29da23ec7b708f90e6e3d9839a8fcb25fc4e48e3d14811f4600082828f9b1f640d447c387760ffa126c24d2a891dde2b08775ac3a434a3b6c14b0ce11dae37c86488ed317a43b0c89711911d7e1e586490d5254149e4469d881a102c019869d14751d0636b86868e7b1ff42f4472b80661b0a385c81f0bd11bf62d585a7130d1bee1f094e08dcf4ccca4046c39282272c53389ab193227c234dc0011209104620684110c8919261e586a90f4118ae1e5922e83eb0f541fc40bf83ae0b5c8ee40858c9207d405f8085060239149e481350c5507d605f8aad132207d43da8a52817f0214324840d081602fc38d8a95006629bc3408959092a19cc4c881f50762434c52987fb07b20dbca814673802e00942e183cd280a1aa405a94528cdb434c311c8a90a4502fe3248e4513220ec405f8623031e1fec43881f514a60f641b7899103ea294c1fc82c9132207d452986490c2a183c30380170c3200944ac82d51bda27f47d0824107961aa405982868ccb1a0473f411d823a4ad4818466390e237b2324c64914a61ec4559464983ea06f44c846238b6a2a0220dc5bf066b1aa4a3841f583ea0b2420d89fd0c4628741d880bf05ca25644ee8a81066a028c2da942683eb07d455983c1083627f43118a1d076202fc32486a928e2168c336818e8c93277420d89fd047607d455983c10c4628741d8817d07fe2a041e883e71c7a505451741f5883627f405f87ad155a198c0fa8813266619941c286488cdb204c999866587fe0fac4d98f2b12b1198e17289dd0cc6028c4ac4663883627f411d82c90b6e188c50e83b1017e064c32ac819108e075c12d441b87d2106c171864987fe0f04324441b955a106c326c3c1149919063548e9e8c470c040424401879a068211ac3c706550476af4846708e64a9208bc2eb06ce1cf41a340c38e760db40f99250817f19340de8a530c8226cc1eb803314de1044205864d290a2a540888921081a10043d88ab30b860f3431181a10b8e027c4ac8085074e045c08e836f05ba0fe44378875266624643fc88390352069c05e80c3017e031c0a287cf0bb220cc551814b02f601f407f84e30922136c33786af046a1eac32a81f68ca71cc4722464d8c9a2acc4c881110c0e186420580850602046c54a85350b261cb2326c991022218ac3298a948c831904556864d024a2a540da89910ca7046c042464d8c822ab4324c593156519060da86408c8b176cac24641932204443ad86070c32102c4ac808500a2046c54a85350e5a18ae20584110c4f16fc29846238f2206042e1933e8c430bd42fbc3e706ad17ae34086e28b27076c01985730f5e29ba2b9c40d081615ca2bec7231db915ce340857189ee124229bc4f721b913ce27a849083b713e4206840f0bae13640ed801f004a06ec7a644f181161a1a276c2230416498a244c5d50aad11f63d78a608067005c00f9667006509d62dd82218baa17ba034c25321cd00ce206840b00d200cc02f86d708fa09d4110848884eb01a4205840d0066017c303860f0dae11f413a8e872c92007c00b890509da116c10a925a89db102c10a9254891309d4019840d0816516c907447d84ea00cc206840b055f4a0c22d928c84eb00cc23884650816103402f8e8700d2592400f80170dae49fc10a822124a6246c900405fab8e119423d847125a500ce229860f0c0e00cc02f8683055d017e01984530c1e181c3418274806700cc0348607002e11f413a86d10dae2a3480f81ed00be3fe223ec033081a102c0348607002e0abc36886d7151a07b47fa902b08fa115c10f901888fb087c80d42af881a102c15781eb88ae118c81f41258e3607aa019c125006611f45568ab3081601a4276848908ae118c81f86d10d96410482187990f5241143c1904689db0494019847d155a2acc03482750da21b2cb0f90650f061ea48344489881a102c81c846f209a1b44365904f20a21e643d490530f06415223ec1250066106e3d68ab28067114c307860700661a0c13a857107371ebc55c40338f5e00cc3db8a60806701a430a860f0c0e18641cd82750dae00ca1cdc60f081a) (q (ReplayFast.packedGroup 6 0x281412882bf13290fae502825104aa0f9c3d78a2a877f1ebc4fc425184aa0fac12883e9133e26744d083e713460afe0e781cd059607cc0eb91c884a309541f4801d00460fac070817f07ce0f4412883bf038206f446f87b9057e3cac4ae87b312a90afe175882128ee0afa1dfc17f04a209541f4801d00460fac07083e7002a06f405888df077e270c49a850d12ed237e00a80230162270449889750a1b0b3c0638fce877f05fc12a83d105d60efc4108f2b12c624a4a63850d12910efe12a83e707a2237ca3b94c7077d094612a83e900460f9c1e88015004e07344de8a0113d627b449783af05d625aca6381bd13e6050c4b880b11bd2028c08d825092d70fa44ff87b3038227e246fca3313ca554450f47b994621ecc51542519026420412890828a1b0bac0bf83af047651dc13b882110263cac8698922877f09541f483eb138226744de89d512d6434c40993331e5624a215fc9df0f66276212ac255071a0ffa12ac01503a200740e9802304aa0f044c388df074509562868255077e279453382bf13bd0efe0e781cd01810afe3dc81c113b109562868a37057e073c0e680c1077e0eec537825514cf1a04396c015003a022a12ac6090c3607343968a6714ee29e412a8a73213529e634981cd14e6409a53bc1cd04b2095c8ee8a738f321dcc55a4a6794ce096412b91ec94df005401180b094cf42a412a90c08a1b0afc51b83bb140a14344f28a618f5e2762286c3bf002a008c53080b10a1929860e781cd04b2095c530450d839e073452082550a1a084c84b4a41839e07348558fbd041e426251bc1d103a628dc1d145f7839e0734ae042bf805a4d2452082be842f474c10b921e857f0eec0e781cd018224c415f8015003a073449481770116075c2fb81c1091e002449a895506ca179c8fb42bf877624c40e681cf018207447fe86c5057e24a449781d7059629867f7850d14b708648e44a538a1a405c1079230948325845204a3b839e073400490b1218e424c51d90869483185c5204a4ba13242ac10690b4948f405c7f7820d200529060e781cd23d248ec106927694770c24b184a37802a0074011818111bf02c446f4a3587d60f049a44153877a00540e881cd00460b940a94a278f6224da502ca05037e009c00a8143144716e44e54a05838228144ee8a2314ba258c0df81bb132e26dc1eb82dd144e0e9c5064a2f818e235a513c8710ff653ec5434a23940a277430480150c36008c3d88937037e25ec2eb8a27016628f42dc80a50e66290c382811b21190d1e39f834694431fec50ec871141b0dbc1fc4a0593ba287c0e087b1141127f627d8f368bef073c0e985f693eb0054011935d0169260e4b580a7130527c627d85ee93d338541848e1a93c70d941b78a2293bb16ec4e5c4f92141272651e8415146d26ee0b1939093671c6c99b49ab907a38da4cdc2d526e526563d78a189323074c0e68a312886281a320c2e10c81261e0c08791079a4d224bfc9a1018e27aa4b3c38506ad258616c81cf03a20b7416989c5137a0fa47cc495986c6541a4a8c36329a1253677e95ff1f6e3f6c077907a928f01445a3494183d640e249fc05116c924ee00c800f016523ce2b288f2924315f48b09538921f0bd419549098b5e219a2b7c5c3024e0682293c56f082a16b429349078c624da2482d3ab10d1059e28481670ab1240e2e694809203028c2a488cc91ff1104afc48f78ac213fc2f493a70a4523ae12080ad01ae511a472c1112c51238e2dd866d89ea4282311c623031d09ee2d8811b0cd909be137827b0745238619e8339247d0cee8d7833b2349237604480870051005e0498043002d236e1e58e4f2a324d9c351859e91b319849b386890c0d235e07b932b0321234e2e691f90bd1041e0238f09271218f43d34017802e041a45fc017120d08fe00b823e917b005c91c48a9802e561a447c0172aad17d600b85f482cb005c0b2488b802e34da441c017296d220600b8f2690ff005c768486d802e486a431c01710d9201600b8ec09003005cab147f3802e23fa3f2c0172321113e00b844e854f005c15347a5802e3eaa3afc0171ef91d4600b93bc8dfb005c74a46c3802e3b2a0b6c01702d91a7600b936e8ce7005ca524665802e5272312c0172935187600b93708c2b005c9e144c3802e130a303c0170f49167e00b861c8053005c0144593808212042174573808210b223ec27906b60802208c65f2a35103e02c84651d7110363008750857b1e4496683a283ff005c1f6824105ea206ca2a8187127e07fc01495830579102e1cb8389064d0e6e0eb825e83b7005c2cf88de824b1ecc3db8d7e810b021409290dd0962435a092c4b5096e4b5a042d30521ce12cc970401783b602143db801680670fbc0ad87e8802f005c092839b006628ea1cdc69d002e218c23e86730cc90496092801712fe291c2d881db010a218c23e88050b96070c2088a4b0ac217a446387fb21a61f94a908a0c824b076c042801708fa049443140358c4a00d2012c3e70fd1007e03e8da0802f007c17283bd004a0e6c0de86a9002e1d7c9128222802f0e6c00f86a9037a0b941de8607002e54840f693d08737076c04287f303b602142b9839a84471fc41ff401f83b602140de86fd003e076c04282230f662582111c01f037a103427181db010a103c20580a30446525c99594928817) (ReplayFast.packedGroup 6 0xe4e2ec839323c61e321c9c501280e58842ab40dd854e0b8417194e70d7e0ab406e83931446182400a839f0d0227aa1cfc4c7073e185c36c44c7802a073427b84f0873f1c6c3c74393854e037406b82e31446539c3c583930bea1e5430e81c287270a9c06e80d705c6288ca738392873b227402485348727278c0e142a78d7e1e2c2ec8393098e140416082a727e6277c97642a78e960fb4a0382c313460e241ce839f054d1e2e28085d90367112c0d944c781ba035c1c98a2329ce1afc2ec878b0e96131c460861d127a070a3c5c0dd01ae0e4c51194e70d7e14042ec94070aaa447c4ef887d118218744f488c11ec60e5c1c482a78492460c15385f50cf61e2a460c395073e3d8a30ec5010bb206042e089e30c3a05342698531094215540d988c0898f14049f981b31e750e4ea7386bf039e41d41608393072a0fa42638f37039a54e45028609002a27ae2178e730385131e28085d909f2131c2d085c1038527a61f481c293cb274c4668ca893c7170430e933693bf4fccaf646898dc21a24371469b80d600fc31f869a93b30beca3c4997932e45a431a81cd22ce197424386830f9208fa4eac74505fa0d6a4e7c67b21e1270e170934693830f34aed49bd82060cf40a849b78e96447a4d9c7230a2a2482307c60f217122061d38880833b0674887487f87da21fa137c00104dd0fae1ee83ea809b19a402641eb88ca07aa4d1c38f2541246e000891a844316e411049a18b7219b24cfc5bf1365059e2ed8166933b18c4b1947a587221e9244fc001113d265e31a91568fa30e343e8499580023ada4c8c0011c390a7e1f1829e86070ed418148778f225422429c87710a526361be8a7c81b30f6c06c49878bb24e6a440c3d31d751f161e287c490ff41d4440486387da21fa308c5d910c50cbeaba832e847f201411f411986f20462227c611089d260e1db8ef092ff029ca8b47a5873e1e924bbc50111fd25d616789488afb54e444e857c8c830f2c32049618f2250e241dc5610ce1190635495ca8bef0f2c320426d814a2522002c005029f0f2c0e881cd0d520a24a02826c800b005401180b50009009ea0f81cd1c5238444f4897e800b1e440a78005004e0f044b083fb26921634a3886d505c6507c6ea4027804e00140a789dd0f220b9c41d81c303060fc49a483c711e617dc3db8a3c8bef13a40e781d3039a2a4434385f70dae431a41dc14f000a073c0e68982804f00140a782c913ba073c00a801d004e0734011805113b220ec50c80a712ea25dc4c1c6870da650124bbca4f131a38f440c8847075e075c1b7825b06fe38924bac1d103a60f0415ec3fb057925c62e68c9888030ec44e94005829e05e412888f302f210040bb8791000a0f04418c3fb259a4d22002c1cf002a00740e981cd05ce4f6c2fb90ad2136084486586d30dae20c441f90cd1476431400290c28bef278c5048369140d053e0618653029e05e420f825111e5107e0e781cd149510060e981cd083d053e0618653029e170c2fb414f8186194c0a784010bef23cc520414f93ba053c0b980c30ca618240e78015039a290406085f711e604cc09a938912e2029c51e8a0f06de54aa4b8c0c3039e27644e289d51382270c1b7856d24f60cec3c189de8ca70b7416c89c4829f030c4ee81cf03a6053c54881c2829f073c4c383ed026604d40b9835d0ca6053c3c18e44829f030c93281cf039a053a329c6090c36194a479c8f313051b1e36386d5058125ae9fc8a0492c3060c3c88a349293240c06387d891bf0afc55746e783a607341e183268a1b51942f742bf8f7206ec0e786e7140a26ec13689490a1a0afc3d88a3306d2237a4a4c1cf03a2074c0e683c3064e0a2414081790da61a1a49ac2890daa0a02479c0a3014a273a470c4ff04f51b9e28687b90dce1ec40e68a052a720eac0e781d3154a2a6c2e783d90b6206ec4db88e111e624d41c283c306ae27940a281a710421feca498962926b0f6450283ab03a607341938111031e204c999891903521eac05e892f8d5e2eb2479c36914651b9e3dc850d0f6206ec1ec8a0507562a944db85cf11e60514373814b14651b9e0e69539153616c40e781d31daa4f6c1c28a01064e04440c788130dce258a479c1a7266621bc1fc82dd12c523862e781cf03a6073439b873f14660d741ac8145070a069c193882102223f2a46fc9e52afa2a1a3dcc7b50f622ad2286c7b1132d0fae0a588f2857f0f5c1e989a284ab1ebc52e42518b861002061c0c304aa0fa44b0955c8187095412880c3070a074c0e68329064e05cc15f81cf06761e0c06040c38c3609541f386110ea60afc12883e9070a074c0e6832701860faa19dc50d0f720cec8d547b986822384918450da4fa23848d743eb839e07341f589ff03e6472491f9231067a08948d2817520050fae39d836d24f9030e12a861b07ce18443a982bf07d2073c1f582cb0186277a1f5c1cf039a27fc39d836d24a2082c8ff43bf81c2136a15fc25104aa0f9c4e183e706020e1415f875b132228cc3d781c114550afe1f383e913da0b2c15f83e70c3618443a981cd23de28c40e687ad0f721d8c3d48a331c92479c36291ea857f0f9c518861b0c221d4c1f489ed0596073c15f923f0eca48da15fc3e707d227b4165838503a60734107820d064e05e480b425184a228145308251140a09541f483bf07d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23463db81bd12711ef646881bd125223942e489230f7a28fc2748409080e06d42f489a7118a24c60bf8868925306f446883f1020d249e1f8809f014e06841e489da91bf1cdc30c48d187e2100c204896515122ac427485c90b4e237c088813511a22a7246fc3f11562169c2e484e9080610242028407124e17a446288c711562254ab484bb0e6e029c4f383c9034217040da8a9d11be26e2493c3f11562169c2e484e90806101c3b4492387e216a42d98a7e91e70fc44798a930b5a29fa479c5a50b4e29ea472c7bd127121de0de887691bf05fc2d285c90806102420388670fbe21a446388a30bd2147c27586f90eba29d4a678ab6917b100c20484070b4a22f246ec761097523663d789649107399455541078f622942025c3cd0b86041c128804b0a5a4e2431c89c08ed3027c3b484ba90ef1edc52f486d8812101c2e788688fbf102420287de8a8f173c2a343f187e2070451f83f110ee28e443681bb1272269c27385d30b6a21ae2018409080e05f4052886a8a8f1024202854687e30fc43d889dd15110fc627c83f10b7242821f8c1bb07e226b444181bf1311220e2e9817f0812101c2da8869102638f44eb935d0f622a721f8c3f10b5a102420388d902fe174c43488671042204c4418fcd017a174ca7d948112e6236e35f8bac9107220c3d8896491b321dc4b489a901c6249a3efc7510fbd038e27380e29183174c43448bf885a10ac00795e0917b3afc29048b98d261be44e0488b884e528243bc88b10ee238c0dd89b8915b16ec2f7427b8e0609ea445c7b1111522a63fd9108911f161cafc45478ea222b42a3488b90ee0704445416d8946124424b804102d9222e0dd89a681c7100c20394fb0b6a038a43bc8e310ed220e2048407110616d4434881326ba38f44954883837e2492435c86b097520a60bf8409080e160c41481a690fb174c3d5487790ee1ec443e81c110da24e42d7817f0812101c2e988691026144451f487d934207045224877837e07044b2899914be05fc20484070ba621dc2c1881d29f62a2243bc5a30cd921b60df81c112f9218e90b88b890630eec9dc44ed9e2a1edc78a87af0f663652190c2f5064207343f4421789da085a416cb3f05a633a2405c7bb127d20160288b3a900301445b347f387b208ec1d489aa8fcb09041c382fb0506270c022801c8f7f52ac6e1423585ea08d23dcc24105c214aa3afc3db03e60b4c14e4751880e102443345798af615e439c85448e5b01cc47746fd8f6e31aa307d0e10c1d1bc669a8d3d1b961c146e946e7841a087c91a46c38a8214f48d9469d928e349a339c24701391996332902f041e47da332c20d04323fe2329d1d3044a491a00bd1b3237214f48db4005800a005a320c00511b9189600288d88c3b001446d41ff800a07fa30dc005243908fe002823e8c2f00143784611800a22f2304c0051151181e002888e8beb00142fa45bd800a594a0b2c00502c9167e002888a898f001444144c3800a218a20fc00510d90e7e0028610872700144024327800a200215fc0050fe50af600287e484ab00143af41d3800a21da0e8c0050ea1073e00286fc839b0014361416d800a05b20a9c0050d39030e00286728173001433240b1800a1892014c0050985009e0028606804700142cf401d800a00a200ad4370f45001600a8023003a1904061800512d60e4a011c01d002a19040618005073e24da00ac015003a054c0614015802a02c415e801d03a2073449b8653140a06fc1e19020802b008c00e8609039e00540e680c1098e02c4340842f0e5a01fc5028255027627245214023816228140e981cd064e1b9c1e282bf003a005401180b9004e107a278d237041a49ca0a9c1bd02a5131e26387b914b909564b582bc819b0dbcabe4027938a25ec0548a3c803b009c35f82e3003a02c45d6801d004e0b8c06680b109e20b844e289370d7e09544d280bd1f9a20843fd8ed9037e25ea278c02705c6007415e80b087e316f44e54255839e07441f89432819b009c00e82e30c2d009e01382e5003a03345138962819b02c412a80cd14ba27bc50281bf037625ec4d28f2b1042239437340cd8f6213c2058c2552225009e17381bd002a008c05882e707fa0fec06681cf03a6073430d9349030620b40bc8f6b11e6009a30dc015004602c406681cf11e638844c8820d1c55185e52e8255155e13c60df88de898f1ee43d68a56857b06fc15f414f8b7227c2066c01d12c6289c00e89630f5e07044aa401d8f22073c0e684c7003a16ec0a79349105a03349b3414f800a131c0a78937003a25ac4ae83750b76073c0e683d126ba27d49b3892912861b4cabe868728a6248a0a7c7911061007626381d103a60af426387911c3e4d240a7801c898f001400a81cd00460ff41e583c7079a24dc49480b11262248c1b781d7213602a44a1439f8f6e25520a7c3f1029e0b9a1c9c9370f6a2572153c3f112c100760e78015003a07340e182a7280a0e4c36984f08727073c00a81cd004654543408687016a05e412842a7800a24dc4aa87bf12b909563db825481bb1e2c2ec86bf29ce288c15382e301ba0e4c34086d70cf61b4c26e84db0d82128c22681c3073e186c45f8e72873f17d44f143938d7e0a9c06e839305c21e2c3c68743139e1e3c38d872323460e7c27b86d50d82202c2fa801509e10e7e36c86170c21) (ReplayFast.packedGroup 6 0x29923ecc7d91f9923063d68d8c8eaf017405a8757272922f6982957525ad21de175926a81f303fc14a80f890db0b943e1486b89d217a2431c2db2ad520a63db8d8e8fcb2ff41678c0e8fbf07443f247a78b860cd23a8c1f306d20b4491844078ea22d8c4ee84068ea31ec459c81c1080d1a2e71e811b05d6075c1b28f78880f2d7c3db8b3903721d44566868b16c62d7c3db8b390f662d84a638b5707821e9c57b952105ca1aa43248b1b29b20ffc37c83b1080e046c5958391102e0bac141885726351e9e57183e50ea22b340be8b5f0f6e2ce43458b63169e0f043d98b61076a02a471e881310324ccc4238fd51f9a1e9c5268b088f4f038c02d894f0476032413b82e9020a1e9c58d82eb16560544a6c880905921f1c0ee825a8f4f0f04546871d0ed31a4c19481d504c51d465af87b7037a2ce2345c7af16bd151e9cc88c6897319ec36c440983a2270a203c6a9066a50142df8acd21a62d5a1cec1e723460e72202c3c107fd100e3a58024820f19d405c40e3820e038c2d58407081210143b485cb02fa21a445184b9103a151c3458a83080638f44f083350c9216fc37c8a970a3e179c43587508ed31ecc071475181c6252c2b6895e8d171a2c3d780e28d17101443680e28a8f038c3db840501c61ecc52c4405880a038c2a381070812101c3d794a30972208440e88d9119a279c0dc82731372240c5014405880a207425cc10701c616ac0be8409080e172c2c144058a8e531c083840514f638f44eb9521142610044a54405820e038c2d584070812172c0be88691126434c2a394c708061a2c2f384050ea221ac25c8693151a24ca3a8c57914211a2e08380e30b56101c20485cb02fa21a445194a3118e100c2f4851f0df2192434589d129262512345c0e3020e38f4274892a8a8f1a2c08380e30b5605f420484070b961ebc4348a5f10261d4452487a7148a151c3b487df0e7e28923d3c1070b7e18ac51f8e3d138d1da608380e30b56101c204817d10d2228c4098403117a434c28f811114161be411a4751820e038c2d58407081205f443488130ea2041c07185ab1132267c50581112c1d1d4652290d30af2282a383c2fd1e3d1a2e3db80e28af31f24546871d017213063a38788880b038c2028a8f1426159c38e851514d1101607185610ad6285c6ef8a6a87e317ec99a86a50d3e0dc63a387430045038e07183f1080a2aac2bc8a51020e05f42018409080e1ec45588a7f0b6a21a4409889311460dc450d8a8d2a421a4c4ed80a909810dc608385b507e21a2c4ed862b0c9216fc37c837115251a2e08385b507e2100c20380a9240e130454986930bf5038e1f884051556041c2bc8a5107560f642e985cf13622a84a73895713f60b540288a1b14fe53ec07187fb14da21c422083f90ece0d8c516441f8726107a202c3f1080a15e61f8810712ae15e42da8a7e8af3101c20483f1020e05f42bc88691026014450d840114fd15e61f885d30af117961c48f8a8bc71a2c9b3436785d60d9caa945e18d561e9a2bcc1b913610dc608384030812046c292410787e20dc44c7876906e20fc408385e0880b1ed4528410787e20dc42028ab1020e0fc41b881bd131d101620288f306e20fc453f857913622a4c4c785e302fe102420388c08bc750143498e450df2100c20484071126228c2608525013e0444128457987e20dc40da898e880b0fc41b8898f037a294438383f106e252444c74371880a17941b844058ea210143d98992880b0dc42f187510812101c202899910c626242b585611302262c22085790ece25f44bc81b912d205fc1ee8867105220840a284f71f9a02f47a148638ea2531c3db897c8ea30dc443188770f6e1d4243bc37110c621dc0de87b7148a15ac51c487786e2218c43b81bd0f6e234243bc8630f5e21dc220890b8d0213dc025849091cb05cc12848d194b215b45224883889a57e2431c8630f5e524443b48638f5e218c436c7b3156d218e1b887b30b96100c20484071506169c3db85e7280a296434981b7097226d449888928ea306f42a3ca490ac229121b8c7510f5e1d442a3837110c61ecc0de8a4914be1ef452c48638f6e1d463a885468f7b030c3a3890a8ed306f4528475187e206f452887070ed20fc40de8a51079a1d423b4c3f1037a29440da89b10ba605fc2018409080e2a4c3d88ab11c8a1be447988628ea30fc43da88828e0f1ec455845e18f6a2aaa2a3c57912fa24941f8898f080a26644c284e90b4e100c20483c10b961ecc4c994c71312178428f86f90a8e1e822f0c3f10e0e263a2a3c40513320fc44c785cb130a13a42d384030812101c34986a9097225b405b8893014e38ec434440587e21ebc4c7437186e217844be8405037225a2202c3710bc225f420283f1131e17240bf85470fbe1d440a2814b0e6e20844bc83e706b60e1c2fe892505c651044b945e186e215e61f887b7131d10161b883f1131e169c4c2437187e21ef42f089570ed223cc0de81b514a226c402883d714361014437949115560dc46f6951513b510161f883cd080a22ac2bc88828ed30fc453f876907e206d44d8817f10d91da62e18403080e224c4518769124e3824260476987e2100c2048111026a148454945e18bc206f43db8a3e8bc323442e487bd09d2169c3b481350096100c20484070bd23d2c2f047698b4e100c203876904a1)) (q (ReplayFast.packedGroup 6 0x10ac31e832e8bc711047b341d38bc6074a4f9c501294d27c62d485ab179127be2d585a5178127b66b78bbd21a63462355c3cb0b0e141c3d186ab26cd0a9e12082a693d735fc0528bc693734ebc4dc41b38bb218aca8c86490b0e1c3c0d9823e93d3110427b88ff1ea20d2428480890579279e06e85d9088213dc340895729761244212839293c71ebc6c445338f5e35da014c5bf0942128c01481530a6526e64dc8b5a885310a424a45e187961c642f049e1a87a05ea4ebc3c9003a15fc4eb49db879215fc30a89d7826206824e8c36f06d22c4210ad02d248a085493849c98afe161ca7a49c7a64e157a472c16102ae15fc472495789ee11044ab497392e6315a4e2c9c51a4636543828d86938b4f8c69286ff1a3918762e187470c3926d64da8e729383161c53849b996d21c1458f49b5a676523a4d8ce55102212524d6c507269926ae04e8265094a0dc24d4c3d9134f0f8cb0449a5857a142426995f89347112c3a3855a8f0b1a9c26385590a0e074439986750f09267e28385588d471d0c351428980020a224ccc4eb2b29264e01e82509323141c37b498faade57e24c5c1631b3125b628393ee926305844b6457f815a24c225dc57f09751aae355873093131aa44e1498588821d9a4c1c24105c20a024c0c5a50b4e312a4bec36d24d525ee3d98b7c92f31ebc62049738e0a1bfc611496d82ae007245ec415117925ae3d787b316d125963d787b318c9258e30a83a292bf0bc44634957a7c205847b3494f8f6e1ebc59f4947854a037c1e0953f149a257c4b182a501be0cd42df891b1052101c4ab896b12ca253c62987b31a16251c136496b880e0a944af891b12c6255c3aa80df0c920b9435483c11c020ffc1c8828712765674100802102e225b419d896b1ab125b63d9894692d70cec66a826d185925a6169826c92cb35646968dbd06ce36ca4a7c4e9129e172c2f44963854a192406f82e50d520f04a9083ff072214aa4afc1b901bd255e3d98be4929f231c3fd840112ad246e0de80de91fb0b6465948cba1ba4a44072914481bf0a944ee80de8b3f0f2c73240df81be36ec2cf88cb03851ee61e586a90f721922465c0df17c6101c0288d391b160f644658d0929fe3794659815b05b638941b18d64919753ec3fd887100a234e41ec83a705aa28322cfc0df1b16101c0288d39054a06d462d951519660b6c2cf80df1b76101c65980a71b160b6c152940510c71a4c1cd459f87ae0e9c4218a1c89c3523479540df8f6e037a26ec91b0581037e4a781c3080e0a946bd894f1786172c27488290f6636344af8c8f119a1fec46385e91032225c42380b7014a17744318de501be1afc877817302ee167c4b18693097e232c24d82c909ba138447e84f711e9258e54685fb1a3e360c08d856b210e13dc6b848cb897a097c20981d5009d218e64788cd10260ed40be8ce310c60f8c11d88cb120209dc05e8693151a347c17593451a91257e27483cb0d521924a9095191cca1c3c68f8d8308021fec46385e90ad608fc1c98d7112bb19d474d494f8f6e253a3b0c5a70ad610542f487610979253e15285c30c56101c6bd8c8f09d2029c0da8c3b12e2338c2e685a70d7e1ecc6c694910186360c4a78893112a4ccc4638fcd0bd202f42b58f751ae115b62b68caa92af1ecc69d494fa922030ca028d830d2612f420a8d710886242a498c0af0039230605e9344905316ac2d38bd48d471aac3518022854b101c41482a511820b6465b48c1854a2304203882904e60b4c68648c1854a20a420382dd1b1d22eead48d4890c7218c45d42a5854a07043d888c110520b2415289311297175c27c86bf139627f45e686e112731cb48074931880e20a416e8938854b1ebc41482c91262101c4a5894f07d232cc0de8be3149a06e41c48ed9054a316a4a7c7af19660b3c684494b926220a420383bd0f5e0b4c5268d08928f0b4c68549318f6224c249cc2d319c522ee63982d5191d20a641481c1128e20a645d8939196e101c6e88829129e2f9c46688132666252c1f482e30372317c7e680bd0d7e0b0c4aac3891499252e65b8be7119a204c9998d0d1206252a4a7c1bd1051252e0dc8c5e927324e40e08939128f22ec2038d8f128e34340df8be70376317c6df94fb10264ccc35f8fcd017a2eb24a3c1bb18be3cac41087fb037e2f9ca7d8dbe927320a41de8a4d127125161d88190927320a445d8dd1080e34340dc8c5f037a2f9c6df826d89d209b2414c8bb1052374245dc8bb038222ec49c84070f6235ec0dd8c3b07ca174c0df8bc30a22204c99985d709f21afc0d48943817a2f3249cc7b11176101c49c8bc319c635ec0dd8511225630ea49cc1bf11771ec4203893912621ebc1398cb3037a2f8c76c881326660b8c1f48a4d071206e462d953b1f991f3e3e788ba91530a1c4548f2a8c231be428a43218786060c17a815b07de4d14a6b8611064124fea408271a8422332133c26704e20e8a49cc931037206f420387af1a1236ec5f18c5b126f44ac28849339266029c0528b8c9267328c0518bd492631ebc6c5492b814a2342089c7932719038e07181129177038c45d492981c650723e7c0e30f9d1f1e07187c6915322a441049278dc219d47b14925877a54fa2d7c5af0e0a5172491c0a704c308ec167826089f713ec2f548f3859e08ec4c148d98e261c841c948d1a65a) (q (ReplayFast.packedGroup 6 0x1f24390802284971294125404983de012402282508d9700ec4c942ff8bb2290491542dfab1a20b49f442239b5606420d9c1b3077a0b7c11141db8482076a15cc2ff1e31088e11189f8841317648cd82092bf108ae3d78b4a84470ae40d983bd037206f417283ff071e0c141c889250836088c4f389e9144e1ebc5878b2116622d545a5836503e613949229231222a0a5492686b70d9608aa4fcc1b30572106c111896a857306cc17283bd0372283c1ff81bd072227e419a86a90c925484155858527961c5c1c98957057127e6111896b13f2283e0d983bd05ca283c518c3ff07224ce2507c22312d606cc1de82e50bfa088ca0887af161e2c845ae8b31141e07cc1b28b4b0ad6491a4f4d1552821258ea8689628413466c10449cd8f2a40da49ad5b7298e5662496cad921a62aea372d1611c0a0a0a111c1b304e6088a087c7b3021d199689480eb203d0aee10193230cbe1b6a111c1b3037a0ef433285fd03720aec4f485d92822255c4968159146a088c3d986e4925b0aec2ec81b30372255c1de86650bfa50444f48a3105721ecc49686e5821e020c3724223877a1aa4111492d82ee263c1ff958b125a0e4449a42b9866a192415c955b0c622732524c161110529163d78d128dcb1ebc68986e51ad528c637086df09b618bc22089cd88961a0a4d6ca310ab5133625b82b2872b24c447f42bb872a06cc1de84cd09aa19940dc9597057628d403393b327aa532c31d86c509224e240bb8976857706cc1ca86650372565c26a84cd077a0aec24b95130d8a19f49c494cb02c225da15dc1b313d20e5433281b9057619643418a3f037a056215dc1b3072a19941de85fd057612aa1cac9ad0cb219944e689e903660ef42ec83ff037a0e441ca86cb0d8a27dc1438635008a0e4c05985070946168446a8682935b06cc1de86650bfa176433289e903661aec5228a49099205dc2ad89ad0aad29261de86e303a2141c1ff817707223d0c7a888832b16550c0454a45a822199425547df877a0ffa0fcc17302ee013c49841db83f21f7c0ed83a2946707ec51947df85fa07ec3ef4a438e063162520c7910b7e0532313c5010c4d28fe317912c947b03a48a44a3b8c0a4d4251cd13124e203a48164a37a52641640749146946b06e418d4a338e9e0d72518c5070ea528b60bd888302a509161cb824506b61d340114a1d889201ea46ac44111a927662bf819502d305a44ec49e983660ef416f89e8842f085c8f2923704224a5a4f4c1b3077a19942fe8a2d282219d433d83ff07220e3c4f481b90bb227e411f87430a0e26442ac852b02ee1b44513894d241a2872516c1b30cca1e343c7936d098e1d1c4fb863f047d281e91182868fdb1e3c25580c1011239c2115c9eb018101fe03f8a070a2e146411587ed24f6409410c923c940f407c9398219246d08ae7f39175043245aa10ac2152b5e08ac5034a2b944a1e3a37ac3a30dea54342ac4a2782b2565c98846a38f421a8c3c44a258922285c24b4a1f86e217d43c449eb8f1a27ac3c74a1d8ca6179c502c009140a40b41079244940b0894b13466585ca06ca329ca050cca194a50dca1b143a281450f820d200e145c8094a1f9ffe145c7f94a1d844a08648ec91d30a2e473250dd62b1436199410790349437493c92385172481286650c8a1b140a28741068fe50a32401a50ecff30a323f8a50dc2250432474c8cc91cc9433286450d8665041e40a428c8fe89437491c50d916c943328648ad46458b36191250dc519248128668fb851923e1285e0209600942700245098227041a497a509d2bb04224912508c59b0de914be769852e941f176434084f708821b8437194bb0d760742506c7af1829282e3d78c488e171734385890294131ebc67a4a078426402a502c665201927ae31f837093d306f40d949a7a7aa257e03788bd889a156a31dc2870c760a02376c6ed21f91bd62cc86f507451e1600e857f013916a62d485a719fd191628386f529ae008a147c3712a1a535a0d9c5df051e4e8414781b3129d0a3e322878511320a3c3db862b0556192438b8393047e112c80784f72ae604942d186f90d525014ae187b309d227ac6c384150b96257c2f446458f6e1e1431585bf0b0e1aa4a02828f0bbe049427488bd088219140e148bd8f66348c5e38d871aea172c3ba482d87660ec45e44785851e177c276428f83660a3a3bac5ab0ad61dd2147c9f90bb21edc14789ff140620b43d78c411792100440993331f9a3f5448180bd028a33a412082e10d7e03741618785070a4d1c141920d0db520b614789a70f6e0a3c3d78c410792172c4ff85a709d2362441682e10d7e27a434092891aee1a4c368856b117927a636d84c70f1920b66748f2b266623142f4856b1aee11041a4807d105a1bea4d3c13f13ce26d2488c91128b90a3e3db89ff09d227e43db81b513d21404a538a0329fe1ebc2e589a71b022f246748d4f080202940be83b105d6204c40c827712321fe49f687370f560a6414780fa93d32804501959b0f5e172c4f18bc921a61fec46385e902ba15ac4f4853294071ebc6924a0189d227fe3d78d8089bb11ec237903a8247073c09141e18bbe539c0e1412385c209041e1812305064f2c36d893b03c213724fdc6e10dbe19d40e849f9a97e1f244fc8747047d27e63c4878d0e4227d633a823e8c7b199c32d8496865f) (ReplayFast.packedGroup 6 0x1acc03183790dd2105a019c73700662a920ecc5cb1b5216ac2ef84ed15220f1c44c88cd059e0bb409287fb0d2613a446387a126ce289cae785e90e2e0e4c05e957309ee34a209dc1b90f6e36a42d585cb07c61ebc18281b30642548409d80df1a9e253c4f1873f0ac227fc05284e90bd2231446388c9123222ac3fd87f920de2d140f181d901f10c160be830515de253c1da823b0e3a22645468b350a2a2cdc34980a91666139420a84bd1126226c13b884b0ed10c1618280df064e1c7444c8a8d0a2a1a4c20f89011919107e4cc856114ae231c3fd8895119a322c93c8c88864f36ac551823b119a028c16788190ff6211c463825b03aa54e44f185611402295a182c12902ba1f242bc89a31b562a8ca5f80230476233405182cf0726206417688470d26096c7c581d50722102c09b832682770f0c09d94b50e460c14a5e944b12420e3c17c84f7083d36a60dc8da9036a27e26d4c1b5158a2a1438e8899151a14545df8bc12a422ef4ad895d5170e02dcadd8415014e42dc36a90d49b4f15842b38d6e9b4b1ce439f8b2e92030b3c17646b189d617a2177c623150d0bb611d8900852b1c8c18296150f121e3c17c86750eb103262e983e104760ebc71e88132666246413b8fd51f9a0ba417782ed028a0d6c39b87ab0d661ac414a80c89b4350fc8d086da9b2f467c255421d843a43fa6c7c2eb03e63b840a58f949b1b02f44c64d559aaa3ffc914821d23b135966b28d729a6f137469b4d658f6236ba6acc013001e05c26aacd55042208a48094d55a4d2083c8364d499a923554113820d24cd3556913821b23ad352696491fb0422492a26ecd4909ba2d826a4c46908ea11dc81f4d3ba0b2563c23190489a6f55fc82b4d3583ae2ffa696cbff03ae308253bc63729161ab24b3d1fd249e084496547cf8cc2008a34bc5bf0c550bee0a5873f169d077627f85650a8904ae1c3896681970bec095931e819308ec1d78a77018a3f3434b81dd019603243e74d0d97d21ed45e24d09876a29da41ec83d10ba25f2311c5b105ea14ec19481110df2188a680c14b2a1e3b8218cc7030236434c9ab831899fb50ec9ef4ce387ea55241ba8d3c80930f342e1941b009133563da8d3c997b52644784cb787b255f23b4c2e907020f1c3b487a094430f6406643a18bf60e8499a44c187961302351c3ab14410c561d891f30e060c52260c4c10d4509ee39b81450ce1072e27f856504f507260e481cb04ed281e33a81d1140d32ce7b18e4b194719d436d4c99a842520262fc23b060d316e16e94a8956f2adc7704c4b90de30b2353c67b0d4e1b8a616c3d505a252a24fdc39313f530a60a5961689b3174c26c466387360dbc4218662868f0bac1a34a219442434a607c73f12b11f7e17287de97cf13dc0044be59e56523447940c58152031471e4bd98b6a02a41818e248fe70b341b182eb0fe52f362da95cc96c713d4a894b61a5b24c0c23890589283578c02f894096bf49b493884b321692d5e05280bd11a12d3e2b1867096832d4c6db8ca71bd22f6259ccca929262d52595c7af18a12c6e3d78bda96131ecc6274af789d21c2a192c2cb064921fe35f887e863b0f1c38e8a8d05ea0c72571c443144929fe3d78a7e959b1ebc6c74ab98f66363255bc827123e41ba55ac7b31a8116f62de84d695673b846414ab1959638f457a416585ea0fbc0c1896104860f0ca6b8164955f0e041884119823251da556caef1c7a2b1211ac71d04692aae6398e3d17411fa65558d0c82cb1c74a6a90f5039a05943f44aab9a02531c6854aa78d5e34a2552d5a90e7235321d0c6a50d3e073212ac78d06b60d6433a93be83ff09541d081fe95471edc3d78c9495431e2c2fa4a9f8a0e3c7a54ec2d907352a6e3db8ada95331ebc5744a978f662b9a54ac7b318012a4e27b84d895231edc3d98c92951f1ebc3d98cbc95171edc5774a898f5e2c82543c7af1661297e3d98afa8d7b1af452f41db8002076a4bcc7b712f12a163d78bc895071ecc62b4a8183ae300209ec6bf027929fe3d98bec94fb1ebc5694a7b9c7a1394b0e4a798f6633f2522c7b3148923563d98bd88c4b1ecc653455f88820f840d481a7017a051426d88d50c4a157a53bce3d01521522183c3b70d3238f405488131032026c13b8847060d098e40c809b108e1be413181d5202129d60be880d292529ce27284e915e129c627284e9169529be272877494db0f8caa84a6b89ee2352534d59b298e569a104c5870411299e05395a094c3466c4c747c387821c7454695210f860e3c18e4a5f8cee1b82445c88b014a029c5c0488b9d062afa3c2c5bf111505b627b816c8c2b18543c246ab8a021aaa443c037110d23de2e488f694bb0604a4f483187ce20c2416c3a7105926261e589888f7354843dc49478366251a383c7450e0d241e3c1890690a70ea4429456f879a15ba47bc5a511ed29662eb8bcc92030ed448041ff878607fa52bc5ab0bd129463948baa949f1aec3a3844b2899271e0d98af289b30f9426c455f8bb2271a26cc4410bb24ccc48c81a9034e02f40a294f1264e1abca98855e82db176c220868109b205b47a840b1878e02c43d14a4b8f5e353a20cc5ab0b4e2e72147c74b051d105e20c84170f9d28d63d78ce885e70bac1794a27878e1c9c3d04a0f872634a24fcc7b3178d279e27b94f0932731ac0538cde894b)))) (q (q (ReplayFast.packedGroup 6 0x2e02542c7a50d211da631080250ed23e92533d52503851f0e546871d0f1e1b4c3e147a38f46564a138c2712881243eac88b268eaf1a0435f85d909ee11043ab95bc8163170ca02869f016105ae09983c503020bd41f6816b121d1e8e0de95aa8f0f32342b08c8e8adb299c2b68a84820f0f1c38e87a30b0e1e843c38fa9020d2ac61e38a4c955b2acc647498b8e96262a542ccb514cf15842b48cae8fd715a43f54a6194ce47545fc4a35a7e6157432f84968a674fcc299855c8c3f56b434143238646187a4f1c45b0a3d26b65588b4c92832ab459a493f8f6e278a478c4eb052508be340822e919f16944694549876a1524aeb48bba7e6233a299c6690ab512763db85328527127452b41eb8f6e2a1202fd5e31282017c0f582928ccb118497b44c3aace1994af2416b82d6130a414d1bf0a864bba3f2c9ad0aad1da633488f08eb3181430087588afb1ebc61942ed928e100c45d82fb00660a940de8899080e20a42e582ed2902208499987fb118a15f44668cab0d621ecc64d8ddf196915f65c6897117a90bb65fe8b790fca0bb43d98693151a3172201c8bb146a00cc17d8ab503661da40de893f0f9215f4a5f840314c22ae63d78afc94c306cc2d384e90e161ebc65885d9072615ac4ab8c9e88072ad43b481b3127e52fc3e480b707c217340bf823b12e229f40548e3d076a204c99981a9034e02f40a28403150e09dc19b833f072629848564aab902638f453e476983662ad40de88990af21ecc555876912d22bea3b4c57903664ca41f085cd02fe169c11d89711c7a0ed440988190ff609dc2ec8847118e1da439387170726255cacf8b430bd12aae5558ad0956b169c0d98ab512ca1f240de857d297e172c3d78b7f18062ba462c8e3d0bb20e4c3fd8957118e1ac46244ab58366169c0de88990af2172c3d98ae718022df462b82cf05da38f434987fb0bb2586c51388c70e2e0e4c3588957188d2aae4b88b90946b28d42e688bb05f606cc55581bd2b361ebc5aa8bdb2902508459c4aab836617340de88990af21ecc5a08c9916a524fe2e68a7f151e24fc4b54aa78f661ebc6b54a938f5e1ecc6e74a3580662c242bc8b2a917700cc45d8a930f6e30ec6bd85cd159a0f1c38e95212a4a22643d08515191e2f0c6c18693146a35c2549c7b7157222ee17d803311762a4c2bc89790366253c4b88aa295271edc2bc89fe9243110427b849302ee3d4245dc8bb05f604940d98a9112e23c0245dc7b7006622be3d98c3e912b08ec16594348fd3024c00e42fb80660bec60285cd0fd21edc660889519922bfc4578cc50b4e13a42f48561198e531c3d78cce915f0bec3db8cc115fe22546648033180a231446393330ff63b8465f8925037a319c4668b94912b1fa417d87b7198200cc60285cd0f5e0f9466794c70f7a331cabb8cc5172a2bfc0d9888b18ce575c40987fb2666231c0d381a90d62051405e8cc310cf13dc7a847e985f61ecc66642fb90ce00cc45783bb05f65484492886d0366251c1e882950f5e305466d95f31a0e1db639f876c85f71ebc17d46b18ad61ac218ec0bd154d0bee1dd8a9305f616ac18e8c79161e524c40993331faa05143f48d07052a25dc49047e9961e16aca4987fb118e17342878cff09d2295c2b595f3297e28243e485d90726255a18ec2fb037a1d6c546871d298e15e418e86930a2a0f9445d89ef0fd233b42b388949177173445d889515d62c1451a8b02912b16ac2e68ceb11a6295c46387fb119a22540a58c68917715842b58cee85f706f45d395250e3a15e418e88bb0a2a2e845cb83e505f62e6a549cc1517de5494546871d298e172c5b68693181a302c05487610a2a302252ac3dd0296234a4f7cb0f298e2c1a45dcba7298e2e7a457c7af10ce22bca9088ba915f22bc44c88ba915f219c01989ef115e22ec2e6871d151a1a4c28a86fd0f6e33845cc8cdf19ba28d6054876189ca1d82500c7b7160127be433952511771edc67448af8f6e301a433c033112622bc52285cd037a219c44c87b3161a34142b0856b1a16251c679849f1526204a433c1bd0b9a0eec44c886714f21ecc58684e90bd2231446393330ff6127ca9f89471dc23362457c7b3182522565558cf891271ecc3db8ce690cf16ac2d28b9e8e5312b4433472382c61d3c1ae866b0ab51ace3db8a34883f548418e403380661edc20f81b91981107e0dc841f0d661ebca908ce88d67107c5808cdf18d6264c0da8b990f5e38f467488190e3a2a3444c88970d26338428a94ed19b9127e5d288cd18ed127645788cc883f1ecc673403380661edc24e8033083e1edc0d981b91406347c1bc85cb0d52167c32495152a3227bc68e8d1b0df21c3c5d4856109fe13a452b88c7114a147c20a823f0726257468c441f80661edc20f849d83722c4a20fc0330f6e06d40dc8c7b17520b3c46682ed0ff61a4c1bc8a03118e17ec2e58d1d083e347c2b08a5709d2346a20fc5cb119a1fec46385ab1a3613a4ae785e9017a15ac0b68d18882f02940518c7c86f31ecc69143278f5e2ad2190c0c111f212aa182c7af1a5507663d78bb282771ebc6404115954a22ea019c7b7027606e47808da90b5605f42ef85cb07c607640d98947006613b43d986490e52295437c81251b0e55c427484ff14ae23dc46288c7022a246445588690ff622943d58b452ad2127c24e89d30a3e) (q (ReplayFast.packedGroup 6 0x2e54654452fab360ebc11d852f1866298432a94928a5f09c44b88b1a8a43259448188210ff6148454788cd037a29fa290c3bd05ca251c2fe8c09154d13963d78c78852f1ebc5d3422b8b9213ac2b385e883930a5c65540cb839206d406581c9037228042ef93a12ba658440be83b104560664869811b1026205c3fd88a7118e1edc2e58b35094e037c4a39155151603f411d920a894f158427f8520845758441d8817d0bbe4e842cf83a1151603f411d87b72416204c4a041c98196177c0e493a11536280411580c32a2a18043058675151608ec17980fd094e1ef406f44a7875e0f9418f42f3839a1e3212bc7b7166a1d84599422b83924e4a0f7d6112ba605fc0f7819921a6046c2b084ff0eee205c40e88a70f6e160c2538b3483df177c9d0859f074203f499a8ee10e6e20844ac87fb128107260de80cb0392531c2e5830103de2b5c55d8adf15c20f8c4968a6f102608ac56e41ef8392172c065879703de2c1455f89ef07ca434c5378813160608ae48c86190a2a1cdc37c87ab11da1abc4ab840683df05fc0e489350196531c1e085cb07c208ac203894722aa07bc5648acb15862af45368821118e069c0d48145017a095c2f4856b158e13dc2af425789c613947a88ac683df0f840bf83b104ae0bcc8698a6f102614bc905823b03de2bc2297c1ef16490bce5948af505e626b212bc3b1138e2c9c4068b4c84570f8406581c9298e172c11582570a5e2b2c41d8ac28a5f531c5c58a6f2aca14c4592425795922c9cab28b4c8457172c0e480cb298e14e40bf893507820c0449294d9016e0b24a6d822b0a5e2b2c55e856104ae075c2f484e309ca2b1c30c868114561d243a290a31cc202e425a8d488a5f24941f389350a5e2bd43bb8a730a63326c28a452f82fe08ec06481c5018908ae5798ac9169a0ebc11d81d70ac2238486986f91032586c423936a839306f40e441ef89ee13620e4d5d3019614bc54b81c9128e05fc0f787b315a22cbc5208afb0762251411d9416839306f41e0822b03921ecc5688b5b2aca2cba0e4c3e70bfa0b940e4422b883608aa297c7b3161908ae1f081ef0f662bec597823b075e0c7a0f7c3e7039305fc3d98b5312b62b440648afa83331edc59b40fd8f6e2c8a065cccb1992330c54c83e10b9629f4ae980cb054a251c663933310b6069c0d48145017a06640e480fd198a15ac433822a839303f42f48547198906662718f51027103f64b59155150e17646618cd9280d032e4a7896b0602032c2f385610ace331411586190d0213dc4e7936d07261b84172839d142643ec07e40cb99862a6466685391986253c4b595d314fa2a641f085cb124a02dc0e485e9198e4ccc0d381a9028a02f409c86190a2a032c37c88ed198904e63d787be8197032c4b5894f07ce2754271892507620c044e781cd0726066426d8d290a62044409c960f03de207448b868d279e14ba346c4e309b625ac3c786d90df21a4c346879b1cc2511c3df86410d0d14c60bd85930a6107264a783e714fa0ec41f0817f118a1ebc0e48b5501922bf266cc737190133366048a86999706e44a74cc9837a253a663c7af16aa2aac57e4cc58f5e2d72661c7af161d28562e08a14997f15841494cb59206031c1f08cfc8af70f740a5857a971b4cb44a24a75847629d25c5cb0718122ca23bbc5c90eed0c7e0bf831e8af7144c2bd88d292eb569c38585612c1625c45c54933926625d45c64cb18762274c1388cafa1a63282655c2eb07ba340224fc7fb093d326e37c88ec992f0ab43434c8f85c24d4a643c3a706de5402640c36510ed07d61d3836f03e908f61d3823c98631ecc6184c6b8f5e300a634c7af190d319e04f876098bb24c4a3d801c98972e1c646877519111a2e1d7868a988f434c4a28cab015236ca406c2eb047620348694bbb96fe30245dd4b4f82962d3a513c70511db15844704727870e37221e3c2f5078e289c39388ec98130d946044c238f66308a540c7b3150120ee0a5873f107530ee11d80c498671ebc5bf4c138f5e2eea606c7af184930261f08d8e980b075c5b54a7b8b5629ea501c7b31b0d22463db8a028a43148444885e897873b849998c4a955f1ed46324a518b4e566c52895a6910b14241ca46798cf22aba358c1d7110916962d286b0974b0fb47fb40c5876a0312552c3f52a91225629c8aa483a716440e9426787b62252000c00104cd100e29c8402854f060c1534a9f8e862a7a5d0c2fb19950bb618082ec973f0f240d085c101560a0215cc397057126960c189a492af17644ab4b9b87964ce20e9c58903a509161c882449217524448540158f2600525cacb9308023202539ca7315e613ac64b4b438b56169c5c4460f8c1e00225a0d1a10f1d095e1d78407157e2b2427f81d704b901a6034957904ae58d2034d22100d24a62580d25504364b7a57fcb790ac22dda038c0711469097611d88c5118e21a4421825d095e0c92557c7470f1929c61d781d702a92926557825a816b02d404b82fe910b0b641b9948882ab0d94a0640cb82aa032a18fc2eb063e3b82071c0e3110900a65248028817f0dbc05f47bf8bbe29c43df8b54884f022421385352346013a520d38b1bb100a6280802914811c7e09a85c127d614c438f9448860708ec1814aeba3824c2c29f92f495cf336ca638cd0959b2eeca638bb4956b075c1924ab383ae) (ReplayFast.packedGroup 6 0x31220d4c7af0f66032c1718a8f2652371408784e909ee21e20b6c0cb05c60fa44b58cc7149a4ccc1c481b915323f347ea8ee1017a051454382c313aa273c0e740fb89c63cdc09c40cb835203ec4a380cb11261acca8a859f0c921be43db8b9911da3382065c7b701f6251c2e481b30352032c0b686490d5218ac37c94050b4616fc14c95190e1e10642b084ff11da2efc43588c7114a147c20a823f072625745de4419978235e420087fb118e08ac6b783930d023a6a14cc7b32ae22f1c4708a0282db03ec0d981a901960a643d784192b5657c44ff84e90e1605b220cc3c9036a28544ff8979013e13a41b1c2d312910a660d480fb128e032c0f5882d02fa27fc2748401014a204c40c93330ff2240c4bc87af12de246405e93451a9e482c14c906e81f71edc07d423d86c608f21c5c5c9197d03ee0d480fb0d66106406585cb071652447229405018633844c98cdf0e321a4c34f867509d21d8466e867905e6037c66885610e7e15ec0da8c068717032c0d480fb0dfa2e642e586b30832337c274829307163384537856119ba037c24dc68109ee1104515438b89d216aca4987fb118e206444b881312324ccc05187970bf616fc73283f107422b9c99a86930d4a1a7c1c580df097e41bc770822b09361abc6038cdd0bba13dc2de40fb8f6e06a424f8aa301f61064a4880c30196160464687870ad619e46444581991613a4ae2870b036a2fd224fc7b7093d151e221890a893f032c07d84190352127ca488e45280a030c349869f0cea151c0da85cb0cea30dc61c80a70ec230d427b8ae28a8f391438c817f120625c44108a6d05e6351224fc0fb0352032c3d78d8112e205b60da8978821b23dc06f40fb8f6e10640d480cb01f62a8c5c38c8b24ca16ac2e584e90802204c48c80a5076205f41f1826d171a2fd405e93451906482c14c87ab20de1cdc06f933502da32345378c8881f70f8c2e587b70f5e10640d480cb075e0b3c11d849f03d602dc5df84e90b4e029c4b88b73021a2f042a38bb501f6482c2c08e3509ee2ef420a88dd0b4903ee3fa88c501f616942f480bd177a15840b680de8a8f45549a280df017a151a086c3af0bf60e8456686930219127e11d80cb059e0ebc24f456987de056c2afcd8d2689151e2b0873c893f16aca4980a30ca910660d4889303522a440658419024a25c43d987b7036a30fa20cc0cb03522a4414b80a304760b3c1d785ab2926204c999890302fa04942748b8d017a1ecc3db920b187e4d146a642978f6e27e20d4c301052e06a412ec2e50fbe0e445cd41a9837a127c14b81b9298e097420c80b70782032c18094db035213a4445854715662db45c082d90ffa426c29780090b960f943e683651f721b3c36a86d7017a2e5ca38878d09ee45541af955a8a8f13a420088132666151c6388bef0b963f547e68a6f0eee051405e8c6d10ce31ca2a3c7fd080220643fc84e9059203fc298c1d70a5d06a620c8c6f173a33dc60580a30b960f944a281d70ffa046c4099081266605e40d48fb901d614ba24fc25d0a6229e444580cb09d202dc14b83c10602536c16c81d70ffa002429786d701fe429484d87f70efa127a298c7b318ed14be004909b0dae08c4852425d852e0f04180825d0a430b94518425d837a02dc2908a69052e0f0418094db019606e412e852f14c214c46028b7106ca426a298c2d30762251440988190ff2211c29884e910b603fc2a38bf30106320446f8bf68a8f08ec0eb80c48a5f09742908297298e032c48180c710421fec29785470ad225c45c282d303e60d94a2245478802151a297c0cb120620842e6825d0a420a5ca6383c10602536c164852f13d2157c2b484e90df601f43a08a048ad305fc5c48a6d176d157e48188210ff609b42a3c8cd195d09762908297037202dc53494c707820c04a6d80cb29b2455416485cb0a5e29842a38b7516d630145bc8aff16ee13a41d78e1909fe09742f445478762251440c87fb108e231c29884e90bd2151c2b08ab517f9151e55a8bfa8a632ad45fc452f94d214bc29884e912ea24ca298c9032666231441187d717122f4c5ea960b196a169427f89750f522f2cab484e30d02145421a8a248a5f240c41087fb1962311a290c1bd016e0a5c1e0830129b6032c298852f037214845308a8105a64262297c0cb052e0f0418094db0a6214840dc852e8a43240c290882311aa217c27485a712e21c2c5c28b910eca3202297c2c90a5d14c62fe81b9059214bc29088d512e21ecc5c84521920620843fd85ab128a1ecc52044e589ca14842d388d48a5f02dc5308a8121360dcc5be8c4f18763002290c4e511aa13a44b8870b0ad22e42272c27104da189214bc1bd0a4206e45068297128e24942988365068d0a5e2908297148a16a40658301016e13940eb9493014614bc40b82a510ae45542988a7106ca1be45a0909a8a631ebc66d452f8a4213940eb80cb05b216a452283012926028c40c88170ff61fe44238857118e08ac50486810a2a1be48d18e3f214a428c11885e701fd14860dc80cb0a420b944a38925037a14bc2be82d303e60d94918820128be3c1449d80988a5f240c41087fb0f5e2eec2008c091abd14860de80cb0a620b3c29782a5016e14848aa89e90a8e15f453081f306ca42b22a3c17f120625c441087af14da357a298cc6b0602240c41087fb0f5e))) (q (ReplayFast.packedGroup 6 0x293417d83f508060a543d185fd059209b448188210ff61ebc59c40d983fa0764065813b0776293417d89031046217c4128851018e0bb454782e5103e2a9c0a582d303e61cfc06c41fd83b2032c09d83bb149a0bec481882510a2031c1f0840305da0b3c11d8271053a07c40de8a7f052a07f42b0827b0ebe304a13dc3e70c4209ec45a41d982760eec065896b02420bb4201803305f60a5454c83e1198a15840ec8ab9124a1db454341d9827625ac09081bd14fa0ed4065803315320bec11d82ed0776100c14a8cc509fe158416587af16aa2aac062933303aa3b84177413b827606e40658c0c8277032c1938299089e04ec49282e5128e09cc0de82fb03b2240c2d59333118a08ac18286190d0251fc3f6444f8196113c0de81d8889f0a6406588cd10264ccc48182fb05c629341c483958d7e484405e8fcc8533032c544421792064ccc46285cd0e16295c5288b4283c314e42ef87ea821f075c54e825b0d260e049fa961a821b273c50f40cb842e043c06582990f7207841ca8e45280a1be434984d90b961edc5399491191632346448c6702190e56065810f05321ee410b81e1151602dc12b87b70f721afc5a18c8b170e172c274840110261fec99988c70bd20e546468c4b0f0e046c27b85e302e6421a1cac7b90bf61c6c73283f107420e24556839517e9095e54587b703df560464541e18196043c14c821703c25244a02869304ae07bc26c87bd01be1edcae285cb1332369c2f488c710862a720f7c2570186027c22782510ade07ba227ce450df2524404f80a7021a1edc6bc4257a80a1a4c72286f9292206642e5844f013e095c26cc5470185113e06182510ade04340f7d0ef0262138c227410d84a204443de810c83c3032c08782990f72085c05b81ef09b207843db95a70d7e2f045df85cb0a0615ac2b08bbd01be13dc22085e302ee0d22281c0a709d217a446487f912fe14dc5de41e189b207bc14c87b7119a1fec4638819108e028cad380cb0d7e085c2e5851f09d217a40f080df0a06369a28fc8cd0ff6231c40c884701461afc6bc85a51ada140e34084f703521b64164886289b3032c0878299042e177c253c5fb0e3639941c48395038507be10b80cb2ba658440be81ef0332046c8698813102e1fec45388c70f6e172c59a8a6f094e2ccc06f84f729ce136454d41ef842e032c08782990bf61c6c73283f10712037c2e481ef15360e56a6e93748533085c0878395152206cc4a386490d5218ac37c94050b7e1edc14c449f8f6e55c214bcf01093e0a5a1cac2171e02049405384e9075e093c087830103ae0b641ca8e45280a012437c869300120e6c36a86d1108a212442191e710ae1f6c438897f01fe08c427b83132b860df46434395842e3c0416c81d7024a029c274824f01960c0405b8297119a2884ae78819017a1fe44bf80ff2b860e541ce851f21310e5678084e90a060e54ab8451f83ae093c180839d0a5d140e780849f8b960a4a1cac6bf13cd085e065864d021d05b63d98b52821f177c0b684ed021e1a044a780cb06021afc27b81a90db20b84a1f8aa303ae002427484be821f05b424e849f0196043c49f82170302177c276894f060206d44bc85cd0b4a231446493330ff20e541e48503128e1416770813e8a07090435f83ed191e0b0c0898a0703f607449ec439582da253c1ca8aa2893f032c0b6810f127e085c4a782e1154606d44bc85cd0b4a23243fc839592fe12fa10bc94f09d607ac3ba85c90b9a0a94a73897883fb1ebc5f0416d83fa032c1f48a4d02da0e1c1c48217054a3ec41ca442781461ff21cac2e307d21afc659421783fa032c1718419042e032c17181b9149a0e240de816d021e564c09c86bf084e484405e839505ef172429c82f70bd1109e619842726fe0e2c62144278b92159c3ba88f117f50bde3d782f6872b457c462421781960b8c0dc8a4d0712043c0de8a7d15323314869881307ca4ccc77686bf017a48420fec1fd128e2a3c4b580cb05c60c040de8a7f01461afc6d080b70ff907f60878a9312d606f453f816d144e072c547838b09d2371209fc7b71495043e213810f01960e544a382e1027e177c20c84ec827f177c1e48a15015a04fc1708241026a13b42e08301093a1c7c37285670a06141429a8a0713ae39c4295821703fa07421cac0cb0bbe109c2768395093e109c551894f06020e7416c81d723ca179c2b3800909ee127224fc4270bbe13b40658395084e2a8c0eb8301073a253c24f84bf09d22f9a25fc7b713fd127e21385df019613b424e81390ace002436a86d70d8247dc3c6836f06ca273c0e68a4a884f06f4087c7b7021e05b40f589f10bbe13b44a7894701960b844ff84010ff6231c1158419093905b613980ca821f043c2ef84ed019605b41cac0dd054905b608781eb129e2a8c46687fb118e20643fc89f10bbe13b4065822b093a1a0405b89ff09d206a40518301059203fc1ce8530821f05b415280cb021e037453f410f81960a94acd80b701ba032c180896b151e524c87788190ff2043c2808977072a05840a98426821f25ac0518139292e043a20cc68103531afc759416d81960b8c3d7816d03522f6c5c98a4d09d2029c1c481b918661afc90880bd05b21f620d4c16d2b3602dc3d780cb05c60ec44f288130ff64ccc463822b035229341c481b90d7e484405e8fcd0282) (q (ReplayFast.packedGroup 6 0x1c7444c8107003e03e45df8bc1014e172c28a8761177903e607e81230e3a2264083801f0af2145406f85cb1332369c14940cb81fa048c01980b101b2007c0658a9081b3192435482a705c23802065c10701f213a400f80fd024622640588033052e539c24f40b18f6e02c400f80fd0246226408388af186e30e4a9095250af213a45fa80d916e500ce3db812305da1724065803301fa226408380b1003e22bc61b8c392a425494274856117ea0a4c5b941238f6e032c091803301fa007c0c687b9036a05ac083816d1a3613a42ef94e7094e037c1c58d1c824702c400f80cb0f6e305a083c0fd003e177c9d0813b2a42549438e8899151606642bc851501be1edc2b085c9003e584459a8a7b166503f6065801f016225e401988910bbe13b44a784bf136613a449f81b529fe539c0f580d9154503ee34983a91d9103661c580de8163007c05880d909d203e407d80fd0e3a14543db899881fb02c406c84e9003e12fa07dc01f01961edc68d40f9803e049206cc0b10bce007c2ef894f274204eca90841f2a4a226407e857901be041c39b80f88163068c00f85df027e04e4533813f0272226407d801f019604942d380b1152206cc32486a90c560aac24f8717280a1634385812305f502c63db813f01b2501434981391132012c07d80b1003e049405385cd14061d84ae1867709ee110c24841398f6e04fc06c94050d26032c00f818d292204e43dc816d01f6173468d8d1d014e1d8426c8d1882db007c065816c82d7007c065816a8273032c00f818d027e03ec17d8139049e54542cf8947042e15843db8d1c8273032c17d80fb0f6e04e20c6c7b706f105b63db8c7a82d71edc5d4413f803e032c2ef84ed112226cc49f81d902d60a944a3813f0ad6127406c83c502661d5a09fc01f019622442ef84ed03b203ec0b582a5131604fc1ee84bf128e2a8c05385a70b9a0a4c2f488d303d623240a281330ff205ec03e816c82d7076400f84bf0b4e032c44885df09da17340c6816b0bd22a8c46282e1266607fc28241d9803e12fc2d380cb112203ec17d82ed031a1c2a0b6c2d901fd05ae00f80cb1122177c27680fb0b9a14e40c6829302da07ac1eb83c502d60a5409f893f0296233a0c6c01f019622442ef84ed0ace158424e822f127d05b629c80fb003e032c44885df09da173414981eb078a05ac14a813f0f46295207dc01f0bbe253c9d0813b2a42107ca928899151656dc07e961103320f742bc80df0ac203ea09dc01f01961edc5894139803e032c68d897118f503e61ee813881b323ec00fc01f01f21f0c00f80d901f222640658121006626040de82ed0b920bec2018a9718a62c24274897b02fa0a4c52b88c7152a029432486a905ca1be440f8c3105762a0c16981f309fe0bc4394923a81f3007c12e80d9019606e45f880f9037a2dba07cc0f9003e06e406c80cb183604ec1e08a4d05f60b3c2e584e9298e3074480838b0526573c3498c1f0ad602f4a388a6b183104ee06c80cb03722b6207cc0d9019606e461140d9803e03643e180f882733b840a588210ce21fec4d640fb8b9a17a446988c70296243a07cc01f01b2226409081bd01960bec20182ed078203e407d82ab0c921aa431582e50e2e0ffc1c882872796027c1b184e3141d03eead384e5059e18942b68af681f30364090801f037a032c17d82ed11320f040f080f90556192435482e50e2e207c1ff839307220aec9e5829081f3036400f8121037a584c0b680cb05f60f8420182ed0b9a297c71e881326663b840d3814501f21ecc59740f987820f1c17a876881b3007c12e81bd01b2032c00f83c1149a0bec07c8c7d12d22e0a07cc90310421fec4b888cd1755036600f825d037a032c00f83c10f662c7c52682fb15da08ec1f28b1702fe2b0405b83b5015238f4409933304ee3f54174814501b2101c8aa8a9f13462c4405c833f066e51c410490ac81b3032c00f8b17158238f43fd88c7102e229c40987b3163e531c58c85a70b9a05fc2b084ff0bd229ec48286111629007e1fa80cb02760eec0ec801f02420bb4201803305f6259414a87a301b221b449282e5071e15f40de8c3301f603e450586190d021454a3f8713018254dc16981f30db609f485540f98b9213ac2b3822b118a231c464891911561fec45287f914ca063462c811120de1cfc27f832b01f2151437c89e281f7029459540d9819604ec0908033003e06f463581d9019604ec0908033003e30cc1fa83bb0806259414a87a305f60bb4167823b119a240405183b510321fec34987f9108e231c12d822b03aa036450586190d021454a3f87132a6e1b64763868681b3032c09d812105f608ec0ec82cf0066007c61980a3076a233440c884704b607543fd88c712021a4c1fa83bb0806259414a87a305da0f9c17a853b065205cc0bc872104aa18840e693cf04f201e43ca820706461a3c36c84e306920bda00fc1bd03fa007c13687af1725007e09d81d907ea0eec0658a4d0806036414a87a305f6240c99988c505da249417280fb05ee186434080cb05f6031c1f085cd28fe0b4c00f84aa81f70b9406c89250276032c1dd8a4d080603ec09c86190a2a1c4ca9b426d83b2032c09d83bb149a0bec4819333118a0bb41fa840301b20a543d1822b03fa208c3eb937f0c321cdc1368c6902962d149c0426d827603640ec80cb0776) (ReplayFast.packedGroup 6 0x1ea000c13f01f6246c09783c902da06ac00082e101f205dc0ab857f0162260c4a686a10da227aa000c01f037e04fc07d891b025e021c0b681f1035606d41e483f303fa05dc0b981570afe06842c4861500221c2475480990f120f2450a815703024444745800103f1081e00f8ce5187a352c06394c283fb03ec48d816d01f3176407c41f182c626ec3b394eb01f105b607d891b02c222f20a4c01f26f9021e09783c901f6246c0b6824102921d2c04382e1098e07864e180b1050602bc0ca81e102ae51e20f0c2e1071e0ae2043c241001e112404389b105c2131c141418d803e06320d5c01f037e063659d87b116cd05b60da80fb123604bc1e4818102da06340b1817702e6055c1f9857f0342162430a81490aa60a3c33d8428831b03ec48d812f036a05b40a4874b07e6066447f4127879206040988127031a16744b141998792161c28489db1421052607d81491235063609881270c2905b60b0808713d2287207cc55904ca270428480f8829353bc1e493ef1d2e39dc4e4413f836a03ec48d812f0b86239430e85e10ab604fc0a4844d02d723ac73b89d68293170c2f0861d07920fcc2ec89a30c8a156209fc55b137601e43358e7713b20914a2389d682773b94011412f837e04ba099c97318c904bea8a84ec822f25dc4da40fb837a014600f809f037e014400f80fb037e07f207dc0fb013e06fc0f540fb813e549400f80fb013e06fc0b681ea81f7027c09987970f2206d412880fb022e0bd43e24117803e027c0df81b503660c04097818c81f7027c0df81b3060203ec0c0881b025e066204fc1bf013d03663b79316813f007c04f8b1d01b2045c68b81bd1a421ec469f9515036a31fc610870925821f4a08bc01f022e06f438640d9803e027c69e87b502d5027e0de80d90f62027a06cc01f01b2324409d8b3b013e35f400f8699014e04fc4898e590b5e1be46c28515026a35cc29a84e7082612f444d884b153904fe0538699108e2a7206cc01f036a30f40f880d901f504ee04f879709d904961d985b30d3205241c08910813f007c07d809f027e04945b3813b1ad2303ca88413b803e0f6406c8cbb05b60dbc643887110ea210c42a87f91b86007c0eb80a712fe38fc3088dae824b007c09f8125035606d41038e45280a1be4349813b17fe30bc6268ad51a6a029ca008a708277007c1ec81e1190a04ec6ad4207803e2b946078b2c827f06d400f8c3d027e07c66a581e1803e1c241a341ab813e1ee407d413f803e364c092c09f022f3914a0280c30e321a7c07ec67505e5027e0da801f022e027c1b580fd0f6a31841a38d66813f007ca8a8049079a173c07d813f07b204943da8c61197206ac50a809f003e2a9416d8ded10e2210c42a81d70cc622e471f41ab8a72007c55286bf05b637b44378875266620e477481a7017a05140eb81ab046607c49a58cbd1c8906ae00f80eb0106002427b8dac827f007ca8a80fb167630f400f8d911922012409f801f0d7e32441e68a15013e3914a0287250e2a1a4c34f8023153a07ec4208845266620dc7e686b1017a35cc36389ae827f007c1f28d910e720fb41e685c30f2206046c284ff0aca144c0a28e45280a52648838637004e008c377836105b2075c9c291e4824b007c7af4117803e3b3207ec01f1a96364408b8c3c81f706fc00f80fd03c206f40da801f01fa03ec0928051003e03f409f80fb024a06ac596801f15ca2cec1d68bc2835754940f54125803e2c7468b8c211a420f6c0a585d1018e06ac4138207075a1c240924207803e2c74063817f1a7e214ca8a8c7e81f706f40da801f027e03f407d8133046a07ac028801f03fb1ec459d41eb803e200207dc01f1a421ec400f8c21163a3484a20882110860b5469f9515280a34bc07d8c7e83c32e840288b0a827f03f40de813f03b2076e0d993a083b3007c66a41b3803e01420ccc01f16ce063644c8b5882db202c00f880482d706f4690413f803e2cec0288d20825f04bc09cc01f00a22b945b283eb165904be00f8d3d1a2e0fac61040fd836a04bc3d880fc825f06fc0de812e8227007c089412f803e03f461e8139003e339459d812f19222f946be412f803e0f2467280c7288220943fc813f1b0a2854754801f013e35f43ec80f709c6139c03e8d730d020d2424c8445088610942bf823f0e2204ba09fc01f19ca5104410890d018e17440bf84ff0b5e24246be801f095e12a475487d88273007caa780fc8233007c0de8b3a81fb06fc00f8139023203f4688919d280a545467d869318ea04ee05382db0cc504e600f8119037e2c2a08cc1bf0231049616a83d51e1a510208cc01f01fa0f5408c8b67024a318a08cc01f01fa04643da813918c25244a029515189a31543498bff014e521c26c884929a6311209cc3d5024b5104091d33310de321a08cc0fd06025454024801f15f20fd417380be81fb06f407e411383ae3212084c8430231041e08495fc81fb007c0df8c3d1b2635f459d8ce51e56170c4108843280a18ac3498c91075e248a07cc9d70022185206cc3c9030223ac35f82e104820fb40898c8f03f6076c0e882828197056c1ae40b1879215fc9a34033964234cca7d8bb2803f00cc3db801e806706d4058401f81fa048c01980b101b2226400f80cb0e3a2a3434980f904ae322c64685cb0a2a1d8464440f981fa048c0658a8d0d26))))) (q (q (q (ReplayFast.packedGroup 6 0x12f600f8f328957007c74744a9803e254a253c01f1659127e00f8b0a893b007c63a4495803e3042248c01f1a21113e00f84ee8893007c6e94447803e370a222c01f17d510a600f8b3a884b007c6e04413803e2d42204c01f0ae9100e00f857687d7007c66b43cd803e2ee21e4c01f1a2d0f1e00f8d5a878b007c6a943ad803e352a1c5c01f1acd0dee00f8d6886f3007c6d14377803e2d621b5c01f1b690d8e00f8c5486c3007c6b04349803e361219fc01f1a050cde00f8dca8657007c6e64329803e2f8a193c01f1b150c8e00f8dd0863f007c6224305803e2dea17fc01f18990bee00f8c2e85ef007c61042f1803e30f2177c01f18c10bb600f8ae485d3007c6c942cf803e35f2166c01f1ae50b0600f8d908577007c63f42b9803e34ba153c01f16390a6600f8d38852f007c6904295803e34f2149c01f1a7d0a4600f8af8851f007c6424289803e32ea143c01f17fd09f600f8ca484f7007c6484279803e32b2138c01f197109b600f8b8e84d7007c5e2425d803e2f3a12bc01f17ad094600f8bae848b007c5ee4235803e2fa2119c01f159d08be00f8b648457007c5b34217803e33ea104c01f1745081e00f8ce483fb007c68741f9803e318a0f8c01f1b5d079600f8d9a83c3007c6d641c9803e2d1a0d5c01f1a4d068600f8cf08333007c64e41978fca1aec7b34195979202946c04181844e086c8ec416da4d248a410692ca82c3490c29f91a682af1ec46cf41498e5e264209ac7ad1ae904c6049933c824f073c3d282c2823b1e4c3ca8022822f558428840cb839a032a083c3850fe103e639f83e1063e072455b40b584762f6204ac05f01f6246c0c080950b82523c4e68aa0812b06fc04a818d003e02d404a81bf000203e46488d211b0a35cc6c98d7d0e0a029c34c8e59238e53b207cc01f016a02540df80fb1236017c00093e707b202bc16d80f92682041a07cc01f05b619ec07c8107813a0fe443a87f90f62370c4bf8dae81f31d2c0b1915507da1e244ea8732816b017c07d849b123502be00f837a813b1ec40a4409581f6246c3de805e810f021c60e86ff1849021e3808a4280bf06fc00a40499a6e13740248b6108da4b7a024c4792ba1009e00f8d911a421c0c6c2401589da026400a817904a21b2c72294050c6e00042e180fb1236060405a40159c8a501431b80fb12360054013817304a220d473994990d0650141288835004e012436a80948093000402485c30f2203ec48d8181010e017c07c811c804f501434f8e450c6e0f342e180fb123606040bd81352932009c13282fe812b041c0574015a80a1a7c1e685c301f6246c00a86770172009c4b6404ba02e49c407890b4802b501434f83cd01f6246c00a86d5088e1264303804a802b007c07d891b002a05cc1288e4502ae058c8888145000201241e685c30f2206d40c0809d0a021e144988095012e0e8c2d083d10b8e045c56a80b1034e4ccc43793a10f6a37b465c409d81f6246c00a817304a205840da804b0352049a00ad4050d3e391431b800100920f342e180fb123606040bd8131032a04d429694990e62126424a80270dde1b54224826518ba05b41238015013a0adc190416d80f6045a0b5c0eb224504fe00f8c9103ae348203dc07b003e0dda097c01f1a59049e9ea8920822f477480b822924e9041e69b84dd258611cc95440f982c615442a689df0d7e168426782c0817f007ca6040b1803e324416c8b3a815f007c0568d7280bf026493282e700be405caf38086815b007c3da8dac8133007c6718d9106e63482043c01f1ae6327405f8d2680ff28e407680f51fad01ee00f8b3b15f20b34585405f803e49d48f3917719c60c246904001837a03ec48d812f07920604000805f00f6131c17089c30fa2066c05780ad1262176415f854b1de901ee02f8241000206fc07d891b025e0f244af807b05c2021c0d5809902ee05cc0ab857f016228544c1863b03422e7c34985870b0a168c2aa801f03aa0b844af82410d7e132c225823f0e1215747b1838f0dee1be407c82dd00fe2d7c6da40f9803e34846c98d4b07660bac488409981f6246c4af89c102d5021e1e4816313b20fb451989d5081101ee07d891b0002257c02f85c302d5017e00081b5025e0f2407d891b0302565caa5807b0e960fcc263805f02c254f49ea828912c5017e00f80fb123604bc03d874b037e000430e8181079206d4aa583f3051e1c2433d9597022e021c216831b02f6065c04c805f0a96132cb228f348133007c6b2408791fe11041a493b3142101ee00081b52a9603ec48d812f079206044d3895f273e01ec0b1817307e606842c583a322221e2203dc5d9079206044e08559034216642839155020d000609783c901f6246c000874b098e01ec043824105c20782043c07b01f6246c09780010e9606d41e4818107e64f4c093808702ee055c2bf828f034219ec2c4861503ca1a1a043c01f00f6000407d891b025e1d2c0da83f3024e06649e981bf027e06ac3a18747010e05ecafc823f0cf61c24103958b2206502c00f80c704d501ee09780fb123600042638743079201ec12082e1140e51f203dc0fb1236113400f8001025e06041e4801b01f6246c3a581b507e60a3c33d8161001e06fc09f81ab010e1d6c03d81790e123aa44da842d0132263c3678f428133007c93a917524da3a3c939407ba8fe) (q (ReplayFast.packedGroup 6 0xb9c05b80a70ffa23e48d08d9682cf2e841b782068213029c11d8109052e09441d485b5018a089446b41098476029c08487f7109e433a0aec15d082602a4119415d814e028c12b41358f5a360208fc02903de028c5df40db8b72053205dc09d026a35da04ec7b10f6a36c203dc3d907c6081a014c0a5014e09b2013c2c905a6109c24e40158376009c0dc809d03b6005400f807b03b602740ec807b01760f449a2809d29ce06e401480db03fa0fac1b3833e81b70eac04c93a10f6a0d82014c1b9013a05742ed8183005101ee9a281b9013a076c00a815d0bb6060c15e8029a5da112c0144027837202740ed8015023e05742ed802700f60a5c13582c101b60af41a4831904f61eb40b782e880f7009c04e94e700f6059c3da81fc82cf0eac0ed81b9013a026408f815d0bb60f549d082d501b60fe443887b50ff60a54869833681b7501c97686270a6a4f7426584d51fd903560b385b106d501ee0dc809d03b6005400f40278362036c06a81b9013a076c00a8153004e0af41f8801e804f06e404e81db0132035406d815309da02f400a94e702ba126c103829704d6009c1a4942b21a605bc409807b109a263224dc1b9013a076c00a83f10f6a08d21f8c1b9013a076c06a80db02a64e8404c94e707560f643da81fd052a0d864cd833683b702740dc81da805300a427642df834210a411983d906ee1a8c15342bd852e09ac1d6834906ce0b020c7c5270799059e1d594fb031e0ae408d836a823f02740ae833b023e110447f855b0b0e166428389a5268a4d344c7411f813a057419d85db023e4d142169407147610ba08fc15d01aa047c2a2823c823f057419d82bd0a1257e42258167013a05e46a8811f0ea50686267842905a2127a086c2cf042e3eb41e340afa67a2782014c50100510276a739155037615e40d981b502ba268ca7381b90bb6060c0d083f1280e1d0c4e7810d047e273403d82df0b46147c04e80af04f502760d9949310321fec4238871013a081c16788f305d1027625e809d07f10cee020940e847b47d4216804102f5068624d81bb0af206cc0da815d1346539c0dc81830b4219ec40189e909ba133c08e833b0b8a08f437c87890e860dc411f84a105ce153c0d0926d24de49ca19dd4e7037606e42bc85a1099e06cc26e81b502ba268c19d878909821d0c05b91a105ce02e481390b504da029413e433ba9ce06ec0dc8579099e06cc0da89e90cf605744d1870f0f0608fc05c856905ce12f419d83608b43126c2bc81b5037605744d194e703724db43c785a101721c6401183931f161b641c8838924064d9c265888e8b431e3c37c84cf047b147c25d81b3047a165614b87b1052512ee1a487b1065508f6869811b1032205c3fd8897114e21c425d823d0b2912ee16684bb059d15e62bc94e722a915e60dd81b90852129c2bc837707e216722bcd4e7037606d4119817d093e06e421485a10af20a9c3f989510ed60a422d0c1bb037206322cec7b104550d861e683c90d460d822cac7b106f5149ea7d83c689df21dc43981f482df10a40d9829702de298c0c18987059e0d24200811b102e229c27782c1004e149c16686ab11fd15a613d83f1069210a4a028a8d04d6539c14b817d01460ed4103807b23e60f8c11d8813109a482c13b85690759160e35495190c921c3c11f83931945160635389fa843b08747ef911d041e443210ec21d1fa608447e8421d845208722bfc57b08be41822bec0092bd653a4805457b8aea15dc23a845d209915de23c84770cc915d669d958f08f61194978456f8d864ada2b6c4b5096242bc84e820d218515ae95692bd096643322b3c3d318b512ee2d884e7082a029425d85248aa7011c9fb42af855e577c80f42af855e11c4232927e88cf52e4233928d08f64a3a233c46508ce4a5a2a8c1b3052109b62a88b9313ba09b22a8c5510f622e1a2a8c1c104d90e8613881d7052904ce1c583650529043e17182e5093a04cc1fe82c9093e043c0538216821f127c0d98ba1075e043c4249331037a0e84104410f837a127c0dc849503662e841d78209021e0e864e98216821f06cc5d083af03ae096c1c0824f0d26204c40c881726661fe442b8fd51f9a051405e810f0222046c19f855106261be43d083a08aa306cc5d0837306ca07f41f589b702f60e7403e95330121043e40b885703662e841d781d704b60e0418b810f07431e64248425f9032205c4238857149104ce172849d093e0b2410b81b317420ebc0eb80a704be212499889d3037a0822043c08702650c9e0c285950b36061c00e893100e6155a028c92507420ba421489b7064e014413583b90b6e15442a9815b272e4d1406a80db02a605ec267807d11ae158605282ce8aa709ac1dc82f11f9a20843fd89d3059d154605e934505e2031c103824107da0b84a9644ef87961aa4a8c87a10e1e08fc30580fc813302640ed84ee813310a40d980988a9b11141d583d3296607e22a3c6330c721b8a2a2c5011459068616681a10ea20f1229dc20703e60eb229bc4c7133e0742298c4d50dc10be617c94c48a570374195451f888a1ec4135451393164552145c66b051514163c084aa899b0964266450391ea0374730401f803e3432277c01f19c513ae00f88fc89d3007c37844e5803e1a72207c01f081d137600f870889b3007ca7e44cf803e3aa225fc01f0fa9) (ReplayFast.packedGroup 6 0xaac1f3841f01920a9a0f5c121038608cc20985b503d60b241728291015208ec34c854883d708cc20982ed07ca070c09081eb07720ffc1c7824113660ddc1268291015238f411d869904c5093617683e50ba607ac2fe84a705065354126873704ad0a0e3e482f9080e044461442578b0208fc27b874703922d3c203424d8f121e3438989f48483070c11982ed0242104c1f281eb0bfa129c1ff8391071e0ee4146817d054e317c07c82eb0522101ca08836503e6445c1bb82410e6e090e8c18a070f19090692882258f161d0c4e7823e83d705f41de83bb0522317c153412183860bb42e983e5082608cc0be849f021e0fa4202822b149a048413982a705220c1c0548e3d0d320e0404d88130ff61be40d38789094e1cdc1b281ea836f434c9a785ae834f0e241c383e90ba60f949998919034e3f340a280bd06b654d4908418f831e068427481b70e0a017c5f690d310264ccc1128f2b1a25089627c90d310264ccc35f8fcd017a29620dbc18f138a1ec46e741a19a82063c3d889c4831f070427441498f5a07f2086c6050a0e1a0c1b888c2804f058c3a682fd280e052200dc1b7055606cc00d83cb0a420aac0db81b30036000405f8027059206841208b9a817f02fc14b83ab04a102fe1d383b104d5009e15581b70366006c0008027078e0b3c12b82b907a61a8c34b836a804f0aac0db81b30036000401383c9052e0944a7d88150acd009e15581b7003606cc000802705c2137408680bf05c20824135810d0ace13bc43793331e561cfc0848304821b0eb40c783eb0ff621c40fa40bf85d6274c40987fb2666216c4388567040e49ac795873f02120bc2013c2ab036e06cc26e801b00021aa40138285131242d4408915324ee49b425b810c804f137435483cb1276009c2fb82830402090c99e8a52804f0f2c022954c803706cc00d8027012a137405880bf026602dc188824d0ffa23e48d0952f2a4d009e00d81b3078206f4a6d80b70622089414782bb04da0d945268027216908960d9801b037a0c4405b83c129b60b643fe82b904a216d41da81bd04a20f04a6d90990372193485a82f717420894517401b859206cc165801b036604cc05f84dd0622093405382cf04ae0f6433186a30d260dac2fd87b50849093613d827d04da0f64a8541338572029c15d401b83660b2c3c883c105c6043ca6d92cd03720fec09982010406006400d860d0c160932099c311016e0b24099909703e60f341e38c3b051d04ce09780c7022607cc8569073044a089c1b695971f7642cc099868129910b2e0de80948227044c1e440bf817e09ac1d8829684cf08d4212829504e216d418141eb923a217495141b786f60aac0db81eb05260d9413382cb037a0fa417184450fbe0a2416c90be85970dec16581f907ba07ac149836505d2025416e854d088a0c8c351852a859707ac14981b905d202541d38567088a21c43fd94fb088d099e1558491097e0b2c13381b903f1099e24884bf05960b4c1bd83db03d60a4c1b282eb02fe031ca2282e5051251dc427826685970b4c1bd83db03d60a4c1b282eb05d202541d384450d46159c277832b10de4ccc42d8343028a0b2c79581f885971cdca6f873f064506de0f582ab09da06dc1398293036e000422283b106f6112439d82eb092225f442e87fb13a6111a0dbc37b08920a4c39d83df05d613b414483af03ae0c4c248823b059620f4051817f088a06dc0fc431389da11241bd82e3062606f4222431385260a240eb82d90e760bac1b680a3062a0cac1ce91e52a3a47bc3b8899d23d90b2e4be8325108e2182155c22b0273129c18982cb0f4e0b9420d823306ee04e415383670b0608ba09cc41b06ee1924354833505ca1e9c0dc83c12a420aac38b813907fe101c1c8823f07264f2c225955a85970a441b08ab1037a08cc05b815d03720bb444c83770b62127c11d8413094e0b2c0f98e3d0a92204c3499333151a3b84117840706da5044856436185220f0425382a7037a02dc0ae94db06ca0cde0eb909a86274e8421484a706d210a419b831304650cdea9280948627062418982a7066e19242cf86f912a20dda19bc29107a60c660668412862754842a8871d113214541bb8413016e0574ad881c9082a430a058c2dd01610c46014815d04f907660ec829685b706cc0ed42bd8f5a09c212fc2eb09ba445a12dc0150385076e04a81c2836315d42bd85770afe412a0c9c6050819060e1b9844882df1eb411a4167852604963d682948213005406f40a7821202540538297196e0942053c125012a059c51081d705b6029c0d7816f0889029e04a810902ce28840eb83af108a210c0c9885710e2091405381b10621029e0eb824f016e029c0c14125812a04240b38a2103ae0b6c1d78125088a05bc422884310ae21c418981b186fa37b20c9c0950212075c12780b7014e0e7484d416f812a04240b38a2103ae0b6c1d7824f016e029c1cd825b0d260dfc1c08c8710e221541888e3f030609142df816e8307147428d90a3113a435a0b3c09504d6059cada884882cf093c04a80b1027e029c084826b0b6a059c08d8349075e0e6c12d81af0d260e0417485bf075e05bc18995b510b105be37c879e82cf0ebc12f8192821304240d9809529ca1372084c24f0366025405b84dd014e133c17381671c4605bc14b83d503862304084416f849e))) (q (ReplayFast.packedGroup 6 0x3694203418383062da43da8b3e83071eb43d88b3c82cb03d407790c682af03ac0738fbe8273125c0d8809c82471e5c9cb801a823315ac86184b1218d03360d98024818b105404e4025804a03e49d04025819a009428980c4804b04e411580250f620462062c0c501f6101a066c2cb0049027604e80cd059a288c066809d059a048c0dd8c348247033404e8b33024620847958fcd19ba02f404e80cd11b60b32091c0cd013a35bc0918183166616c416687fb29260784091809d019a1fec4f68b33059a060c9fc8d7714522992066c157038213940e480cd02ca075c16c81230306028c5328819108e06bc0f24165838207c4a6c801a82af070406684e503ae0724091818301460ed40dc831f021e05162708324824706f404e81bf0599033600081988177182419640ad9c4a0dfc684409d8f62063404e818d015a58b40c68b4b015a06fc0c1875b0176327c9a183d90246204c3fd8157266621c40668f2b0ace34ac0a28cf4824738f46cf40bb815a1ec40c6962d031a1ec410b80bb19ea3cac41087fb040207d40c140bb815a074c1fa818d05c202ec09187b11a5607fc0b282170756159c43887fb03eb53ec6cf4123815a06343d8962d015a06343d885d303ea33d40918ee9017a236a091c21707b2048a0fac21705aa3cac999886f03e9085e0c687b1169508060df80ac831b030c3da818c815b1ec40f880c30159036610087710eba0362100c20126421d9498a42018ec61dec98e41fb8f121bb43c641e1831a1ed405d935d191106360f0818d1ae907860e081e0828b05940a2881309ca06fc0c187b103f653ec0c693f91b3d05162e983d709ca4ccc48c8fcd1faa02f40a28d990e6e24bc3d5415782ae030c3da8d9c83f72d2c58a93f9169107ce2c3858e83db175428641eb939624e45d641e9958a0b5c0eb888083ab2b040148baa8357046c099c4172961030e3cb80c313ba006a07ed0150a823faa065c02917a6028c65040c381861a7c35282f3019616ec06186d10cea02e42c787068197032c06186a50d3e073489094d88197032c20f80948197070c20f80c30d521a7c35283ef02b6032c4ea80b903f650fc17381328187030c0d5951903da18ac2c48ee501fa008a0d5c1eb0356075438c82f283ab07ac3c741ab818607cc2c486910492075417385fb0c06080406181f30b121a441248391072e50142dd80250622168c30581eb0db2138c05b81d50592107c08781e90f1a1d2c0dc81ab042e557c0b9820506ad06ae0d5822f04660ca411283048467046c5c680c706c508be14c82f7044b020c2e786fa835706ac1bc811b0305085e8459085044e4202100c0c303d63a6a0f9c0c30bca4d9a0f5c1ed03aa5014061867b0dae19d401181f305ce07ac3d285bb0d2216442f741f38cf619d40f6802303aa030ca38961b05c60fec2c4878304aa0e5c34841ed8e1e1c1c2c3879e83d70b9c1f682490d2216243cf93670f060e1c1ad815b03850756a02841f0186536436d8583234204cc06184f90dbd04ce05b8025016204ca061c79713ba006c20f81d50cea1b3406194d90b06009405891a1016e04ce1888133213204fc1b790b483ab1e3c9b687190725074e0df8182831b07841fa89dd0175060e12e818313ba2f420c1c25d0f6207045de416582ca350c0e083c482cb05944ee83c482cb1ec46ab4149885e586421641218eb6052208bc1830525041e0d98024800306f401281bd0242074c0d98001077a0b942fe801b037203240c68a4d0fbe12541c7839102ca090c4e7811713ee041c02281ec822f1e5c2638217022e0a920e9c3bd05ca17f452683ea824300041de82e50bfa006c0dc812105f624dc1e341558c1608fa090c3bd05ca17f414681b30242454c100893b05020e443ef4121837207cc16982e503660ef42fe8001003648c41b281208003000407cc1bd004900061de82e50bfa006c0dc81b30002032418283cd04a208d41d98a4d0fbe08241c783911e5603e4410832910aa24340aa8245044a090a0aac25107660b9438285af0d2627dc0ea815482cb0ef417285fd003606e40c48025036607ac0e982f7149a1f7c0b28ba083d706240dc83bd05ca17f4012801b06c629343ef833f02cb0e440b288a883a70ef417285fd00360ee40dc90d3036e046c3828813102e1a4c9998857149a27dc0ea831705d60bec79583ea831b09cc0fe416583120ef417285fd003606e43498025036604840db8363126e0daa090c2f7126e0ae2064c7ad00350096064822f0f5a006c062816507ce048417680c9045e08cc3d6822b0f220f0420992cd03d60a440c68e3d103e0bd441888130c9a0b24087823902c656cc14f80252b7211f4357874f03a60b120f5c165019208bc3d6822b078254fa0c6c0c9045e059411987ad04560f040c682a6818b0594064822f0466101c06282a703961eb41bb822b0b7e0f0419a818d882602dca6d829106e602a419b40c5845e063440f810f05920eec3d6822b05ca2264209829106ee0ed411d856509fe03140ea8622831b1eb415541658386048606481b92741032606481b9024203240c681eb02ca09043dc859f05bd06360c68241924a07ae0648233037210a40f58241083e1672120c29107b20c6415341eb819206e4090c4290f620aaa064c41305da08cc0e1812103d60324148892505550326115817d0952) (q (ReplayFast.packedGroup 6 0xb7416c810b02421c0c9ae8c7a82434d74649410b85b20b749ae8c8c8203016416d40f185ba271204fc5d7013e4e1ca27409f99a64ed203cc2dd059901660dd81b900b2133a03bc12103f901660dd81b929fe02c202bc73f0759015616e8d4680a7009416e82d9058200041384043808609540e990188087407404e9280807b2d6c6e78db717be098c4954035844255d2018c031203a092c94540318482095480d4007833e001600e8fef23ba001411891e6800b477400e8fef000a464c02a91e5000e47bc8ed840f067a478401a82b708fe120c45888b723be002421d87e7006208644de8151295e47248ac810101e203ac03c90992202010c3f44035a3ca00747f78005000e47bc20791e123ba02748ef8a5b29d623d4a038802800f477400e8fef23ca08648e48007049602748f091df2c4650c2003c01d1fde477410c91c90cb6479400289951d6a00f4003847f09064fcc73091df00120d44018829d23da18c437587a5024e45942878035096642649fd817a807b479400e8fef0f0647b414e810b23bd001e8f2801d1fde00148c9805523c214fc1414005803a3fbc02c91e5003a3fbc0fc91df013a00f48f38483001200c40029099096603c4003820f295d001e00e8fef00a6440402b91c923c647bc28587a923d500168f2801d1fde07e48ef809d007a479c241800900ee00c41488175053e22cc45893650ffe23a473482af23da17cc2f8862923d200140759101035a4f5426a828d0d6a47aa002c65d00ee00747f7803123ca02744ca8eb5295e001c0298057220247240b280051e764e3c8ac816306960ad49f88025080e0e8c180809f03821e7413f83ce82eb05d48f24291a3ca00747f781f923be02743f1938302ea0a7a107c7e111420b120fcc03d23ce00747f7810b003a3fbc8f282550106002427c8024821711fc02cc05923c100f600e8fef0462477200ec267021612048f0848d23ce192c00e91e523ba1e0401e410b8216067ea3691e482eb1464172410ba3be007413391e5021647840ba803d833e00f4446419f803a0a44133417584ce05d48ef810b23c205dc0fc8f510121042e133848723ce47940bc91590a0a477201ed383056d00d614f935b055500768ee81750a720244033800904ce47944ca8eb5041e4784243848109aa479c8ef91eb0f021414323803522b2426401e8093003a042c269819f2679083e10791e482eb099c8f2848f090a122c8f391e123be4774282915905fe4794133848f23ce47743c0848b23be12148f0864b0a0a45640ba9193056e018c17142ffa3ca14fc0ba919284cf479413391e10492479c1158e4123bd099e133800909f2265418a91e711ce477c133800905fe1314036845123ca009484f86d1007600f48f482852132456425b83110a3229741b5431580da479413984df23bd0bfe32e866b23ce472410d91dc84cf47940e981ff23be239c8f3420f8a7e083a02cd1e50496479413380590a7e464c8f191c90432477217bc1f309110b960b9915880b301648ee91e50efe0a0a171d19505310a0e15b88b127460a0a133d1e504ce47ba14ec5171cd24d6c14f42678eca103a107c177232507e6327865723d6142c8e441f584fa1eec65485bb139609f200bc01703ea4acc2a192c683eb14fc2b741e781a605160e08024820f028c19294291db1034e0dc81c1041e0b940a281bd005202dc17182c9021e0f8c08380d32136079c7dc90a30efe099c061829d20e2031c182828705ee07d40fc429d85c60c6c3408619214a43eca3341e7a13614bc118821901d6429484b960d20e1034e17182e5037a02dc0a28029021e041c1fe83e3233e079c8d091a311f2536cacb80d301063eec7df821b1f91034e0de8107021e0b940a28029016e0b2427b851501a6059c1b98266841f07041728145037a0b2408781b3025e0f8406382ff041e0a7413682bb2256100214ec23b03ae0a741289591109d0bfe08782e5036604bc06381bd028a00a416480f722321fd20a2c31505ca07040d9827d0572075c1d782cb062206e40a282fe862b070408741a186160682189c78f0f1a0b7c370430783a640ba181c313060e0c0c61c4313860e30e406187b518ad0c1e0e0836286071ec462c42fd87720edc13642fb829652b461642ed8bae009216fc6eb0f9d06160c381850c8105260208148805f010421685b9005d0b5697581d326290b3667082d3166d0b16229844e856f114c20442af88a61082155c45308390a9e22993a4853f114c201429988a610f2148c453086d0a0e2298438813b11c404e428188e60272139c46f0139020e041809c84c7139c04e425d88da027212bc46b0139095623b809c849b158c04e424b88ca0272124c46301390916230809c8487117c04e424188ba0272119c45b013908be22c809c8457115c04e422588aa027210bc47b0139080623c809c83ff11d404e41f582fa317a0cac195167d00860108884813f0c0404f41f1802a255a08ec11d0c2d07963da87b11b8907863da87b11a25075604e82af1006119a0e9c4690139066e2ec9325089a0386360824b01c105ae3a1899e82cb0adc1a7919a80ff01fc51c816b202d012e02581652b49055e0cd80b6826704cc0ea40d381a6055c89c907683930b6416e8c8a8093012424c809c836312d4a7141af8b760332090c1210921066635f89fc831b) (ReplayFast.packedGroup 6 0x2c2021c04325064a4412e901e81670bd436680972b6602c61c2861e812f4744756401f819a17b40d785b902c6161c2c285590e960bd40bc956d070a0f0cad99589065a241ca0486e328d21b62002c005003e030c28f401f803e001607c8001012e06b43ad826d01620a3408781b304a2025c00d805300e6075c0418071000902c605881b9060902c604b83cd041206cc12882eb00360ecc000826d0476184a04bc0af012e1112057c1e729b1025e0b7892504da00940298089804a079c0ae80b700e901fe00391a111f2468ca41902504624a7a03ccc99292501d600080cd00e601d406680012342001c33d867500e642d40de80c3010608347de90ab02f205dc03584112c4a42ec841883f07ce275418490b7024e0ae4128829303a62d5a03ad0bd216a08c419082271f7a56240034073818613dc34085150dc61a2418989cf14ed01c6a1f91a311f2057a037c27b014e0b3a033c685125101760e8813a80970af4144404780b22b5416c80b1037e09b4025804724ca13e435f8055102614440e440558baa4ccc4a18fcc80970b6405882dd008e499416487ad1296324a023c2dd01620b644ee8c94808b2bac41485410a7a46f201ac0350592016402980450096017402392652b2e015434089fd0d4e272c219954680ab175c3aa8a3b08820c9c0f8819709a2198435b811d086605dc2494047808e014c02e8035059201fa023c05d00960114029803505921d542ea806700aa035c02380218112008432040678eaa019c03780730c7a1f9202ec05309ea00d202ad1e30a65012e0228053006a13d402e81771ea213d4164813d24ca033c3aa404580a600d427a8045059205dc03a8047808e0852022c05300aa00d474b80df0bae13d416489cb0b1201c435f81a9027a27f426b80450096121c9d8905f01de4392038c0530bae00d40a784f50592499403c8565019e025a02ac053006a3a5c06f84f505920154076930b0166012a02ac0351d2e037c02a861900950156029803509ea4544985804501e643a2025c2dd112901160258053006a13d474b81bf02624f34038804501be0b2416e872b2b46045407a80fd04164002025c053006a06fc02c82c903320562023c053006a268407684e30592014c0df80e9008e0154098804b027a01e202ac03509c603a4023805901e643240bb817921224214057807900aa0c0c35f814b0bc6037a057c5190a36430c50b90d0809744cc0bc90f30a32146c8978a17226d011e02981bf00b200d4164805d0096500c49d93cd0126011c0578b6302e103a602981bf00b203b40748c2705ba04044718034820304046bf8bc71b2a43e4288410186da1eb46a740e9806a014c27182c9016702cc067c68113fa14543c686a70d120b7a059c0350592499403fc0c313fa1a0428a86bd09f61ae4997936d094a17d4a7b405d859201740298035016601fc09e809680ff0b24ab3877f00fd02ce164868109f60b240768a37129a033c716405d859201fc1648053037e01744a68213045a3f4c7ef865f1276157203ac17700ea28d202ec053059204f403e81010592253407480f5033e017407480b280bb1a0402e80490a8e10cc33640b380fa559c07a80970ee21d948a4914b0c7a4c0204bc2dd05a6339a01ac0970202014c02c82c9039602cc01a817504c6175c0d591672b1619740e48a3f050a08fc350810c835707e4a354175816600d420881cb012e014c08081bf00b205d40f9817703561224a3581eb03df1afc18d41ab8cf619d48b3958b0baa00240b5823f0356082c85841ab84a60b740f74175806a02cc0e5809700a604040df82c902ea01b4ac5865d28ea1a0c51186310c5e28fc163860f01e209b487191870356032a0bac0350396014c02c817503f30c6c35f900f139505d6a358052806b02cc04b81cb0592253487b82c900a60854164894d01ea03cc7e3824103a63f0c7e0872d09aa00d436f40b38396025c16480b3129a14c409c41659f8e07fc7e440e5a1ba3f1410b90de8167072c04b82c9016601b4045804102ca03940ba80f32276232c139914681cb0b2429840b38396025c02c82c901ca02cca11831a81cb03b407290dd21b2092486f416581da03940b241cb89f2014a04bc05309f2014c04b81bf03964f3402280470592012487b872b2b46074c1a941cb8076532204bc053037e025c01d87ca816702cc0e591470482450a0e5c1ff049244fa059d1452282090c8a6409780a604040df8059039603b407482c909f237e46fd8097207604f4abd80c7144601e406282dd19bd025e49d80470fba02cc04f809701b5072e02981cb01ea13e40cfd145013a085c89d819f228d072e0298fdd09f23f6c0e981ff1fb23f7c0cfc047144610c20bad07920fa09cc83f4165a1aa437c13990dc8203070402940dd85a6067a029c10101ba05d402982d900361e5c0008164835b032411a41758202037416494d90002014c16c81658f5a0a2206ec2d302ca040400082c9037a03742fe83a5035a05d416c81a71026274c13e41ad820200040cf40dd82020b4c00080dd033f0b6424e40dd803604040de8165019a00040ba82d905760a3c1758365068e445c27580dd04f105d616c826c82cb0404000805905b20a1a090c26b0582072c1a440fb81f6246a085c72f059201fc1fb89c5021641740768fe0821703d451e40f181e2)))) (q (q (ReplayFast.packedGroup 6 0x1e5c00f80010366034c00284d901920bf42db82ef052a09c41c583e52926174c1758813266201e41c1933300ee08e41ca40518f5a0bba01fc109003d0006000801e807b13dc2f5401f8366007c03d81da803f00f401f82f100a2030c0d984dd003e05dc02b8411002a379415291670a7605849234057807a00fc178801f02ee05e402881b309ba030c3ad8051002a3794152853b1e0a015c923916d24a249240b087590956164c920401f812e00f401f82f1036a001402c80c305d201bc2718561003d01be0378097036600f401f82f100b2014404a866f0cea02e4065820321ee4fcc17080310985032e26e80cb0086204452340cb85c214ec80240b9812e00f401f82f100a206cc26e81b5000a016406182e904f604fc76c8147046d02560378095036600f409c80490a0620442be8263059d01be01e803f05e201441d681b3052e0bac26e80c305d206d400283b900dd025e01e803f05e201441d681b3052e0bac26e80c305d206d400283b900fa020c037c4f70d02125c167806f0882274ca7f82a5102614ec4d4805710b60d1201fc1a305b500f606a805105b5009e4c2801c803f0694532401d804e13e40b18027003a1d2c0f6401d819600f40208027007600fc05c81c1021e00542ec81630bde07b417b85890b76007c3a781210d0618bc04b812706362964366828524ca0072093c72f07da1afc64781830216098c0428029024e438a04bd6250d7e025c36f4121819a589435f86e105162eb2066c72f019a259c0c0816c807b032c01381c10bb2058c2f7833b0079032e01381f30195047698792dd04e64c22085c1e5026a35fa066c1830e5e271404381e504c64afa065c027038217642f780b9085a00f40b18883011500f601e80488173009c11084f9004d02be09080fc80d301a404280ca803b007405780b92506042c85d40b98172074c08590b881731cbc943926d0ef20682057d299250a074c94a4027823a0f9c05c85d902c6033401389b70e963ec44e08265073207ea013c0b9026e03342ec8027015e05e40128053037a00040b380b7062242d48418309061a099ca0c90c0826f079c08ec025002a0b6a05cc015019a076c0f380cd002a53640ed40af8bb2058c05789b726821d2c0b589a31382099439385590f1202e42cd85130dd902be05781630a02220c2ec92ed002a05ec0a984a3030e043c0bd80250386079c02980010bfa0e241c68529016e010c2659446815f00540b1817b021e0014012811d038603340f380af00a6000427485fd033a012c05190c0824f1dc4043412384aa09040e99038810f26e40c78086824309540e9904481e303c44dc411d804a025406980cd29b21cba05cc0b926cd0466590868b15f9045e08b81450f6a2cd208bcb53022e030c5aa4117828a1ec459a40bf8d120c4a05ac0b5028a2bba05ac7b515f5029e27c80a7021e0012053c4f9016a029c0448797004a00040d9805302fe138c0c483b9062202dc4688a6500ea02f4063881302ce01dc35f9211047202fc1f280c904ee0bac1c540bfa4220e242fe4089804a00040d98053003653640de8447051200a405b8089022e42d2053c4f9014d02d627c802501a6029e0d1811880e303745d08491093a075c038800681330b6400340518372014403dc025013213b444c85bf0c560164a94807b0f6a04fc003812305cd01ee13880a7084901460dc9397016a02644f980fb000a0094061807b014a0144223407b816a026403d80518f62014203dc07b013203344f980fb017e0014012805302b6030c14982e9023a21c443a87fb0ff2062c088817b00fa230407b411d990e009205ac099019a27cc07d80bf000a009402980c3272e01ec188811d05260a241748491016a111a08ec07b00a6056c1f785b714ca204c42687b1040e09ec2af8a748213034ca6c4099837202560668095000a026400d811d02120d2412f83ac823b04dc00d4109813203563d8801a8133033404a8119024e076404c812102110266066802500a6025405f811d024e026403d800507f221c43fd94fb01a9049e06680c30976049c2ca41378f620a5a093c11d019a025400290d3102e229c409811b0b62030c03d817d004a014c8aa80df0d4613fc17485cf0e0a06dc4348525095a0b3a08ed397023303340ed41158e5e4bf2087c1bf021b0334165410b896e09640654101a54e4ae404e902c81fb03f496e40398072108a032c065087d03e607c92d72076092c96740fda0ba027498440f981f24124115905681f3027411992ee8197032c64540f58402033c401931281e7418c12292f881df0fb447a945727b503b62ea93f313be1222074c0e925c2085c97440e98502027498940cf84ba095497040cb83ea329a02fc56b0362046201ec0cb1006033c01e8043003e16142c3805f02c600540e185570b7603a4085818281d3197426a86df0c5e1a0a067c74b02c62702065c5b90b82096a01ec6cd003e017c00a81c314b2161c2c2801f02c615643a6805f002a070c2dd8aa90b121b342ab80970cba200c369819b004618d405e805f059205ec9fd803d05c2565caa58142807b060c50d8a050ca600f406581d30efe430a059c263030502c6893912503a644a200fc0cd0b72161c0b185850ab217b411e801f009205ec09b874b0aae1c8c0948589016602c4ad9887f1cc102c63a5872305ea) (q (ReplayFast.packedGroup 6 0xc6c26a828d2412031632881f68073015c029817902ee0304056801d0136562c9f98009014214e406280390a36089c106925724b21974a2840c5a7e601b4038816b044e083410f923324ae197436980510cf61b3401180e1073d02868ae820d22dd00e606d837506d2358a004c039015a074c04d806d011600ec00e93f32b1605e402880270012028410691708143074c28c8309041a42c42669260807302b40e9809b00da022c01d801d27e6562c0bc80c102ee043c028802700124914863805f22f646d495e81c50c5a018408b851904b22f4c01c82b30142038a056c441013501ce073811680ab01cc0ff805480e701cc12081d325a501ce03992d8813705dcafc858700ed006600880190115025695482572585020660d8303186e30ac4a88b7480e708ac978405581ba092413992ce805b00b432e8683003a28ec1638173013100b602a82c700aa00b403d80730102196c341408180e20202039c0a900e219dc3f28177092601cc040c0b10aa901ce48380ab065901560b980c8805b058c064402780ae1a4c0878071015202540bb802d0da6012c04c80c90b46199c06280270a6e1e3c37c8055022e01cc17e879b122a4cc43d8894080e70b245698b3f16622bf41b480ac80ab02540bc802d01021b4c062878f00e60304054817700e205aca7b840b025218dc37c804b01320324333853702ae168c36482c900a6015c349810f013603bc01480cd0fea1fdc3fd822300aa2dfa077cbdb18a22ce402a881281370bf43cd89130ff20334077809b0f62047a077c7b1177d033603e802901fe03dc13180bd13561902062c02d012a05dc04c80810da605e403980c10152014c02b8693021e03c419680c501fa03340438d311a8217fc5d840cda57e0334699802504c503363dd8100818b02a402b8183015202540bc802d010201cc0608177013203c419686d300a6009407780870e064afc38082631b7100b604a817900e605dc02b810f018a00b40648487003a0332080cd1b138a17fc5d440fd963e2c843dd8b12819b104405480c10132241c0648997065a121c038862f0d261a0c29b8005006a045c0668b210f622c4a066c0fd019a2b4c08c8b3081fb2bd459b8a21159503360db870504da07a4561402d812a05e403980c1019a009401640f18c6e4da2066c78f0c6e02fa060c501018100b600e80c50d2600b404a817702f202a4029805701321a2437086bf0f820fcc51d93010ea61ab4379826f065a0332062c09502ee0314a7940ef823a0b540ff825725c903160399495003a02540bb80710e8e199c0cb4073812a01c4020863900e6012a04ac095018a01ecaba40c5812a01c49f286c508fe403c025409580ae0124369807b0162025401386810086034c01a811701da0fdc59b80c506a503b608080ed04ba0c1a076d02904aa4aa204ac0ed00921b4c02b8095003a00d402140ed8152015c0c140af81fa02bc833825d25c9037606e92d725a2090c96f40dd81ba4bbc117930281bb089412b92f681b7361c6c1836d003a351a000c12100010356078800081a703b400040cb82920002064c2f7000100be01780008183518c000409f813e000202ac055000102e6a358000816b238c00040b183e60002054c2750001029e06d8000813307b40004097915a000204acb6300010226a3980008107053c000407f9446000203dc221000101e64d0800080ef272c0004075975a0002039c433000101c62ea800080df175c00040598b72000202bc1c10001014e0dd800080a313e4000404b8bde0002023c5bb000100fe0238117016a0b5c0548ac480631eb4620402580021104279401f89ea000200dc66d00030004012400791de003c9fb4005800e030472080050036074c278401b8dce49c2002d26d041a48ca000c01f0372000400f80d30111000600d81b3024a00c400f80d30036043402b83e707fe0e9401f8005000206cc025827107423b640838813034e01da025c01b021a015c01f801f00a600040d980d30e0201fc0eb804a8063014400dc01b00a600c200dc027003500c600d8015003e00040d980d300b2001c09780a700620fa435f8955124d00c600f81b30002006c00a80d300b2001c09780a7282200c437086810366000400d8015003e034c02c8007025e029c061808300e2291c063831b1c8202c2018c01b2822007c0d98001002a034c02c8007025e029c2ec86b7006201cc33d839306e252ec28384d51186010ca24894c8063007c06980c08037007c0dc80c3054a007c00081b301a600c400d86af0d7e037402c8007025e2adc0894059803e00040d980d30e6a043c037401b803e00040d980d31b42006c0538287025e026200dc01f01a600040d98da10dbe1a4c018801b01860a9400f80010366034c02981bd000e001417e812f022616dc1f285d302963b84b0b88210ff6243476c879b061e0aea018c01f000206cc0698053037a01cc02c8da1000e04bc0538031206601be188807480631b7c2fe838700de03bc49e803100f205ec853804280f30d5494e87a9253501be36f86e10bfa0e1c1f3806f28b20d6434a804309b6565c9b1406f9cc2583426d4059803e034c00081b300e606f402985fd0d7e1aec35b805900de142c102919f2bee001c4a680a7025d01be2fe838707ce51641ac8695039a273c0ea405982ee589409540578036) (ReplayFast.packedGroup 6 0x284a001c0030076000407d893b0262027a001c003000a154c09c4003800203ec49d845111de1804a248049026200ec04f4001821e0084000800b08563a2c40180150006007451d80d8802b002c00080211d1655d4044842b0c0210b400788030ae64584001801d002a290419780530aba021c6aa4015804200040018e8b2aea02243ee88030ae6014402b800d01c9000602880150002012200ac02100a202a400a800b000600b43978001015e021c3b980ec8017014403d400380fe00840018e8b10061e3a003cb5d15a61a8c590400380a20084003801d00e2015c013804b0002162402486750cf603b400587c90046000c9d6400b93a22c8c1b28b12800f00040108051004e01dc2c3807f003a034c003813900921b648b087dd09aa15f410e80e701d60592003c0770b0e008400e80d300ae00d40288a4f00021624013801500fe01c4087867b1006010c00186cd0e8605ac3e480751cee05cc0038e5523420b84acb400780a203b401a8043000e00dc4df8a05143215b40058d78806f0afc17080b7009d00ae3d88aae804313dc0009513005619f427b807b00a611fc9c480b90042005a015c00129990096020857327ee43c421740218d7e565a00cc10b0306098c5024007800e014400c824504964c12003c019000e0144979825501e500660038051209e416c12080f280071b34001805d05cd001e02880070032416c0e990628033001c04e825d26090036059810a800f00940038f971eae18cc30d400780a2008400380cf25b5001e0108025001a006400380a710064c3412a80f4800f001c9868255262500662c4801880430094006904120d6381c319842b085e016400788ef00e200840a64025804a418c0ff805120b50096012821722c208a491040258cde03a2010c4c50095007e03f8802803301bc0254017a01e01da009c05501b9001607c812301f2001481e82252095002e1b783691a29002632d81e70dae02c443280df0012002c985804525ea092c0bb905e8017002432d800b25fe091411290691c824b9a005c0090cb6074c120825525aa390482a400983ce196c36b80b110ca19d432f800901be05dc1ae8045002e22540c6826306ea0da46ae40098cea1b5c0f3860100ee011c02c81830856042c13180f8800b03e4122825d25a1000e01181cf150900060008179015a032a000c05102ee00240158003004e00042f1801d1ece562c0878019267a002c02b8085022e00d40bc80c1000a02a40bb85e31ece01b404580132b160074087805300ae01c4025809900ea162c2c6890706360aa415880bb05c20f3c37a400b8016025412b9263041a487a005d2b924ba086c9814001804e000c004817702f2043c029805700e200040b589bb019202a406084410d7e0e4c26a80192b1619ec3218721267a00dc37c80850102045c0638cff0f62337a000c0a9004e00240bc80c102ee043c029805700e2002c01086bf0d76007499e87e52b16007c36682e71d9e0002005c01900161b340124037a23644cc10d914c801705dc00c80270192121c371400382ee22ec00e80030a16002c7a8401f850a01a2005c1771176007c00e400382f205dc45d8169003a19040468185066600ac00485390006462c96291c3006e040c00584850ab64bec33480630071002e29c8027260e4c6431484b1054e21ec21d815100b6018c8a792fb090e002a001c17711760074220800280170a2c36e400382ee22ec0bc8169003a19040c2833300d600ac00480c1021e015c29c855b2bf21d9c39b95230cd20d441a6874d09fa165c2cc803f0016000c959917d00c6193c08193fd053100fe1238673058609a405b400b848e024c1569095235a00fc885896101aa1cbc8e24003848e0234035800300b6018c8a08093055a436c946803f2216258406a811480070ccc01c91850c9e0a64444888d26ca20ac19881510016000c082805f22c618b409682af0b5a01848c6852322ca228c31b86e900ce4622030d1630df20c2c19681df049e02dc099908880bf227c2b84039806e040c0a8880906621ffc3e3888d110e17e40e28299241e1a6c97e402b801205dc0bc8539255246ec8c081030072017c45d801d00c24b44015806325c605443278331111a0a62015c05f0a1600aa030c17700be22ec220801c80bf05dc00492a9007205e48c091bb020614e492a806102a20cc44468b0100be265c106920480bf14e403292d0807346ec199833911764952015c009227a00ac01d803900be01b4220808a80bf05dc7a1403980760024954803924aa086c10992df0dae4a0a01cc06b1e8d00ae00490d70056014496b402b89c6039c0138085022d00260bb8179013601b4056801d2b16022c9f9802b0076002401c90c322f246c48f892410206071403080a1225e023c3e387ef018a4abc264802700be01cc95340c5811e0a6c108820b01a24aac93680e70dae4a9a050c09b00da02b4045803b001200e40bb91b1003a4fcc920853900a605e48bc80a106824ac47928f2300ae13542a584cb008e009c02f819b021612e41b840a180c2562c8f881c5020601b4045803b218600ac33f8809101e1f1c419808f225e0c6c26a828d018a4aba01cc009013601b4056808b007600ac00e93f32b1605e40bb80530a72028401c91cd232e42740e3806102060ce40a88809101e1f1c419808f220a))) (q (ReplayFast.packedGroup 5 0x3c41087fb0802274c0f182231a4a0e9408894bf13660be4515878d0027199c11f400f8016001c00294411f9a02f40074011801a002c1eb80030012030c00380050036168cae688130ff64ccc43894411dda321c05e80750a2a1afc46c8cce801b01fc00184f700121a0400686d90282001c0028057021e030c5e482dd00160f5c0298075017a3bb441287f901ee01f4024882f0156325cacb400d800e001402b810f0012030c5e4800b0ba21abc00686bf174d003616e83d7018e520441293330ff2214443780f705420a8c10c951e8017014c00480c300163054001805718820f640038005021e2dfc62880a5179a1fec4388819108e16d41d5868109ee106435f82c905c201d436c83f9180602f4349902311ad002e00480c300a6000c02b8c4107b2001c2e78005021e2dfc62880a5179a2064423881312320eac34084f700fe006c28a878d26da28ac2c4873708861eac3578fed0db20174349826118050026029800300ae002c004800d016a00c2006c00900161eb40038005001a02f4063800f8006015c05a800f19d100361f280070e72174400184f700ae3f3441188270fae247c43e86af016a01e400b8d89086a0772004c00b00a6015c0038005021e30fc5e383e50012365400685111afd003602b8053187e001c002881326665104776801119cd002e00180b50f6a001c002810f0f622fb400583d703ca02945e6881326663bb4a2080bd001e0782005c0530055001e000805701bd001603f80030016002402b8b3f000203ec56983ab0f6a2da4340805315d20f5c2e884f7001a2c3c16882fb000e0014a5f878d26da02fc3a4823f05cd0036004800b0006015c59f800101f62b4c3da8b690d02014c5748117001a3f34008c0bd001f1afc03a400d90421fec71e8afd05c206a2005c7b10006015c176800101f62b1408b84f70b9e002c34080530106012c56d8b3707ca13fc28a878d0df21cdc006891d104221f418e8fcc801b0ee40be85b30ff624344848191095e1e6a005c7ad1679002605a800380a2000a002cb230f622cc2001c0010012000c012800500260d7c3c640058006014c0009167017207bc00b400380ae000c000800d000a037c396807f001601d436686c50d7e25340218117010a093416682d1160d003600081390092002e03b8059117d001600f80048013015c004806f012e0032004c0010016002447a943122c2284a004c00b00a6002409c8179016200ba004c00127ee50bc008800f0676196c32f8659001235645d283be8017000406f800b002600140bb80450cb6064c341400b91ea01bc04b800b22ce197434186350031002e47a80492b16) (q (ReplayFast.packedGroup 3 0x3c063830316e6046c60b400f99c22e6408d8cc0801b0024001807f09ee1a04515878d0cce4db400d8057017e0e4c11f8d2901ae0b9a005c00b0006002434080c300ae001c002810f09ee00340ca83d7001e2f6c0148011266621bc6438bb3136652fc515878d26da004a008c007000a000c087800d0012030c0078bdb0052002ca208011174d003e0018057000e00140878009018600340ca800b014602941d58ca9001e510467f801185c21062007c007000a002c1eb800300121a04061810f10424ccc3fd886f190e159c0198d5f297e0bcc9b68154801b000c00486810186001c00284f700ae00340088d810b6a) (ReplayFast.packedGroup 2 0x4800300fe1a0400085150f1a00142968a17015605ec0268686800b000c00484f70d0212640bb817900fe28ac3c686670a2a002c058805300ae001c002810f00024cbc6a88641011a0034390863f0c6e3fb401e86bf09aa51a404881c5001e089c10691732352495c93188072239003e88191350f62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40265 : (runProg 6 (evenMask 217) (s40265,get4 s40265 0) p40265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h72 h76 h80 h92 h102 h103 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40265 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,Z6804,(R u1 Z3 1)⟩,⟨(R Z983 u84 84),Z4414,Z7522,(R Z983 u84 84)⟩,⟨Z1659,Z5219,Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z6006,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z154,Z3637,Z6903,Z154⟩,⟨Z1142,(R Z4604 u102 102),Z7644,Z1142⟩,⟨Z1848,Z5441,Z1848,Z1848⟩,⟨(R u120 Z2671 120),Z6200,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z406,Z3854,Z7083,Z406⟩,⟨Z1307,(R Z4815 u72 72),Z7789,Z1307⟩,⟨(R u109 Z2110 109),Z5566,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2959,Z6454,Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4151,(R Z7250 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z5088,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2310 45),(R Z5723 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3072,Z6616,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,Z6823,(R u65 Z28 65)⟩,⟨(R u20 Z1001 20),Z4464,(R Z7547 u108 108),(R u20 Z1001 20)⟩,⟨Z1736,Z5242,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6052,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z249,Z3691,Z6951,Z249⟩,⟨Z1171,Z4675,Z7676,Z1171⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5474 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2764 120),(R Z6252 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z482 u12 12),Z3954,Z7105,(R Z482 u12 12)⟩,⟨Z1351,(R Z4836 u72 72),Z7840,Z1351⟩,⟨Z2158,Z5603,Z2158,Z2158⟩,⟨Z2987,Z6488,Z2987,Z2987⟩⟩,⟨⟨Z722,Z4202,Z7316,Z722⟩,⟨(R u93 Z1498 93),Z5109,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z5768,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3206 u128 128),Z6674,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,Z6843,(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),(R Z4520 u102 102),(R Z7578 u92 92),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),Z5266,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2558 113),Z6078,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z303,Z3741,Z6979,Z303⟩,⟨Z1197,(R Z4755 u72 72),(R Z7710 u92 92),Z1197⟩,⟨Z1949,Z5510,Z1949,Z1949⟩,⟨(R u103 Z2829 103),Z6366,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z504,(R Z4012 u72 72),(R Z7138 u108 108),Z504⟩,⟨Z1380,(R (R Z4859 u72 72) u102 102),Z1380,Z1380⟩,⟨Z2199,Z5650,Z2199,Z2199⟩,⟨Z3023,(R Z6528 u92 92),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4318,Z7375,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1530 93),Z5141,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2362 109),(R Z5808 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3317,Z6721,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3577,(R Z6863 u108 108),(R u1 Z102 1)⟩,⟨Z1119,Z4548,Z7607,Z1119⟩,⟨Z1825,Z5304,Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z6138,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3811,Z7011,(R Z347 u72 72)⟩,⟨(R u120 Z1231 120),(R Z4777 u72 72),(R Z7749 u108 108),(R u120 Z1231 120)⟩,⟨(R u103 Z2029 103),Z5535,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6414,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4040 u72 72),Z7207,(R u76 Z547 76)⟩,⟨Z1412,(R Z4891 u72 72),Z1412,Z1412⟩,⟨Z2243,Z5688,Z2243,Z2243⟩,⟨Z3055,Z6572,Z3055,Z3055⟩⟩,⟨⟨Z926,Z4359,Z7503,Z926⟩,⟨(R u29 Z1567 29),Z5176,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2440,Z5968,Z2440,Z2440⟩,⟨Z3353,Z6745,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3424,Z6809,(R u1 Z11 1)⟩,⟨Z988,Z4426,Z7527,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5225,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z6014,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3644,(R Z6910 u108 108),(R u76 Z182 76)⟩,⟨Z1146,(R Z4615 u102 102),Z7650,Z1146⟩,⟨Z1856,Z5454,Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z6208 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,Z7087,(R u65 Z440 65)⟩,⟨Z1321,(R Z4820 u72 72),(R Z7800 u108 108),Z1321⟩,⟨(R u109 Z2122 109),Z5572,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2969,Z6462,Z2969,Z2969⟩⟩,⟨⟨Z671,Z4163,(R Z7273 u108 108),Z671⟩,⟨(R u93 Z1486 93),(R Z5093 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z5736,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z6632 u108 108),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z6829 u92 92),(R u65 Z34 65)⟩,⟨(R u20 Z1005 20),Z4492,Z7554,(R u20 Z1005 20)⟩,⟨Z1754,Z5248,Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R Z6058 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3715,Z6956,Z267⟩,⟨Z1177,Z4698,(R (R Z7690 u92 92) u108 108),Z1177⟩,⟨Z1927,(R Z5479 u102 102),Z1927,Z1927⟩,⟨(R u120 Z2775 120),Z6270,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z488 76),(R Z3990 u72 72),(R Z7111 u108 108),(R u76 Z488 76)⟩,⟨(R Z1355 u92 92),(R Z4842 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2171,Z5614,Z2171,Z2171⟩,⟨Z2991,(R Z6500 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R Z748 u16 16),Z4215,Z7326,(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5116,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z5776,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6682,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,Z6848,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z4531,(R Z7582 u92 92),(R u93 Z1083 93)⟩,⟨Z1800,Z5275,Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z6086,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z314,Z3761,(R (R Z6985 u92 92) u108 108),Z314⟩,⟨Z1201,(R (R Z4759 u72 72) u102 102),(R Z7718 u92 92),Z1201⟩,⟨(R u103 Z2009 103),Z5515,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2870 120),(R Z6374 u108 108),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z525,(R Z4022 u72 72),Z7149,Z525⟩,⟨Z1386,(R Z4865 u72 72),Z1386,Z1386⟩,⟨Z2212,Z5657,Z2212,Z2212⟩,⟨Z3034,Z6540,Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4328,Z7489,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1534 93),Z5146,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z5841,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3321,Z6725,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,(R Z6867 u108 108),(R u65 Z116 65)⟩,⟨Z1124,Z4563,Z7620,Z1124⟩,⟨Z1829,Z5419,Z1829,Z1829⟩,⟨(R u113 Z2616 113),Z6150,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z359,Z3818,(R Z7020 u108 108),Z359⟩,⟨Z1254,(R Z4782 u72 72),Z7754,Z1254⟩,⟨Z2045,Z5540,Z2045,Z2045⟩,⟨(R Z2916 u61 61),(R Z6422 u108 108),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z554,Z4123,Z7213,Z554⟩,⟨(R u20 Z1418 20),(R Z4901 u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2248,Z5700,Z2248,Z2248⟩,⟨Z3060,Z6580,Z3060,Z3060⟩⟩,⟨⟨(R Z931 u84 84),Z4364,Z7507,(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),Z5184,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2457 u16 16),Z5982,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,(R Z6753 u92 92),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,Z6813,(R u65 Z20 65)⟩,⟨(R u20 Z993 20),(R Z4435 u102 102),Z7533,(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5230,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z6030,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3651,(R Z6921 u92 92),(R u1 Z207 1)⟩,⟨Z1154,Z4652,(R Z7660 u108 108),Z1154⟩,⟨(R Z1865 u108 108),Z5459,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2731,Z6216,Z2731,Z2731⟩⟩,⟨⟨Z459,Z3876,Z7093,Z459⟩,⟨Z1328,(R Z4826 u72 72),Z7810,Z1328⟩,⟨Z2140,Z5579,Z2140,Z2140⟩,⟨Z2975,Z6470,Z2975,Z2975⟩⟩,⟨⟨(R Z695 u16 16),Z4172,Z7307,(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),Z5099,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z5744,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6644 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R Z6833 u92 92),(R u1 Z39 1)⟩,⟨(R u20 Z1009 20),Z4502,(R Z7567 u92 92),(R u20 Z1009 20)⟩,⟨Z1762,Z5255,Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6066,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3725,Z6963,(R Z294 u72 72)⟩,⟨Z1182,Z4703,(R Z7695 u92 92),Z1182⟩,⟨Z1936,Z5492,Z1936,Z1936⟩,⟨(R u63 Z2802 63),Z6284,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z3998 u72 72),(R Z7120 u92 92),(R u76 Z496 76)⟩,⟨(R Z1359 u92 92),(R Z4847 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2184 u108 108),(R Z5622 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2996,(R (R Z6508 u92 92) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z758 80),Z4235,(R Z7343 u92 92),(R u80 Z758 80)⟩,⟨(R u29 Z1506 29),Z5124,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z5786,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z6694,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z6852,Z88⟩,⟨Z1096,Z4535,(R Z7586 u92 92),Z1096⟩,⟨Z1815,(R Z5283 u102 102),Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6096,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3767,(R Z6989 u92 92),(R Z323 u39 39)⟩,⟨(R u20 Z1206 20),(R Z4765 u72 72),(R Z7734 u108 108),(R u20 Z1206 20)⟩,⟨(R u103 Z2019 103),Z5521,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2878 120),Z6386,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4028 u72 72),(R Z7156 u108 108),(R Z536 u12 12)⟩,⟨Z1404,(R (R Z4871 u72 72) u102 102),Z1404,Z1404⟩,⟨Z2233,Z5666,Z2233,Z2233⟩,⟨(R Z3046 u127 127),Z6546,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4335 u102 102),Z7493,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5155,Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z5855,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3326,Z6734,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z6887,(R u65 Z126 65)⟩,⟨Z1132,Z4579,(R Z7635 u92 92),Z1132⟩,⟨Z1833,Z5424,Z1833,Z1833⟩,⟨(R u20 Z2648 20),Z6180,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z366,Z3824,Z7041,Z366⟩,⟨(R u29 Z1266 29),(R Z4803 u72 72),Z7770,(R u29 Z1266 29)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5546,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2933 113),Z6430,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z564,Z4134,Z7219,Z564⟩,⟨Z1426,Z5061,Z1426,Z1426⟩,⟨Z2259,Z5711,Z2259,Z2259⟩,⟨(R u64 Z3064 64),Z6592,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z936,Z4384,(R Z7512 u92 92),Z936⟩,⟨(R u93 Z1593 93),Z5209,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z5990,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,(R Z6795 u92 92),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,Z6819,(R u65 Z24 65)⟩,⟨(R u20 Z997 20),Z4450,Z7542,(R u20 Z997 20)⟩,⟨Z1730,Z5237,Z1730,Z1730⟩,⟨(R u113 Z2518 113),Z6045,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,Z6947,(R u65 Z232 65)⟩,⟨Z1164,Z4664,(R Z7668 u108 108),Z1164⟩,⟨(R Z1870 u108 108),Z5466,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2754,Z6244,Z2754,Z2754⟩⟩,⟨⟨Z476,Z3880,Z7099,Z476⟩,⟨Z1333,(R Z4831 u72 72),(R Z7823 u108 108),Z1333⟩,⟨Z2151,Z5598,Z2151,Z2151⟩,⟨Z2983,Z6478,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z711 80),Z4183,Z7311,(R u80 Z711 80)⟩,⟨(R u93 Z1494 93),Z5104,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z5755 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3169 64),Z6658,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,Z6839,(R u1 Z45 1)⟩,⟨Z1042,Z4515,Z7572,Z1042⟩,⟨(R Z1787 u39 39),Z5261,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),Z6072,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3733,Z6974,(R Z298 u102 102)⟩,⟨Z1192,Z4724,(R (R Z7705 u92 92) u108 108),Z1192⟩,⟨Z1945,Z5500,Z1945,Z1945⟩,⟨(R u120 Z2817 120),(R Z6357 u92 92),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4007 u72 72),(R Z7126 u92 92),(R u76 Z500 76)⟩,⟨Z1368,(R Z4853 u72 72),Z1368,Z1368⟩,⟨Z2189,Z5638,Z2189,Z2189⟩,⟨(R u63 Z3005 63),(R Z6516 u92 92),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4247,(R Z7351 u92 92),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1510 29),Z5133,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),(R Z5800 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3276 64),Z6717,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3569,Z6857,(R u1 Z92 1)⟩,⟨Z1114,Z4543,Z7594,Z1114⟩,⟨Z1821,Z5296,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6122,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3794,Z7001,Z343⟩,⟨(R u20 Z1213 20),(R Z4771 u72 72),Z7742,(R u20 Z1213 20)⟩,⟨(R u103 Z2025 103),Z5529,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6406 u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4032 u72 72),Z7203,(R u76 Z543 76)⟩,⟨(R Z1408 u92 92),(R Z4884 u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2238 u108 108),(R Z5674 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3051 u127 127),Z6556,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u20 Z895 20),Z4350,Z7498,(R u20 Z895 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5162 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5958,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3335,Z6738,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z6891,(R u65 Z130 65)⟩,⟨Z1137,(R Z4593 u102 102),(R Z7639 u92 92),Z1137⟩,⟨Z1837,Z5429,Z1837,Z1837⟩,⟨Z2662,Z6188,Z2662,Z2662⟩⟩,⟨⟨(R Z375 u16 16),Z3843,Z7056,(R Z375 u16 16)⟩,⟨(R u93 Z1287 93),(R Z4808 u72 72),(R Z7777 u108 108),(R u93 Z1287 93)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z5553 u102 102),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2946,Z6440,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4143,(R Z7238 u92 92),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1469 29),Z5067,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),(R Z5718 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3068,Z6606,Z3068,Z3068⟩⟩,⟨⟨Z979,Z4402,(R Z7516 u92 92),Z979⟩,⟨(R Z1627 u16 16),(R Z5213 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2498 49),Z5998,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3395,(R Z6799 u108 108),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,Z6806,(R u1 Z5 1)⟩,⟨(R Z984 u84 84),Z4415,Z7523,(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5220,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z6008,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3639,Z6905,(R u20 Z160 20)⟩,⟨Z1143,(R Z4611 u102 102),(R Z7645 u108 108),Z1143⟩,⟨Z1850,Z5443,Z1850,Z1850⟩,⟨(R Z2678 u84 84),Z6202,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3855,(R Z7084 u92 92),(R u1 Z408 1)⟩,⟨Z1309,(R Z4816 u72 72),(R Z7797 u108 108),Z1309⟩,⟨(R u109 Z2115 109),Z5567,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2962,Z6456,Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4154 u102 102),Z7252,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5089,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5732,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3080,Z6620,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,Z6824,(R u65 Z29 65)⟩,⟨(R u20 Z1002 20),Z4470,(R Z7548 u108 108),(R u20 Z1002 20)⟩,⟨Z1737,Z5244,Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z6053,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3707,(R Z6952 u108 108),Z261⟩,⟨Z1172,Z4676,Z7680,Z1172⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5475 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,Z6256,Z2769,Z2769⟩⟩,⟨⟨(R Z483 u12 12),(R Z3978 u72 72),(R Z7107 u92 92),(R Z483 u12 12)⟩,⟨Z1352,(R Z4838 u72 72),Z7844,Z1352⟩,⟨Z2159,Z5605,Z2159,Z2159⟩,⟨Z2988,(R Z6494 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z724,Z4206,Z7318,Z724⟩,⟨(R u93 Z1499 93),Z5110,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z5769,Z2329,Z2329⟩,⟨(R Z3207 u128 128),Z6676,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,Z6844,(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4526,(R Z7579 u92 92),(R u93 Z1076 93)⟩,⟨(R u103 Z1797 103),Z5270,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2574,Z6080,Z2574,Z2574⟩⟩,⟨⟨Z305,Z3756,(R Z6982 u92 92),Z305⟩,⟨Z1198,(R Z4756 u72 72),(R (R Z7712 u92 92) u108 108),Z1198⟩,⟨Z1950,Z5511,Z1950,Z1950⟩,⟨(R u103 Z2832 103),Z6368,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z510,(R (R Z4014 u72 72) u102 102),Z7139,Z510⟩,⟨Z1381,(R Z4861 u72 72),Z1381,Z1381⟩,⟨Z2209,Z5653,Z2209,Z2209⟩,⟨Z3028,Z6534,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4322,(R Z7379 u108 108),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1531 93),Z5142,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),(R Z5809 u102 102),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,Z6722,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3582,(R Z6864 u108 108),(R u1 Z103 1)⟩,⟨Z1120,(R Z4553 u102 102),(R Z7612 u108 108),Z1120⟩,⟨Z1826,Z5305,Z1826,Z1826⟩,⟨(R u113 Z2613 113),(R Z6144 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z3813,Z7013,Z354⟩,⟨(R u120 Z1236 120),(R Z4778 u72 72),(R Z7750 u108 108),(R u120 Z1236 120)⟩,⟨Z2030,Z5536,Z2030,Z2030⟩,⟨(R (R u120 Z2892 120) u128 128),Z6416,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4042 u72 72),(R Z7208 u108 108),(R u76 Z548 76)⟩,⟨Z1414,(R Z4892 u72 72),Z1414,Z1414⟩,⟨Z2244,Z5690,Z2244,Z2244⟩,⟨(R u64 Z3057 64),(R Z6574 u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z927,Z4360,Z7504,Z927⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5178,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u64 Z2441 64),Z5974,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3355,Z6750,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,Z6810,(R u1 Z15 1)⟩,⟨(R u20 Z990 20),Z4427,Z7529,(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5226 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z6016,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3645,Z6911,(R (R Z190 u72 72) u84 84)⟩,⟨Z1147,(R Z4616 u102 102),Z7652,Z1147⟩,⟨Z1857,(R Z5455 u102 102),Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z6210,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R Z7088 u108 108),(R u65 Z441 65)⟩,⟨Z1322,(R Z4821 u72 72),(R Z7801 u108 108),Z1322⟩,⟨(R u109 Z2128 109),Z5574,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2970,Z6464,Z2970,Z2970⟩⟩,⟨⟨(R Z692 u16 16),Z4167,(R Z7274 u108 108),(R Z692 u16 16)⟩,⟨(R u93 Z1487 93),Z5095,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z5738,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6634 u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R Z6830 u92 92),Z35⟩,⟨(R u20 Z1006 20),Z4494,Z7555,(R u20 Z1006 20)⟩,⟨(R Z1759 u102 102),(R Z5249 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2530 49),(R Z6060 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3716,Z6959,Z270⟩,⟨Z1179,Z4699,(R Z7691 u92 92),Z1179⟩,⟨Z1928,Z5488,Z1928,Z1928⟩,⟨Z2778,Z6272,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z489 76),(R Z3991 u72 72),Z7112,(R u76 Z489 76)⟩,⟨(R Z1356 u92 92),(R Z4843 u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2180,Z5615,Z2180,Z2180⟩,⟨Z2993,(R Z6502 u92 92),Z2993,Z2993⟩⟩,⟨⟨Z750,Z4216,(R Z7332 u92 92),Z750⟩,⟨(R u29 Z1503 29),(R Z5118 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z5777,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6684,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,(R Z6849 u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),Z4532,(R Z7583 u92 92),(R u93 Z1088 93)⟩,⟨(R u103 Z1808 103),(R Z5278 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),Z6090,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z317,Z3763,(R Z6986 u92 92),Z317⟩,⟨(R u20 Z1202 20),(R Z4761 u72 72),(R Z7720 u92 92),(R u20 Z1202 20)⟩,⟨(R u103 Z2010 103),Z5516,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2872 120),Z6378,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z531,(R Z4023 u72 72),Z7150,Z531⟩,⟨Z1400,(R Z4866 u72 72),Z1400,Z1400⟩,⟨Z2229,Z5658,Z2229,Z2229⟩,⟨Z3035,(R Z6541 u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4332,(R Z7490 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5148 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5844,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3323,Z6726,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z6869,(R u65 Z117 65)⟩,⟨Z1125,Z4567,Z7625,Z1125⟩,⟨Z1830,Z5420,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z6154,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,Z3820,Z7029,Z360⟩,⟨(R u29 Z1255 29),(R Z4799 u72 72),Z7756,(R u29 Z1255 29)⟩,⟨Z2048,(R Z5542 u102 102),Z2048,Z2048⟩,⟨(R u113 Z2921 113),(R Z6424 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4130,Z7215,Z555⟩,⟨Z1420,Z5058,Z1420,Z1420⟩,⟨Z2253,Z5705,Z2253,Z2253⟩,⟨Z3061,Z6582,Z3061,Z3061⟩⟩,⟨⟨(R Z932 u84 84),Z4370,Z7508,(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),Z5185,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2470 80),Z5984,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3375,Z6766,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z6815,(R u65 Z21 65)⟩,⟨(R u20 Z994 20),Z4443,(R Z7539 u108 108),(R u20 Z994 20)⟩,⟨Z1712,Z5232,Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z6032,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3671,Z6924,(R u65 Z221 65)⟩,⟨Z1155,Z4655,Z7661,Z1155⟩,⟨(R Z1866 u108 108),Z5461,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2734,Z6220,Z2734,Z2734⟩⟩,⟨⟨Z465,Z3877,Z7095,Z465⟩,⟨Z1329,(R Z4827 u72 72),(R Z7818 u108 108),Z1329⟩,⟨Z2145,Z5584,Z2145,Z2145⟩,⟨Z2976,Z6472,Z2976,Z2976⟩⟩,⟨⟨Z696,Z4179,Z7308,Z696⟩,⟨(R u93 Z1491 93),Z5100,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z5745,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6648 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R Z6834 u92 92),(R u1 Z40 1)⟩,⟨(R u20 Z1010 20),Z4506,Z7568,(R u20 Z1010 20)⟩,⟨(R Z1763 u102 102),Z5256,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2551 113),Z6068,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3726,Z6965,(R (R Z295 u72 72) u102 102)⟩,⟨Z1184,Z4704,(R (R Z7698 u92 92) u108 108),Z1184⟩,⟨Z1937,Z5494,Z1937,Z1937⟩,⟨(R u63 Z2805 63),Z6350,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u76 Z497 76),(R Z3999 u72 72),(R (R Z7121 u92 92) u108 108),(R u76 Z497 76)⟩,⟨Z1360,(R Z4849 u72 72),Z1360,Z1360⟩,⟨(R Z2185 u108 108),(R Z5623 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,(R Z6510 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z776,Z4236,(R Z7344 u92 92),Z776⟩,⟨(R u29 Z1507 29),Z5125,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z5796 u102 102),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6696,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,Z6853,(R u1 Z89 1)⟩,⟨Z1107,Z4536,Z7588,Z1107⟩,⟨Z1818,Z5292,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6108,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,Z3773,(R Z6990 u92 92),Z340⟩,⟨(R u20 Z1207 20),(R Z4766 u72 72),Z7735,(R u20 Z1207 20)⟩,⟨(R u103 Z2021 103),Z5522,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2879 120),Z6388,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4029 u72 72),Z7165,(R u76 Z539 76)⟩,⟨Z1405,(R (R Z4873 u72 72) u102 102),Z1405,Z1405⟩,⟨Z2235,Z5667,Z2235,Z2235⟩,⟨(R Z3047 u127 127),Z6548,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4336 u102 102),(R Z7494 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5158 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5866,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3327,Z6735,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z6888,(R u65 Z127 65)⟩,⟨Z1133,Z4580,(R (R Z7636 u92 92) u108 108),Z1133⟩,⟨Z1834,Z5425,Z1834,Z1834⟩,⟨(R Z2649 u56 56),Z6182,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z369,Z3825,(R Z7042 u92 92),Z369⟩,⟨(R u29 Z1267 29),(R (R Z4804 u72 72) u102 102),Z7771,(R u29 Z1267 29)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5548,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u113 Z2934 113),Z6432,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4135,Z7221,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u20 Z1428 20),Z5062,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R Z2266 u12 12),Z5712,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 Z3065 64),Z6596,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u20 Z941 20),Z4394,(R Z7513 u92 92),(R u20 Z941 20)⟩,⟨(R Z1604 u127 127),Z5210,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2491 49),Z5992,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3386,Z6796,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,Z6820,(R u65 Z25 65)⟩,⟨(R u20 Z998 20),Z4451,Z7543,(R u20 Z998 20)⟩,⟨Z1733,(R Z5238 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2519 113),Z6046,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3679,(R Z6948 u92 92),(R u65 Z233 65)⟩,⟨Z1167,Z4666,(R Z7669 u108 108),Z1167⟩,⟨Z1871,Z5467,Z1871,Z1871⟩,⟨(R Z2755 u56 56),Z6246,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z478,Z3881,(R Z7100 u108 108),Z478⟩,⟨Z1341,(R Z4832 u72 72),(R Z7825 u108 108),Z1341⟩,⟨Z2152,(R Z5599 u102 102),Z2152,Z2152⟩,⟨Z2984,Z6480,Z2984,Z2984⟩⟩,⟨⟨(R u80 Z712 80),Z4184,Z7312,(R u80 Z712 80)⟩,⟨(R u93 Z1495 93),Z5105,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),(R Z5756 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3183 u61 61),Z6660,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3514,Z6840,(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4516,Z7573,(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),Z5262,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6073 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3735,(R Z6975 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨Z1193,(R Z4751 u72 72),(R Z7706 u92 92),Z1193⟩,⟨Z1946,Z5501,Z1946,Z1946⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6358 u92 92),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4008 u72 72),Z7129,(R u76 Z501 76)⟩,⟨Z1369,(R Z4854 u72 72),Z1369,Z1369⟩,⟨Z2193,Z5640,Z2193,Z2193⟩,⟨(R u63 Z3006 63),(R Z6518 u92 92),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4248,(R Z7355 u108 108),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1527 93),Z5136,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),(R Z5802 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3277 64),Z6718,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,Z6858,(R u1 Z99 1)⟩,⟨Z1116,Z4544,(R Z7598 u108 108),Z1116⟩,⟨Z1822,Z5298,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z6126 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3795,(R Z7002 u108 108),(R u103 Z344 103)⟩,⟨Z1215,(R Z4773 u72 72),Z7743,Z1215⟩,⟨(R u103 Z2026 103),Z5530,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6408 u92 92),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4037 u72 72),(R Z7204 u92 92),(R u76 Z544 76)⟩,⟨(R Z1409 u92 92),(R Z4886 u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2239 u108 108),(R Z5675 u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3052,Z6560,Z3052,Z3052⟩⟩,⟨⟨(R u20 Z896 20),Z4351,Z7499,(R u20 Z896 20)⟩,⟨(R u29 Z1564 29),(R Z5163 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z5960,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3337,Z6740,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z6893,Z139⟩,⟨Z1139,(R Z4595 u102 102),(R Z7640 u92 92),Z1139⟩,⟨Z1838,Z5432,Z1838,Z1838⟩,⟨(R u120 Z2665 120),(R Z6190 u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z377 u16 16),Z3848,(R Z7057 u92 92),(R Z377 u16 16)⟩,⟨(R u93 Z1292 93),(R Z4810 u72 72),(R Z7778 u108 108),(R u93 Z1292 93)⟩,⟨(R u120 Z2073 120),(R Z5554 u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2947,Z6444,Z2947,Z2947⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4146,(R Z7240 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1470 29),Z5068,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R Z5719 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3069 64),Z6608,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z980,Z4403,(R Z7517 u92 92),Z980⟩,⟨(R u80 Z1640 80),Z5215,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2499 49),Z6000,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3397,Z6800,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,(R Z6807 u92 92),(R u1 Z6 1)⟩,⟨(R Z985 u84 84),Z4416,(R Z7524 u108 108),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5222,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z6010,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3641,(R Z6906 u92 92),(R Z163 u12 12)⟩,⟨Z1144,(R Z4612 u102 102),Z7647,Z1144⟩,⟨Z1851,Z5449,Z1851,Z1851⟩,⟨(R u49 Z2682 49),Z6204,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3856,Z7085,(R u1 Z420 1)⟩,⟨Z1310,(R (R Z4817 u72 72) u102 102),(R Z7798 u108 108),Z1310⟩,⟨(R u109 Z2116 109),Z5569,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,Z6458,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4155 u102 102),(R Z7258 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z5090,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z5733,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6624,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,Z6826,(R u65 Z30 65)⟩,⟨(R u20 Z1003 20),Z4471,(R Z7550 u108 108),(R u20 Z1003 20)⟩,⟨Z1752,Z5245,Z1752,Z1752⟩,⟨(R u49 Z2525 49),Z6054,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z262,Z3708,Z6953,Z262⟩,⟨Z1173,Z4686,(R Z7688 u92 92),Z1173⟩,⟨(R u109 Z1917 109),(R Z5476 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2771 120),Z6264,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z485 u12 12),(R Z3979 u72 72),Z7108,(R Z485 u12 12)⟩,⟨Z1353,(R Z4839 u72 72),Z1353,Z1353⟩,⟨Z2161,Z5606,Z2161,Z2161⟩,⟨Z2989,(R Z6496 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R Z745 u16 16),Z4210,Z7320,(R Z745 u16 16)⟩,⟨Z1500,Z5112,Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z5771,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3208 u128 128),Z6678,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3530,Z6845,(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4527,(R Z7580 u92 92),(R u93 Z1077 93)⟩,⟨(R u103 Z1798 103),Z5272,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2575,Z6082,Z2575,Z2575⟩⟩,⟨⟨Z306,Z3758,(R Z6983 u92 92),Z306⟩,⟨Z1199,(R Z4757 u72 72),(R (R Z7714 u92 92) u108 108),Z1199⟩,⟨(R u103 Z2004 103),(R Z5512 u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2867 120),Z6370,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z512,(R (R Z4015 u72 72) u102 102),(R Z7145 u108 108),Z512⟩,⟨Z1382,(R Z4862 u72 72),Z1382,Z1382⟩,⟨Z2210,(R Z5654 u102 102),Z2210,Z2210⟩,⟨Z3029,Z6536,Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4326,(R Z7380 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),Z5143,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2381 u102 102),(R Z5814 u102 102),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3319,Z6723,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R Z6865 u108 108),(R u1 Z104 1)⟩,⟨Z1121,(R Z4554 u102 102),(R Z7614 u108 108),Z1121⟩,⟨Z1827,Z5310,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z6146,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z356,Z3816,Z7014,Z356⟩,⟨(R u120 Z1242 120),(R Z4779 u72 72),(R Z7751 u108 108),(R u120 Z1242 120)⟩,⟨Z2041,Z5537,Z2041,Z2041⟩,⟨Z2893,Z6418,Z2893,Z2893⟩⟩,⟨⟨Z550,(R Z4043 u72 72),Z7209,Z550⟩,⟨(R u20 Z1415 20),(R Z4895 u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2245,Z5693,Z2245,Z2245⟩,⟨(R u64 Z3058 64),(R Z6576 u108 108),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z928,Z4362,(R Z7505 u108 108),Z928⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5180,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u64 Z2447 64),Z5978,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3357,Z6751,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R Z6811 u108 108),(R u1 Z18 1)⟩,⟨(R u20 Z991 20),Z4428,Z7531,(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5228,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z6020,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3647,Z6914,Z194⟩,⟨Z1148,Z4650,(R Z7653 u108 108),Z1148⟩,⟨Z1860,Z5457,Z1860,Z1860⟩,⟨(R u113 Z2714 113),Z6212,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,Z7089,(R u65 Z447 65)⟩,⟨Z1323,(R Z4823 u72 72),Z7803,Z1323⟩,⟨Z2133,Z5575,Z2133,Z2133⟩,⟨Z2972,(R Z6466 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R Z693 u16 16),Z4170,(R Z7275 u108 108),(R Z693 u16 16)⟩,⟨(R u93 Z1488 93),Z5096,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z5740,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z6636 u108 108),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R Z6831 u92 92),(R u1 Z36 1)⟩,⟨(R u20 Z1007 20),Z4495,Z7559,(R u20 Z1007 20)⟩,⟨(R Z1760 u102 102),Z5252,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2532 49),Z6062,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z3718,(R Z6960 u92 92),Z281⟩,⟨Z1180,Z4700,(R Z7692 u92 92),Z1180⟩,⟨Z1930,Z5489,Z1930,Z1930⟩,⟨(R Z2785 u102 102),Z6274,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z491,(R Z3992 u72 72),Z7113,Z491⟩,⟨(R Z1357 u92 92),(R Z4844 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2182,(R Z5619 u102 102),Z2182,Z2182⟩,⟨Z2994,(R Z6504 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u80 Z755 80),Z4227,(R Z7336 u108 108),(R u80 Z755 80)⟩,⟨(R u29 Z1504 29),Z5120,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z5780,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6690,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z6850,(R u65 Z71 65)⟩,⟨Z1091,Z4533,(R Z7584 u92 92),Z1091⟩,⟨(R u103 Z1809 103),(R Z5280 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),Z6092,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z321,Z3764,(R Z6987 u92 92),Z321⟩,⟨Z1203,(R Z4762 u72 72),(R Z7725 u92 92),Z1203⟩,⟨(R u103 Z2013 103),Z5518,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2873 120),Z6380,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4024 u72 72),(R Z7152 u108 108),(R Z533 u12 12)⟩,⟨Z1401,(R (R Z4869 u72 72) u102 102),Z1401,Z1401⟩,⟨Z2230,Z5660,Z2230,Z2230⟩,⟨Z3041,(R Z6542 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4333 u102 102),Z7491,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1536 93),Z5150,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),Z5845,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3324,Z6729,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,Z6871,(R u65 Z118 65)⟩,⟨Z1127,Z4571,(R Z7633 u92 92),Z1127⟩,⟨Z1831,Z5421,Z1831,Z1831⟩,⟨Z2626,Z6156,Z2626,Z2626⟩⟩,⟨⟨Z363,Z3821,Z7039,Z363⟩,⟨(R u29 Z1260 29),(R Z4800 u72 72),Z7761,(R u29 Z1260 29)⟩,⟨(R (R Z2051 u39 39) u56 56),Z5544,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u113 Z2927 113),Z6426,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4131,(R Z7216 u92 92),Z556⟩,⟨(R u20 Z1422 20),Z5059,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2254,(R Z5708 u102 102),Z2254,Z2254⟩,⟨Z3062,Z6584,Z3062,Z3062⟩⟩,⟨⟨(R Z933 u84 84),Z4374,Z7509,(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),Z5190,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2476 80),(R Z5986 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3382,Z6793,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z6816,(R u65 Z22 65)⟩,⟨(R u20 Z995 20),Z4444,Z7540,(R u20 Z995 20)⟩,⟨Z1723,Z5233,Z1723,Z1723⟩,⟨(R u113 Z2516 113),Z6034,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3672,(R Z6925 u108 108),(R u65 Z226 65)⟩,⟨Z1158,Z4656,Z7662,Z1158⟩,⟨(R Z1868 u108 108),Z5462,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2742,Z6238,Z2742,Z2742⟩⟩,⟨⟨Z466,Z3878,(R Z7096 u92 92),Z466⟩,⟨Z1330,(R Z4828 u72 72),(R Z7820 u108 108),Z1330⟩,⟨Z2146,Z5591,Z2146,Z2146⟩,⟨Z2978,Z6474,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z708 80),Z4180,(R Z7309 u92 92),(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),Z5102,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z5750,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6654,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R Z6836 u92 92),(R u1 Z42 1)⟩,⟨(R u20 Z1014 20),Z4508,Z7570,(R u20 Z1014 20)⟩,⟨Z1765,Z5258,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6069,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3729,(R Z6971 u92 92),(R (R Z296 u72 72) u102 102)⟩,⟨Z1186,Z4722,(R Z7699 u92 92),Z1186⟩,⟨Z1940,Z5496,Z1940,Z1940⟩,⟨(R (R Z2810 u39 39) u56 56),Z6354,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4002 u72 72),(R Z7122 u92 92),(R u76 Z498 76)⟩,⟨Z1362,(R (R Z4850 u72 72) u102 102),Z1362,Z1362⟩,⟨(R Z2186 u108 108),Z5633,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2998,(R Z6512 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4243,(R Z7345 u92 92),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1508 29),Z5127,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),(R Z5797 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z6704,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,Z6854,(R u1 Z90 1)⟩,⟨Z1108,Z4541,(R Z7590 u108 108),Z1108⟩,⟨Z1819,Z5293,Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z6118,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3774,Z6993,(R u103 Z341 103)⟩,⟨Z1209,(R Z4769 u72 72),Z7739,Z1209⟩,⟨(R u103 Z2022 103),Z5526,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2882 120),Z6402,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4030 u72 72),Z7174,(R u76 Z541 76)⟩,⟨Z1406,(R (R Z4874 u72 72) u102 102),Z1406,Z1406⟩,⟨(R Z2236 u108 108),Z5669,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3048 u127 127),Z6550,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z883,Z4342,Z7495,Z883⟩,⟨(R u29 Z1555 29),(R Z5159 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z5954,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,Z6736,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z6889,(R u65 Z128 65)⟩,⟨Z1134,Z4583,(R Z7637 u92 92),Z1134⟩,⟨Z1835,Z5426,Z1835,Z1835⟩,⟨(R u120 Z2659 120),Z6184,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z372,Z3830,Z7054,Z372⟩,⟨(R u93 Z1281 93),(R Z4806 u72 72),Z7774,(R u93 Z1281 93)⟩,⟨(R u103 Z2061 103),Z5549,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2939 113),Z6434,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4138,(R Z7227 u92 92),(R u76 Z593 76)⟩,⟨(R u20 Z1431 20),(R Z5064 u102 102),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R Z2267 u12 12),Z5714,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3066,(R Z6602 u108 108),Z3066,Z3066⟩⟩,⟨⟨(R u20 Z945 20),Z4396,(R Z7514 u92 92),(R u20 Z945 20)⟩,⟨Z1606,Z5211,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z5994,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3392,Z6797,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,Z6821,(R u65 Z26 65)⟩,⟨(R u20 Z999 20),Z4452,Z7544,(R u20 Z999 20)⟩,⟨Z1734,Z5240,Z1734,Z1734⟩,⟨(R u113 Z2521 113),Z6048,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3689,Z6949,Z244⟩,⟨Z1169,Z4667,(R Z7671 u108 108),Z1169⟩,⟨(R u45 Z1879 45),Z5468,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2757 u56 56),Z6248,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z479,Z3882,Z7101,Z479⟩,⟨Z1342,(R Z4833 u72 72),(R Z7830 u108 108),Z1342⟩,⟨Z2156,Z5601,Z2156,Z2156⟩,⟨Z2985,Z6484,Z2985,Z2985⟩⟩,⟨⟨Z714,Z4194,(R Z7313 u108 108),Z714⟩,⟨(R u93 Z1496 93),(R Z5106 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),(R Z5758 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3202,Z6664,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R Z6841 u108 108),(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),(R Z4518 u102 102),Z7575,(R u29 Z1057 29)⟩,⟨Z1789,Z5263,Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R Z6074 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3737,Z6976,Z300⟩,⟨Z1195,(R Z4753 u72 72),(R Z7707 u92 92),Z1195⟩,⟨Z1947,Z5506,Z1947,Z1947⟩,⟨(R u120 Z2820 120),Z6362,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z502,(R Z4009 u72 72),(R Z7130 u108 108),Z502⟩,⟨Z1370,(R Z4856 u72 72),Z1370,Z1370⟩,⟨Z2197,Z5644,Z2197,Z2197⟩,⟨Z3009,(R Z6520 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4314,Z7362,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1528 93),Z5138,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),(R Z5804 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3280 64),Z6719,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,Z6860,(R u1 Z100 1)⟩,⟨Z1117,Z4546,(R Z7605 u108 108),Z1117⟩,⟨Z1823,Z5300,Z1823,Z1823⟩,⟨(R u113 Z2604 113),(R Z6128 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3799,(R Z7009 u108 108),(R u103 Z345 103)⟩,⟨(R u20 Z1218 20),(R Z4774 u72 72),Z7745,(R u20 Z1218 20)⟩,⟨(R u103 Z2027 103),Z5532,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2889 120),Z6410,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4038 u72 72),Z7205,(R u76 Z545 76)⟩,⟨(R Z1410 u92 92),(R Z4887 u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2240 u108 108),(R Z5677 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 Z3053 64),Z6564,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z900,Z4352,(R Z7501 u92 92),Z900⟩,⟨(R u29 Z1565 29),Z5173,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5964,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3351,(R Z6741 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R Z6894 u108 108),Z141⟩,⟨Z1140,(R Z4602 u102 102),(R Z7641 u92 92),Z1140⟩,⟨Z1845,(R Z5434 u102 102),Z1845,Z1845⟩,⟨(R u120 Z2666 120),(R Z6192 u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z378 u16 16),Z3850,Z7062,(R Z378 u16 16)⟩,⟨(R u93 Z1293 93),(R Z4811 u72 72),(R Z7779 u108 108),(R u93 Z1293 93)⟩,⟨Z2083,(R Z5556 u102 102),Z2083,Z2083⟩,⟨Z2952,(R Z6450 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4147,(R (R Z7241 u92 92) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),Z5070,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R Z5720 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3070 64),Z6610,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z981,Z4404,(R Z7519 u92 92),Z981⟩,⟨(R u80 Z1646 80),Z5216,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2501 49),(R Z6002 u108 108),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3399,Z6801,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3422,Z6808,(R u1 Z9 1)⟩,⟨(R Z986 u84 84),Z4422,Z7525,(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5224,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z6012,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3642,Z6909,(R u76 Z176 76)⟩,⟨Z1145,(R Z4614 u102 102),Z7649,Z1145⟩,⟨Z1854,Z5452,Z1854,Z1854⟩,⟨(R u49 Z2694 49),(R Z6206 u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7086,(R u65 Z434 65)⟩,⟨Z1316,(R Z4819 u72 72),(R Z7799 u108 108),Z1316⟩,⟨(R u109 Z2121 109),Z5570,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2967,Z6460,Z2967,Z2967⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4156 u102 102),Z7269,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5091,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z5735,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6630 u108 108),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z6827,(R u65 Z31 65)⟩,⟨(R u20 Z1004 20),Z4490,Z7552,(R u20 Z1004 20)⟩,⟨Z1753,Z5247,Z1753,Z1753⟩,⟨(R u49 Z2527 49),Z6056,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3710,Z6954,Z263⟩,⟨Z1175,Z4688,(R Z7689 u92 92),Z1175⟩,⟨Z1925,(R Z5478 u102 102),Z1925,Z1925⟩,⟨(R u120 Z2773 120),(R Z6268 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z486 76),(R Z3983 u72 72),Z7110,(R u76 Z486 76)⟩,⟨(R Z1354 u92 92),(R (R Z4840 u72 72) u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2162,Z5612,Z2162,Z2162⟩,⟨Z2990,(R Z6498 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z747 u16 16),Z4211,(R Z7321 u92 92),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),Z5113,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z5772,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,Z6680,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z6846,(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z4528,(R (R Z7581 u92 92) u108 108),(R u93 Z1082 93)⟩,⟨Z1799,Z5274,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6084,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z308,Z3759,(R Z6984 u92 92),Z308⟩,⟨Z1200,(R Z4758 u72 72),(R (R Z7716 u92 92) u108 108),Z1200⟩,⟨(R u103 Z2007 103),Z5514,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2869 120),Z6372,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z524,(R (R Z4016 u72 72) u102 102),Z7146,Z524⟩,⟨Z1383,(R Z4863 u72 72),Z1383,Z1383⟩,⟨Z2211,Z5656,Z2211,Z2211⟩,⟨Z3033,Z6538,Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4327,Z7390,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),Z5145,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z5840,Z2382,Z2382⟩,⟨Z3320,(R Z6724 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R Z6866 u108 108),(R u65 Z115 65)⟩,⟨Z1122,(R Z4556 u102 102),Z7618,Z1122⟩,⟨Z1828,Z5418,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6148,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,Z3817,(R Z7017 u108 108),Z357⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4781 u72 72),(R Z7752 u108 108),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2043,Z5539,Z2043,Z2043⟩,⟨(R u49 Z2895 49),Z6420,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,(R Z4044 u72 72),Z7211,Z551⟩,⟨Z1417,(R Z4896 u72 72),Z1417,Z1417⟩,⟨Z2247,Z5699,Z2247,Z2247⟩,⟨(R u64 Z3059 64),Z6578,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4363,Z7506,(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),Z5181,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2452 64),Z5980,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3359,Z6752,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3428,Z6812,(R u65 Z19 65)⟩,⟨(R u20 Z992 20),(R Z4434 u102 102),(R Z7532 u108 108),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5229,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z6024,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,Z6918,(R u1 Z195 1)⟩,⟨Z1152,Z4651,Z7654,Z1152⟩,⟨Z1863,Z5458,Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z6214,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z3875,Z7091,Z455⟩,⟨Z1327,(R Z4824 u72 72),Z7805,Z1327⟩,⟨Z2136,Z5578,Z2136,Z2136⟩,⟨Z2973,(R Z6468 u108 108),Z2973,Z2973⟩⟩,⟨⟨(R Z694 u16 16),Z4171,Z7285,(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),Z5097,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z5741,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z6640 u108 108),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R (R Z6832 u92 92) u108 108),(R u1 Z38 1)⟩,⟨(R u20 Z1008 20),Z4496,Z7562,(R u20 Z1008 20)⟩,⟨(R Z1761 u102 102),Z5253,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2549 113),Z6064,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z290,Z3719,Z6961,Z290⟩,⟨Z1181,Z4702,(R Z7693 u92 92),Z1181⟩,⟨Z1934,Z5491,Z1934,Z1934⟩,⟨Z2787,Z6280,Z2787,Z2787⟩⟩,⟨⟨Z492,(R Z3994 u72 72),(R Z7118 u92 92),Z492⟩,⟨Z1358,(R Z4846 u72 72),Z1358,Z1358⟩,⟨(R Z2183 u108 108),(R Z5620 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2995,(R (R Z6506 u92 92) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u80 Z756 80),Z4233,Z7341,(R u80 Z756 80)⟩,⟨(R u29 Z1505 29),Z5122,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z5781,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6692,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3538,Z6851,Z87⟩,⟨Z1095,Z4534,(R Z7585 u92 92),Z1095⟩,⟨(R u103 Z1810 103),(R Z5282 u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2587 49),Z6094,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3765,(R Z6988 u92 92),(R Z322 u39 39)⟩,⟨Z1204,(R Z4763 u72 72),Z7733,Z1204⟩,⟨(R u103 Z2016 103),Z5519,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2876 120),Z6382,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4025 u72 72),(R Z7154 u108 108),(R Z534 u12 12)⟩,⟨Z1403,(R (R Z4870 u72 72) u102 102),Z1403,Z1403⟩,⟨Z2232,Z5661,Z2232,Z2232⟩,⟨Z3045,(R Z6544 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4334 u102 102),Z7492,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1552,Z5152,Z1552,Z1552⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5850,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3325,Z6732,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,Z6876,(R u65 Z125 65)⟩,⟨Z1128,Z4572,(R Z7634 u92 92),Z1128⟩,⟨Z1832,(R Z5422 u102 102),Z1832,Z1832⟩,⟨Z2628,Z6178,Z2628,Z2628⟩⟩,⟨⟨Z365,Z3823,Z7040,Z365⟩,⟨(R u29 Z1261 29),(R Z4802 u72 72),(R Z7769 u108 108),(R u29 Z1261 29)⟩,⟨(R Z2052 u39 39),Z5545,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u113 Z2928 113),Z6428,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z4132,Z7217,Z557⟩,⟨(R u20 Z1424 20),Z5060,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2256,Z5710,Z2256,Z2256⟩,⟨(R u64 Z3063 64),Z6588,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z934,Z4378,Z7510,Z934⟩,⟨(R u93 Z1591 93),Z5208,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5988 u92 92),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3384,Z6794,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R Z6818 u92 92),(R u65 Z23 65)⟩,⟨(R u20 Z996 20),Z4447,Z7541,(R u20 Z996 20)⟩,⟨Z1729,Z5236,Z1729,Z1729⟩,⟨(R u113 Z2517 113),Z6036,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,Z6946,(R u65 Z227 65)⟩,⟨Z1161,Z4663,(R Z7667 u108 108),Z1161⟩,⟨(R Z1869 u108 108),(R Z5464 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2753,Z6242,Z2753,Z2753⟩⟩,⟨⟨Z469,Z3879,Z7097,Z469⟩,⟨Z1332,(R (R Z4829 u72 72) u102 102),(R Z7821 u108 108),Z1332⟩,⟨Z2150,Z5593,Z2150,Z2150⟩,⟨Z2979,Z6476,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z710 80),Z4182,Z7310,(R u80 Z710 80)⟩,⟨(R u93 Z1493 93),Z5103,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z5754 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z6656,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,(R Z6837 u92 92),(R u1 Z44 1)⟩,⟨(R u20 Z1015 20),Z4514,(R Z7571 u108 108),(R u20 Z1015 20)⟩,⟨(R Z1786 u39 39),(R Z5259 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2553 113),Z6070,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3732,Z6972,(R (R Z297 u72 72) u102 102)⟩,⟨Z1191,Z4723,(R Z7703 u92 92),Z1191⟩,⟨Z1943,Z5497,Z1943,Z1943⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6356,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4006 u72 72),(R Z7125 u92 92),(R u76 Z499 76)⟩,⟨Z1363,(R Z4852 u72 72),Z1363,Z1363⟩,⟨(R Z2188 u108 108),Z5635,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2999,(R Z6514 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z806 80),Z4246,(R (R Z7346 u92 92) u108 108),(R u80 Z806 80)⟩,⟨(R u29 Z1509 29),(R Z5129 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),(R Z5799 u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6713,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R Z6856 u108 108),(R u1 Z91 1)⟩,⟨Z1111,Z4542,Z7591,Z1111⟩,⟨Z1820,Z5295,Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z6120,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3793,(R Z6994 u108 108),(R u103 Z342 103)⟩,⟨(R u20 Z1212 20),(R Z4770 u72 72),(R Z7741 u108 108),(R u20 Z1212 20)⟩,⟨(R u103 Z2024 103),Z5527,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2885 120),Z6404,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4031 u72 72),Z7202,(R u76 Z542 76)⟩,⟨(R Z1407 u92 92),(R Z4883 u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2237 u108 108),Z5670,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3050 u127 127),Z6552,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u20 Z894 20),Z4343,Z7496,(R u20 Z894 20)⟩,⟨(R u29 Z1556 29),(R Z5160 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5956,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3333,(R Z6737 u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R Z6890 u92 92),(R u65 Z129 65)⟩,⟨Z1135,Z4584,(R Z7638 u92 92),Z1135⟩,⟨Z1836,Z5428,Z1836,Z1836⟩,⟨(R u120 Z2660 120),Z6186,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z374 u16 16),Z3833,Z7055,(R Z374 u16 16)⟩,⟨(R u93 Z1286 93),(R Z4807 u72 72),(R Z7776 u108 108),(R u93 Z1286 93)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z5552 u102 102),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2942,Z6436,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4142,Z7232,(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1436 u12 12),Z5066,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R Z2268 u12 12),Z5715,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3067,(R Z6604 u108 108),Z3067,Z3067⟩⟩,⟨⟨Z962,Z4401,(R (R Z7515 u92 92) u108 108),Z962⟩,⟨(R u64 Z1624 64),Z5212,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2496 49),Z5996,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3393,Z6798,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R Z6822 u108 108),(R u65 Z27 65)⟩,⟨(R u20 Z1000 20),Z4462,(R Z7546 u108 108),(R u20 Z1000 20)⟩,⟨Z1735,Z5241,Z1735,Z1735⟩,⟨Z2522,Z6050,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3690,Z6950,Z247⟩,⟨Z1170,Z4668,Z7675,Z1170⟩,⟨(R u45 Z1880 45),Z5471,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2762 120),(R Z6250 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z481 u12 12),Z3885,Z7102,(R Z481 u12 12)⟩,⟨Z1343,(R Z4835 u72 72),Z7835,Z1343⟩,⟨Z2157,Z5602,Z2157,Z2157⟩,⟨Z2986,Z6486,Z2986,Z2986⟩⟩,⟨⟨Z715,Z4198,Z7314,Z715⟩,⟨(R u93 Z1497 93),Z5108,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R Z5759 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3205 u128 128),Z6668,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,Z6842,(R u65 Z64 65)⟩,⟨Z1065,(R Z4519 u102 102),Z7576,Z1065⟩,⟨(R Z1791 u39 39),Z5265,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),(R Z6076 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z302,Z3738,Z6977,Z302⟩,⟨Z1196,(R Z4754 u72 72),(R Z7709 u92 92),Z1196⟩,⟨Z1948,Z5509,Z1948,Z1948⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6364,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z503,(R Z4010 u72 72),Z7137,Z503⟩,⟨Z1374,(R Z4857 u72 72),Z1374,Z1374⟩,⟨Z2198,Z5645,Z2198,Z2198⟩,⟨(R u63 Z3018 63),(R Z6524 u92 92),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4316,(R Z7370 u108 108),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1529 93),(R Z5139 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2361 109),(R Z5805 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3283 64),(R Z6720 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,Z6861,(R u1 Z101 1)⟩,⟨Z1118,Z4547,Z7606,Z1118⟩,⟨Z1824,Z5301,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z6132,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3810,Z7010,(R u103 Z346 103)⟩,⟨Z1229,(R (R Z4775 u72 72) u102 102),(R Z7748 u108 108),Z1229⟩,⟨(R u103 Z2028 103),(R Z5533 u102 102),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6412,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4039 u72 72),Z7206,(R u76 Z546 76)⟩,⟨(R Z1411 u92 92),(R Z4889 u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2241,(R Z5678 u102 102),Z2241,Z2241⟩,⟨Z3054,Z6570,Z3054,Z3054⟩⟩,⟨⟨Z908,Z4358,Z7502,Z908⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5175,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2435,Z5966,Z2435,Z2435⟩,⟨Z3352,Z6742,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3635,Z6895,(R u20 Z153 20)⟩,⟨Z1141,(R Z4603 u102 102),Z7643,Z1141⟩,⟨Z1847,Z5438,Z1847,Z1847⟩,⟨Z2668,Z6198,Z2668,Z2668⟩⟩,⟨⟨(R Z379 u16 16),Z3852,Z7082,(R Z379 u16 16)⟩,⟨Z1304,(R Z4813 u72 72),(R Z7780 u108 108),Z1304⟩,⟨(R u45 Z2084 45),(R Z5557 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2958,(R Z6452 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4148,(R Z7242 u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),Z5071,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R Z5722 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3071 64),Z6612,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z982,Z4410,(R Z7520 u92 92),Z982⟩,⟨(R (R Z1654 u92 92) u128 128),Z5217,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2505 49),(R Z6004 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3413,Z6803,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40265 ok40265)
