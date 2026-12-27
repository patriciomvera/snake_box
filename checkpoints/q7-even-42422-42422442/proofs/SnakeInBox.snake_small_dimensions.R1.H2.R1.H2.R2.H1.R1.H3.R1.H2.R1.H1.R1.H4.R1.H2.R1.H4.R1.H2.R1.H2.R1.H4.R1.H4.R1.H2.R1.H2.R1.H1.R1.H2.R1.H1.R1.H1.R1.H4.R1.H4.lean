import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s35069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 828739301008605196) (lf 57349)) (node (lf 794653) (lf 1080962877555081268) (lf 1153051260133146692) (lf 794653)) (node (lf 106115288604825) (lf 8855220874082240544808) (lf 106115288604825) (lf 106115288604825)) (node (lf 16980386013) (lf 1071941932995690510) (lf 16980386013) (lf 16980386013))) (node (node (lf 11342520453) (lf 3227975) (lf 9076734911060837531662) (lf 11342520453)) (node (lf 31338833158153) (lf 8855148807692109463576) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 138550008840236) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 882796796832153638) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389090457404407816) (lf 3375485) (lf 1153052356557783062) (lf 10035389090457404407816)) (node (lf 96218744414351) (lf 86871887822876) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 1080969471202017344) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167084) (lf 1130538759688732742) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 9003074048749571244070) (lf 7896026205551422750854)) (node (lf 9002857884217955877012) (lf 7527046288075924013086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416773) (lf 1130511267736879112) (lf 16443416773) (lf 16443416773)) (node (lf 139104664461493) (lf 1153003977105915912) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 7674737324360576057356) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 12886237248) (lf 1153051260938453072) (lf 88255274414891845003001860)) (node (lf 94905178124558540946620442) (lf 9298023796645367906344) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 1130512368053829652) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049483) (lf 3391829) (lf 9002758786880050085908) (lf 95118293049483)) (node (lf 828755251310133384) (lf 6641611576436974796824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630403) (lf 1080959575597367342) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 107762541953072) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190675) (lf 878296495538143256) (lf 1098968476816900132) (lf 99516071190675)) (node (lf 4362477615) (lf 7084360458003596869660) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629901) (lf 1135019264605536332) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957436268718) (lf 1130534363923857512) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10268893321) (lf 878297596123529256) (lf 936856480001851440) (lf 10268893321)) (node (lf 105015777091751) (lf 95668115193886) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 140754333794312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 9076545756577952743432) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 675618012652552206) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 1135023665269669972) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9224227824150015983770) (lf 8855446054063609479208) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 1130511268676403222) (lf 1925351) (lf 1925351))) (node (node (lf 5301985295) (lf 3473761) (lf 1153051256911921172) (lf 5301985295)) (node (lf 59926403964965) (lf 100065759117336) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736546106338197510) (lf 9298023803242437673012) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 17181138992) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230218758660702340) (lf 13087473688) (lf 9002947946860493013028) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 8855301932278463594524) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 9298167936022699835476) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488242360368) (lf 140754334679156) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 85837127663780156267462668) (lf 810742501865848876) (lf 1071984262045827120) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 105563719991326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 1130517865075179532) (lf 1007711) (lf 1007711)) (node (lf 2072701) (lf 9002839845076273135624) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 8781397854696597929998) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 6420169582758764707864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16980091061) (lf 100067101294636) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 936838887815544859) (lf 7315693605) (lf 7315693605))) (node (node (lf 122889) (lf 3285391) (lf 140747555078166) (lf 122889)) (node (lf 846771849111306380) (lf 116558433779736) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027366537) (lf 131953475846196) (lf 14027366537) (lf 14027366537)) (node (lf 132507057873101) (lf 1044942876092203076) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118208171548823) (lf 107212853329948) (lf 1062940778772693030) (lf 118208171548823)) (node (lf 93091568025198314593222676) (lf 117658213859356) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 1130480481410842632) (lf 14430150867) (lf 14430150867)) (node (lf 1990771) (lf 8559928836122088685576) (lf 1990771) (lf 1990771))) (node (node (lf 999903581552459918) (lf 864786796906020910) (lf 9076689898154307928120) (lf 999903581552459918)) (node (lf 3825639465) (lf 9298167906335885885470) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 747682759824424974) (lf 1728667) (lf 1728667)) (node (lf 141304224555201) (lf 7674485122781442850828) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1062926485121531916) (lf 1204357)) (node (lf 6510092313) (lf 13087703092) (lf 8781587036667273412678) (lf 6510092313)) (node (lf 833265998702641304) (lf 7527082322370501181480) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832803997) (lf 1130538755930636302) (lf 14832803997) (lf 14832803997))) (node (node (lf 9597722763) (lf 3391821) (lf 1153052356020912142) (lf 9597722763)) (node (lf 57728186064937) (lf 7084306412609045069848) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197744825) (lf 819750794927980590) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986798663) (lf 1130517866820010022) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013707411) (lf 3473789) (lf 7305658340891777351716) (lf 12013707411)) (node (lf 131403384938639) (lf 8264898035527627112476) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 9298113881832055013440) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007367613317292) (lf 1062963871671484496) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 31337759301653) (lf 918841536971112478) (lf 9076897053841562697766) (lf 31337759301653)) (node (lf 65424767508519) (lf 8855211861385427648542) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1130517864806744072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513849524) (lf 7305649318299359805448) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 9002947933666353479692) (lf 4630585349)) (node (lf 125905692598437) (lf 1008918479804039244) (lf 1153056758496673872) (lf 125905692598437)) (node (lf 1548443) (lf 8265060171711282511912) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 1130533258775068692) (lf 15101321425) (lf 15101321425))) (node (node (lf 112710479093893) (lf 3408215) (lf 1071938082557001748) (lf 112710479093893)) (node (lf 1044936279962468488) (lf 7822203197156533583896) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 11953940565911115702338) (lf 8265105211006091182126) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7584161833) (lf 114359611818032) (lf 7584161833) (lf 7584161833))) (node (node (lf 86321931657349) (lf 878307490654584856) (lf 8560118002699601379364) (lf 86321931657349)) (node (lf 3288703017) (lf 9297969746852769595420) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132620) (lf 117661435084876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946281) (lf 140754334580840) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12416393365) (lf 918826693899681832) (lf 140750642249776) (lf 12416393365)) (node (lf 135802102669479) (lf 8264952079822667284510) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255833) (lf 738675560435449868) (lf 15101255833) (lf 15101255833)) (node (lf 7986913337) (lf 891787497708060680) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1105927) (lf 3506485) (lf 1153003977508569102) (lf 1105927)) (node (lf 100617059377319) (lf 1135030262339436640) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094074925) (lf 7084333445201925619756) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 1130534358420930582) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3195235) (lf 738672805482364950) (lf 96217938911371)) (node (lf 59926403915789) (lf 8265006119719660945432) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 8855355988668131672116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 1130512370469748792) (lf 15772246187) (lf 15772246187))) (node (node (lf 30238650343447) (lf 878294296783290396) (lf 9003056033251550101540) (lf 30238650343447)) (node (lf 16308920467) (lf 7896125283639350624284) (lf 16308920467) (lf 16308920467)) (node (lf 7583965263) (lf 138552693194836) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107217) (lf 6789032397843495747592) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990878240020267148) (lf 918841537910636588) (lf 1071986461069115440) (lf 990878240020267148)) (node (lf 31339772813337) (lf 9298077834343338311710) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608356753915930) (lf 1130533258238197772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 8707800026287440527368) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 891790796242944014) (lf 13355835527)) (node (lf 31338833174565) (lf 7895909108658213191704) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592311) (lf 7896125292435443646508) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 1044925283906158628) (lf 15906709733) (lf 15906709733))) (node (node (lf 663567) (lf 3457393) (lf 1153022669743390742) (lf 663567)) (node (lf 1062952877763625100) (lf 131951596797976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1908945) (lf 8265060179407863906358) (lf 1908945) (lf 1908945)) (node (lf 130307900154029) (lf 1130534361507938372) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985488019) (lf 1008895937198424092) (lf 140748628820006) (lf 100615985488019)) (node (lf 134702322573461) (lf 131951865233436) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 1130484879457419272) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 666607514862911496) (lf 16443662515) (lf 16443662515))) (node (node (lf 4362330141) (lf 1080959579020197934) (lf 9002947957855609290808) (lf 4362330141)) (node (lf 4362543129) (lf 138549069316126) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 828747553117241358) (lf 1810525) (lf 1810525)) (node (lf 141304157438144) (lf 9002677717688710758412) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 140746883989516) (lf 1204359)) (node (lf 319523) (lf 13087719478) (lf 9076897071433748742214) (lf 319523)) (node (lf 499763) (lf 98967321215016) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 1130485979774369812) (lf 1826911) (lf 1826911))) (node (node (lf 13624270987) (lf 3359055) (lf 675621311187435540) (lf 13624270987)) (node (lf 92919941079177) (lf 8855193843688383250456) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231151800) (lf 8265006131814288850990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 116561319460899) (lf 1153012775078117412) (lf 7748434236364146507923)) (node (lf 1071961176664260750) (lf 7895981168451274506268) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 9298167925027583557696) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856700463) (lf 1071971068778758224) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1677893641) (lf 1008913529518686238) (lf 891813885987192880) (lf 1677893641)) (node (lf 93694038668630720082395158) (lf 6715398556030482104350) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 1130533257969762312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 9076536749378697986056) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 3440941) (lf 8781713105571002810380) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 1135019269370642508) (lf 9003083092232709718120) (lf 6641602578041397330052)) (node (lf 1564827) (lf 1008898681950814248) (lf 1564827) (lf 1564827)) (node (lf 17248821457) (lf 140754333892628) (lf 17248821457) (lf 17248821457))) (node (node (lf 918820095354028164) (lf 3391835) (lf 9002839851673342902292) (lf 918820095354028164)) (node (lf 7181033515) (lf 7084360455804573614104) (lf 7181033515) (lf 7181033515)) (node (lf 14295867589) (lf 123156980039726) (lf 14295867589) (lf 14295867589)) (node (lf 16175145189) (lf 129752774836272) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108257235077) (lf 954870333587488792) (lf 8560172045895129923620) (lf 117108257235077)) (node (lf 7583703085) (lf 7896026204447548293148) (lf 7583703085) (lf 7583703085)) (node (lf 61028331806791) (lf 138552156323916) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856913457) (lf 1130537662727225452) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 237595) (lf 1080956280485314600) (lf 140750776483888) (lf 237595)) (node (lf 105015642742935) (lf 8264961087021922041886) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745049) (lf 137998104920076) (lf 1745049) (lf 1745049)) (node (lf 206716105818168) (lf 1071931485487235080) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 7674584203072756809742) (lf 4764803079)) (node (lf 127005875314855) (lf 1135039058432458864) (lf 127005875314855) (lf 127005875314855)) (node (lf 8389107757) (lf 95669054717996) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 747687708499165220) (lf 1990819) (lf 1990819))) (node (node (lf 95667109314694) (lf 3228009) (lf 8781397859094644441110) (lf 95667109314694)) (node (lf 90673421238059478307651596) (lf 918817892102406168) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13356277897) (lf 12080234548) (lf 13356277897) (lf 13356277897)) (node (lf 68726792478797) (lf 1130534360702631992) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84022336846697872777953286) (lf 878297595318222876) (lf 9076870031144286797860) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 1008892084881047580) (lf 29140480991253) (lf 29140480991253)) (node (lf 7584096337) (lf 138552827412566) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347177) (lf 9076428662987640897544) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302559) (lf 1008913530458210348) (lf 1099009158747635760) (lf 1302559)) (node (lf 4362543159) (lf 1134993975838097438) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 1130538755796418572) (lf 2056413) (lf 2056413)) (node (lf 139104127525053) (lf 1153035862943596552) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1098956382188994574) (lf 1122313)) (node (lf 26940786663433) (lf 85772107743256) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309023) (lf 11543363628) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 1071946881670430756) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435924489) (lf 3375481) (lf 1153030366324899862) (lf 5435924489)) (node (lf 61026184060943) (lf 6641539521041959993372) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476048404616) (lf 9298167919530025418806) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 139104396091597) (lf 140754334285892) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118208171532423) (lf 1134996726765027356) (lf 8560172046994641551398) (lf 118208171532423)) (node (lf 101716973625493) (lf 756691604051656734) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 1130493675550572552) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 1153002877594271752) (lf 2007157) (lf 2007157))) (node (node (lf 6509813785) (lf 11678277678) (lf 9076861034940148318264) (lf 6509813785)) (node (lf 101717107974313) (lf 7895981175048344272936) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321693) (lf 891797947900542990) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 1153003977374351372) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 9076626823570268815372) (lf 1335435)) (node (lf 1466531) (lf 1008911880586788928) (lf 1153049061915164752) (lf 1466531)) (node (lf 516139) (lf 7527136365566029725736) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 137998641790996) (lf 6376054815) (lf 6376054815))) (node (node (lf 3020136461) (lf 3539279) (lf 738671705970737172) (lf 3020136461)) (node (lf 128104447402121) (lf 7084324427007554584600) (lf 128104447402121) (lf 128104447402121)) (node (lf 1597507) (lf 8855355985369596788782) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 1130538757541249062) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801155093) (lf 878288798956634136) (lf 936838887815643172) (lf 46732801155093)) (node (lf 35737416622125) (lf 7895990175650529263644) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 954875276826361932) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192058031) (lf 140751447654427) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84122774184073) (lf 10940039198) (lf 1071957873766367280) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 7822203200455068467230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650887) (lf 1130537656016338952) (lf 16577650887) (lf 16577650887)) (node (lf 135805995245751) (lf 7305658325498614562824) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 9076897039547911536652) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 131954482479182) (lf 1153055660864077932) (lf 8412526040113556504708)) (node (lf 2056371) (lf 9298113868637915480104) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 85222217875478) (lf 1925349) (lf 1925349))) (node (node (lf 918828892453707908) (lf 3318163) (lf 9002947938064399990804) (lf 918828892453707908)) (node (lf 11745452171) (lf 98966247473176) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 8264961099116549947444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080992019110461608) (lf 138005084799024) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117110136348821) (lf 1080971123154092056) (lf 8781541981979301953572) (lf 117110136348821)) (node (lf 91882494649641645491191848) (lf 7527136358968959959068) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100949364644900102929465358) (lf 15033172046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 1130538762373087342) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269907) (lf 11275624488) (lf 1098992666072973360) (lf 1269907)) (node (lf 9076653869361651925158) (lf 7822284265248361283614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 1130511268005314572) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 7305739390291907379208) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 747675606690611214) (lf 4764917767)) (node (lf 127005338427527) (lf 16913031292) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953559197) (lf 8855247897879028072492) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 828752501791981604) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739465) (lf 3244397) (lf 1044917583901753366) (lf 1006739465)) (node (lf 130303739125901) (lf 963853888912998424) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630345) (lf 117659824472116) (lf 1630345) (lf 1630345)) (node (lf 68726792233005) (lf 891820488761327684) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615582834835) (lf 864780749122306076) (lf 882796790993518630) (lf 100615582834835)) (node (lf 64324987297813) (lf 8855392004271011168284) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 10402881584) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 6124958618387998687240) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 122606218043535) (lf 11544059948) (lf 140753863868464) (lf 122606218043535)) (node (lf 35737953542185) (lf 9298113863140357341214) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 140754333827084) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 1153052355618258952) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10268778631) (lf 3293509) (lf 9076626824669780443150) (lf 10268778631)) (node (lf 57727112241161) (lf 7084261376612771282968) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575583) (lf 117659287601196) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 140754334023716) (lf 15369543845) (lf 15369543845))) (node (node (lf 401417) (lf 3506553) (lf 1153049058022850582) (lf 401417)) (node (lf 91277957943850287122169894) (lf 7895918118056491204636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1053954476615417994) (lf 918839882334961728) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 1062958374113345606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7895918115861830975622) (lf 756694358199435294) (lf 8707800042780114944038) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 9297915704756752678942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916693) (lf 137997836484616) (lf 14295916693) (lf 14295916693)) (node (lf 7852433461) (lf 7674521149379438624776) (lf 7852433461) (lf 7852433461))) (node (node (lf 237593) (lf 107214463942708) (lf 8781587035567761784900) (lf 237593)) (node (lf 101717107875993) (lf 7084333443002902364200) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369933) (lf 1044920335231418382) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 9002749775282748817420) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 891789696731316236) (lf 77978150488493595035746308)) (node (lf 6510092317) (lf 1135006073083625524) (lf 9076870048736472842308) (lf 6510092317)) (node (lf 7084382990303170461848) (lf 9297942731852075089960) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101304989) (lf 1071934784895041550) (lf 15101304989) (lf 15101304989))) (node (node (lf 11342651529) (lf 3260743) (lf 1153035863346249742) (lf 11342651529)) (node (lf 57728185999397) (lf 86871619387416) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362575921) (lf 8264952088618760306734) (lf 4362575921) (lf 4362575921)) (node (lf 7047274535) (lf 1130511269750145062) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3391869) (lf 1153056754604359702) (lf 1204243)) (node (lf 131403384971431) (lf 6641584557038233780252) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 1135012667535769664) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 140754334302278) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253401) (lf 819744752982736926) (lf 9076861025044543668262) (lf 1253401)) (node (lf 9002857885867424645268) (lf 7822194193255813709854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295802005) (lf 891797947497889800) (lf 14295802005) (lf 14295802005)) (node (lf 139104664330421) (lf 6125057697579801018376) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1089541) (lf 3326245) (lf 8560226075896518934540) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 13087801408) (lf 9076870055333542608976) (lf 88255274414894044026257412)) (node (lf 1564861) (lf 105564391079976) (lf 1564861) (lf 1564861)) (node (lf 123160269340830) (lf 1130517865612050452) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 112710479093899) (lf 3424597) (lf 828743699055116308) (lf 112710479093899)) (node (lf 1044936279962468516) (lf 6715398552731947221016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663171) (lf 11677581358) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 138001863180336) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235091) (lf 783715955561054232) (lf 1107975676205858852) (lf 117108257235091)) (node (lf 62126769446959) (lf 7527082315773431414812) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132676) (lf 13690847308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957436235950) (lf 1130537662458789992) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12416393367) (lf 810740302842593320) (lf 1044942872669356080) (lf 12416393367)) (node (lf 105015777091735) (lf 7084360459103108497438) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101255893) (lf 698136016963354636) (lf 15101255893) (lf 15101255893)) (node (lf 135805122822326) (lf 1153012773199069192) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 8559964868217642598414) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1135023667417153620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575925) (lf 9298167911833444024360) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1130512368188047382) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750411) (lf 3490145) (lf 9076897043945958047764) (lf 25840603750411)) (node (lf 26941055082509) (lf 7527136356769936703512) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504384708614) (lf 105565196386356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 17180876848) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957683957892) (lf 734173611149213724) (lf 9076734923155465437220) (lf 7822230220957683957892)) (node (lf 16308936883) (lf 9298023790048298139676) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 123159530176596) (lf 5436465229) (lf 5436465229)) (node (lf 13577312604388730732592) (lf 140754334695542) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 103914386137229) (lf 864785697394393132) (lf 1099005860212703280) (lf 103914386137229)) (node (lf 1515577) (lf 7896125284738862252062) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 1044920335097200652) (lf 778267) (lf 778267)) (node (lf 14020088513050675347548) (lf 1153022668803866632) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1153012773601722382) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 7084252369413516525592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12684992669) (lf 8265006130714777223212) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 936838892849070116) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288457225) (lf 3309935) (lf 7674674279463350894614) (lf 3288457225)) (node (lf 1062952877763674276) (lf 117657945423896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1908933) (lf 138550545711156) (lf 1908933) (lf 1908933)) (node (lf 132507057873069) (lf 1130531062973005892) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615582834823) (lf 954852741669879836) (lf 1071947978161651750) (lf 100615582834823)) (node (lf 101716973740197) (lf 9298167905236374257692) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 698136016694919176) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 9002650693891923230728) (lf 7986913395) (lf 7986913395))) (node (node (lf 8191210140077751713934) (lf 918841538044854318) (lf 8560226100085774745656) (lf 8191210140077751713934)) (node (lf 3825639449) (lf 123155906297886) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 1130494775464869902) (lf 2056395) (lf 2056395)) (node (lf 141303419248833) (lf 9076437672385918910476) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 1071933684510490636) (lf 1335429)) (node (lf 794689) (lf 864791194952532022) (lf 1153035867104346182) (lf 794689)) (node (lf 864792845495894168) (lf 7822230227550390878248) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16980353229) (lf 140747018821646) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476770955) (lf 3440973) (lf 9076897040647423164430) (lf 11476770955)) (node (lf 57727649128457) (lf 7822176175558769311768) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728441) (lf 8264961095818015064110) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798631) (lf 1044926383417786406) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161191059) (lf 3506557) (lf 7674593222366639472676) (lf 14161191059)) (node (lf 855780147877691534) (lf 8855193845887406506012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947084) (lf 116561118134336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1130533262801600592) (lf 1957999) (lf 1957999))) (node (node (lf 1677910025) (lf 107212987547678) (lf 1153055656166457382) (lf 1677910025)) (node (lf 65424767508503) (lf 9297933719155262193694) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1044920334828765192) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 7674584199774221926408) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 9076734909961325903884) (lf 2483134469)) (node (lf 99517145063557) (lf 1080976071694614604) (lf 8781713156148537688168) (lf 99517145063557)) (node (lf 2056381) (lf 8855355982071061905448) (lf 2056381) (lf 2056381)) (node (lf 17248821471) (lf 1130534358286712852) (lf 17248821471) (lf 17248821471))) (node (node (lf 112711552835717) (lf 3424599) (lf 1098959680723877908) (lf 112711552835717)) (node (lf 1044936279962452104) (lf 9297942723055982067736) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 11953868503918561476612) (lf 117659421818926) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282160193960349040680) (lf 138002668585008) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 99516339658901) (lf 918841536568459288) (lf 9002839860469435924516) (lf 99516339658901)) (node (lf 62125695672361) (lf 98966515908636) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854107422429315212) (lf 8855446073854818779212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946257) (lf 1071986464089030764) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416393353) (lf 918841537642201128) (lf 936857579513495600) (lf 12416393353)) (node (lf 135802102669463) (lf 9297969747952281223198) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761433) (lf 747682759690207244) (lf 1761433) (lf 1761433)) (node (lf 7986815033) (lf 936823494652854280) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 6125057700878335901710) (lf 1006706695)) (node (lf 96218610196615) (lf 1135030264486920288) (lf 96218610196615) (lf 96218610196615)) (node (lf 4094074909) (lf 7895990184446622285868) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 1130537656955863062) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 3309923) (lf 7674584207470803320854) (lf 96217938911367)) (node (lf 90671650296583557193433100) (lf 8855301930079440338968) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027382981) (lf 9298077846437966217268) (lf 14027382981) (lf 14027382981)) (node (lf 9224444023324234301610) (lf 1130517868027969592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836387863) (lf 774708756574732316) (lf 1153049058962374692) (lf 47830836387863)) (node (lf 8929043885775664726162) (lf 8265060165114212745244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 9298167937122211463254) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 7674476113383164837896) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 990895282651873428) (lf 94568939372588) (lf 1099008059235991600) (lf 990895282651873428)) (node (lf 3825655861) (lf 112160789856286) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 1071941932861472780) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 8781587002582412951560) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 936826793187737614) (lf 11208417415)) (node (lf 22542605918217) (lf 8264843990133075312664) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592303) (lf 8265060173910305767468) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 1130531060825522212) (lf 16443580645) (lf 16443580645))) (node (node (lf 5436219407) (lf 3482023) (lf 8781532967083465801750) (lf 5436219407)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (node (lf 1712265) (lf 112162400469046) (lf 1712265) (lf 1712265)) (node (lf 139104396091621) (lf 1130537660042870852) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118208171532435) (lf 1008913529384468508) (lf 8560118003799113007142) (lf 118208171532435)) (node (lf 103916265447589) (lf 138548935098396) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929188018558074372242) (lf 698140414741495816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 7674512142180183867400) (lf 16577880275) (lf 16577880275))) (node (node (lf 6509813789) (lf 1080971124630487086) (lf 9076734934150581715000) (lf 6509813789)) (node (lf 3825541145) (lf 6420241649148895789096) (lf 3825541145) (lf 3825541145)) (node (lf 6510321749) (lf 1130504671069667342) (lf 6510321749) (lf 6510321749)) (node (lf 1157563658807279808) (lf 1153002877862707212) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 7674674273965792755724) (lf 1335431)) (node (lf 1351843) (lf 918839888039215168) (lf 1153056757825585222) (lf 1351843)) (node (lf 499755) (lf 7084369471799921393704) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 747682760227078164) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624500363) (lf 3408207) (lf 9002686729286012026900) (lf 13624500363)) (node (lf 128104447402149) (lf 92369177608216) (lf 128104447402149) (lf 128104447402149)) (node (lf 140750441922748) (lf 8855301942174068244526) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257863) (lf 1071947981182058534) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 734172511369134104) (lf 828752495148138532) (lf 1220629)) (node (lf 1071961176664227982) (lf 8264916049926136627228) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871693) (lf 123158187999296) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076637231) (lf 1130534362313244752) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3825410069) (lf 1080953531370700830) (lf 936849882931986480) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 7084333437505344225310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134423) (lf 1071941932593037320) (lf 14430134423) (lf 14430134423)) (node (lf 7986896983) (lf 1153011673687425032) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 9003074034455920082956) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 13691805772) (lf 1153055660595642472) (lf 8412526040113757855906)) (node (lf 2056383) (lf 1080956277062484008) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942032) (lf 738675561106538518) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 918828891447050372) (lf 3440987) (lf 1153022669609173012) (lf 918828891447050372)) (node (lf 11745468587) (lf 7527082313574408159256) (lf 11745468587) (lf 11745468587)) (node (lf 15369609413) (lf 131953073193006) (lf 15369609413) (lf 15369609413)) (node (lf 132506789388457) (lf 138004547862576) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117110136316053) (lf 1008895936929988632) (lf 9002893903664964468772) (lf 117110136316053)) (node (lf 4362477609) (lf 8264961085922410414108) (lf 4362477609) (lf 4362477609)) (node (lf 44535523106831) (lf 14227767374) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856716849) (lf 140753327317100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253979) (lf 1080971124227833896) (lf 1044949469739221040) (lf 253979)) (node (lf 135802505322663) (lf 8855256897381701435422) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843353) (lf 828747552983023628) (lf 1843353) (lf 1843353)) (node (lf 206716105719864) (lf 1098953083654111240) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 8560027918612425900046) (lf 2617368583)) (node (lf 127004935774343) (lf 16107462768) (lf 127004935774343) (lf 127004935774343)) (node (lf 8389107741) (lf 7527082324569524437036) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 1130494776941264932) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95668115988618) (lf 3260777) (lf 1153012774138593302) (lf 95668115988618)) (node (lf 90673421238059478307602444) (lf 7822338305145354944536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712327) (lf 8265096207105371308084) (lf 1712327) (lf 1712327)) (node (lf 68727060930637) (lf 1130537659237564472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84023517438318590189256710) (lf 810737553593761820) (lf 9076897052742051069988) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 1080949679992717340) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078771788) (lf 131956428636256) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 141303419347153) (lf 1152998479547695112) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080563215) (lf 1080958479508570156) (lf 1108016358136594480) (lf 2080563215)) (node (lf 31339772715033) (lf 10603839518) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810587) (lf 140746883817484) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 1153049057083326472) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2751668233) (lf 3195205) (lf 1107963581577953294) (lf 2751668233)) (node (lf 57727649128487) (lf 6198817661073102192664) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228243487) (lf 116559775957036) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 1130534359360454692) (lf 15906676901) (lf 15906676901))) (node (node (lf 401421) (lf 3424633) (lf 8781587010278994346006) (lf 401421)) (node (lf 61026049810471) (lf 6715326497336932417564) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 123157516910646) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091565) (lf 1130517868967493702) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782210711) (lf 1135014318951071772) (lf 1153029267886997542) (lf 118209782210711)) (node (lf 134702591025317) (lf 7895963155152276619294) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 747682759421771784) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566579) (lf 6124994647185017716744) (lf 8389566579) (lf 8389566579))) (node (node (lf 532511) (lf 13087653934) (lf 1153056756886061112) (lf 532511)) (node (lf 101717107974297) (lf 8264916056523206393896) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820749) (lf 1130512367651176462) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 738667307924226060) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597579) (lf 3244321) (lf 7674728317161321299980) (lf 1597579)) (node (lf 1351717) (lf 1008913531800387648) (lf 8781713142954398154832) (lf 1351717)) (node (lf 417835) (lf 7822284270745919422504) (lf 417835) (lf 417835)) (node (lf 6375989279) (lf 1130504671472320532) (lf 6375989279) (lf 6375989279))) (node (node (lf 5167620109) (lf 3178833) (lf 7674584206371291693076) (lf 5167620109)) (node (lf 101716168319113) (lf 7822194189957278826520) (lf 101716168319113) (lf 101716168319113)) (node (lf 565315) (lf 954858784151945262) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 140754334040102) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 756694357796782104) (lf 1044925280483147812) (lf 46732801187861)) (node (lf 3288719405) (lf 8264925057125391384604) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629957) (lf 963882476215320652) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957436268774) (lf 140754334384208) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 101715094462613) (lf 13087522846) (lf 1098979471933243440) (lf 101715094462613)) (node (lf 101717107957927) (lf 7895990176750040891422) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430036119) (lf 1107970729612066824) (lf 14430036119) (lf 14430036119)) (node (lf 135805928259798) (lf 7674593206973476683784) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 1153056753933271052) (lf 13221568645)) (node (lf 1368103) (lf 138551552344142) (lf 9076897093423981297774) (lf 1368103)) (node (lf 1400987) (lf 116559507521576) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 82471626866710) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3375457) (lf 1153035863748902932) (lf 1171471)) (node (lf 15772016811) (lf 7084369463003828371480) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 100067638165556) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 135250333057072) (lf 1925227) (lf 1925227))) (node (node (lf 6641530511650192507012) (lf 1134996726496591896) (lf 8560226089090658467876) (lf 6641530511650192507012)) (node (lf 1466419) (lf 7822284264148849655836) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 16107044942) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 140754334629998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269899) (lf 13087604776) (lf 1107999865461932080) (lf 1269899)) (node (lf 9076653869361651925142) (lf 8265006123018195828766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 891797947766325260) (lf 761883) (lf 761883)) (node (lf 2072827) (lf 7674674271766769500168) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 7305658328797149446158) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 5829873772398985314328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16980123837) (lf 9297969755648862617644) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 882795697320525860) (lf 7047258181) (lf 7047258181))) (node (node (lf 122893) (lf 3309933) (lf 1071939182068629526) (lf 122893)) (node (lf 103915460010125) (lf 1080947480969461784) (lf 103915460010125) (lf 103915460010125)) (node (lf 15637995657) (lf 9298167918430513791028) (lf 15637995657) (lf 15637995657)) (node (lf 110016382146554406048989228) (lf 1130512371275055172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118207768879251) (lf 878307490923020316) (lf 891803990382477350) (lf 118207768879251)) (node (lf 93089501971846011145191444) (lf 9298113862040845713436) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16175079633) (lf 129752774959212) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837136) (lf 639585917098639368) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 855771350710796430) (lf 13087637548) (lf 140753998102576) (lf 855771350710796430)) (node (lf 35737953542169) (lf 116558836432926) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 698139315632504846) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 9076897037348888281096) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11342520455) (lf 3342661) (lf 8560226076996030562318) (lf 11342520455)) (node (lf 31339370061861) (lf 711652309242986520) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819292335) (lf 9298167914032467279916) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 91269867372582) (lf 1892455) (lf 1892455))) (node (node (lf 663561) (lf 3539321) (lf 9076861016248450646038) (lf 663561)) (node (lf 91277957880799342247591950) (lf 8264852999531353325596) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679437) (lf 8265060184905422045248) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1130533262130511942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026205551489900690) (lf 774708756708950046) (lf 8781587019075087368230) (lf 7896026205551489900690)) (node (lf 9002857885867424759972) (lf 92369580261406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 828747552714588168) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 8781325793804024987656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 4362313753) (lf 954862087988478004) (lf 1153035866970128452) (lf 4362313753)) (node (lf 106115288703145) (lf 783718699374067752) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369885) (lf 1130531059349127182) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 747674507178983436) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1106053) (lf 3227913) (lf 936825693676109836) (lf 1106053)) (node (lf 532505) (lf 1135014320561684532) (lf 9076897070334237114436) (lf 532505)) (node (lf 864792845495992488) (lf 6715425583125804515368) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14832804045) (lf 1130534357884059662) (lf 14832804045) (lf 14832804045))) (node (node (lf 756688309476966532) (lf 3293511) (lf 9076861011850404134926) (lf 756688309476966532)) (node (lf 57727112224777) (lf 6641584554839210524696) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362543153) (lf 98967723868206) (lf 4362543153) (lf 4362543153)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751))) (node (node (lf 1543675923) (lf 3416479) (lf 747687701318516772) (lf 1543675923)) (node (lf 131403384971407) (lf 7084306414808068325404) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 12885540928) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368015970476) (lf 1044949473161969744) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1677910037) (lf 864780749256523806) (lf 9076870032243798425638) (lf 1677910037)) (node (lf 1499191) (lf 7895981169550786134046) (lf 1499191) (lf 1499191)) (node (lf 16443416725) (lf 1130512367248523272) (lf 16443416725) (lf 16443416725)) (node (lf 1135041812513980628) (lf 738665108900970504) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 8707800028486463782924) (lf 1409359877)) (node (lf 99517413531813) (lf 112163272900684) (lf 1153052360450097232) (lf 99517413531813)) (node (lf 1548467) (lf 918826688195428392) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835723) (lf 3539285) (lf 936830091722620948) (lf 112711552835723)) (node (lf 1044928033423917192) (lf 7084333434206809341976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728707) (lf 8265096203806836424750) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 108862053597232) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 810737553325326360) (lf 140748494602276) (lf 99516339626131)) (node (lf 7583703087) (lf 7822230220953321111580) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 9298113888429124780108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 1108013062084804712) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715094446217) (lf 878300894658461736) (lf 1062957271447273520) (lf 101715094446217)) (node (lf 135802505339063) (lf 7822230222052832739358) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761493) (lf 698139315498287116) (lf 1761493) (lf 1761493)) (node (lf 1112522164304265398) (lf 828737101985349640) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 8781325797102559870990) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 14228676692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575917) (lf 123156577386536) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 1044920335768289302) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794827) (lf 3514795) (lf 1153055654958497812) (lf 43432789794827)) (node (lf 59926672416805) (lf 864774696573861912) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909063) (lf 918833285265195060) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 17181925424) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957885309060) (lf 878288799225069596) (lf 1153035864822644772) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 105563585773596) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 9298239993616737894484) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 5239505895649074839560) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 121506572181645) (lf 878307491996762156) (lf 1108013059601662000) (lf 121506572181645)) (node (lf 35737953558581) (lf 8265060166213724373022) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 1130531059214909452) (lf 680011) (lf 680011)) (node (lf 14020088513050675347516) (lf 8560181037701221892104) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 828740400520232974) (lf 10134610055)) (node (lf 1384489) (lf 7526974227183351070744) (lf 1384489) (lf 1384489)) (node (lf 16980091053) (lf 8855301941074556616748) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 936838890701586468) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435940873) (lf 3375473) (lf 8781478923887937257494) (lf 5435940873)) (node (lf 1062944631225090188) (lf 9298167903037351002136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1613961) (lf 8265006136212335362102) (lf 1613961) (lf 1613961)) (node (lf 139104127639757) (lf 1062957274601717828) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118207768879239) (lf 954870333855924252) (lf 1098969576328527910) (lf 118207768879239)) (node (lf 101716973740181) (lf 123155772080156) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 1130481580922486792) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 9076437670186895654920) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080612377) (lf 107214061289518) (lf 8707800052675719594040) (lf 2080612377)) (node (lf 35737953443865) (lf 9298239963929923944478) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 85221681004558) (lf 1663131) (lf 1663131)) (node (lf 141304157569248) (lf 1152999579327774732) (lf 141304157569248) (lf 141304157569248))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1098955282677366796) (lf 1597573)) (node (lf 10625756967207314882584) (lf 963870386754863158) (lf 9076861042636729712710) (lf 10625756967207314882584)) (node (lf 864792845361676440) (lf 8264952085320225423400) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14832738461) (lf 140754333843470) (lf 14832738461) (lf 14832738461))) (node (node (lf 13624254603) (lf 3457357) (lf 1153055654555844622) (lf 13624254603)) (node (lf 57728185999369) (lf 7895963151853741735960) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115624304824) (lf 100067235512366) (lf 106115624304824) (lf 106115624304824)) (node (lf 6912794663) (lf 1130531060959739942) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 3539325) (lf 8560036937906308562980) (lf 12013723795)) (node (lf 1071961176664260774) (lf 92369446043676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082829) (lf 8265105220901695832128) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929839) (lf 1071971067906097179) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3825410071) (lf 954870333990141982) (lf 1153056755678101542) (lf 3825410071)) (node (lf 34638307581975) (lf 94568603549726) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 1130531058946473992) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298262528114529304756) (lf 8560027915313891016712) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 1153035863212032012) (lf 4630618117)) (node (lf 99517413499013) (lf 1080976073842098252) (lf 9003074085033454960744) (lf 99517413499013)) (node (lf 1564851) (lf 9298077839840896450600) (lf 1564851) (lf 1564851)) (node (lf 15101305041) (lf 1130538756333289492) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552966797) (lf 3490135) (lf 140747420860436) (lf 112711552966797)) (node (lf 1400875) (lf 95667712540696) (lf 1400875) (lf 1400875)) (node (lf 11953940561512599404548) (lf 8855446057362144362542) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145191) (lf 127553751547952) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525703317) (lf 107212584894488) (lf 1153022670682914852) (lf 117108525703317)) (node (lf 4362477613) (lf 7527091322972686172188) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 123158993305676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946225) (lf 1130534364192292972) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 828746454143238280) (lf 954870334661230632) (lf 1044943972181000240) (lf 828746454143238280)) (node (lf 100617327796375) (lf 98966650126366) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843413) (lf 1130494775330652172) (lf 1843413) (lf 1843413)) (node (lf 7852597305) (lf 1044909887320358920) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 738668407435853838) (lf 1543577607)) (node (lf 127005338443943) (lf 15033720928) (lf 127005338443943) (lf 127005338443943)) (node (lf 8389107765) (lf 8264925065921484406828) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 1130538756467507222) (lf 1925283) (lf 1925283))) (node (node (lf 783713206178758790) (lf 3178857) (lf 747680004737122326) (lf 783713206178758790)) (node (lf 90673421238059478307651620) (lf 9298023787849274884120) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630405) (lf 112162266251316) (lf 1630405) (lf 1630405)) (node (lf 1941613) (lf 1130531062167699512) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 878296495806578716) (lf 9003074047650059616292) (lf 47832447000599)) (node (lf 1482805) (lf 9298077833243826683932) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 123159664394326) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 8707493781512778776584) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 990895282651873420) (lf 107213927071788) (lf 1108015258624950320) (lf 990895282651873420)) (node (lf 35737953558569) (lf 1008893184392675358) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 1130534357749841932) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 9002947931467330224136) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 1044913185855242254) (lf 13355901063)) (node (lf 57727112241189) (lf 8855139800492854706200) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592287) (lf 112161729380396) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 1062939682415673380) (lf 15638241445) (lf 15638241445))) (node (node (lf 106505) (lf 3506545) (lf 1153029266813255702) (lf 106505)) (node (lf 26941189316623) (lf 6346391615862070296604) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638077577) (lf 12214452278) (lf 15638077577) (lf 15638077577)) (node (lf 132507057823949) (lf 1130538759554515012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782145171) (lf 1080953531236483100) (lf 9076626837863919976486) (lf 118209782145171)) (node (lf 103916265447573) (lf 6420223629252828135454) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 1130485978969063432) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 9002677715489687502856) (lf 16577880243) (lf 16577880243))) (node (node (lf 253977) (lf 1135002774548742190) (lf 8781695115361749106744) (lf 253977)) (node (lf 94298575369917379513745432) (lf 6641602578033813061672) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6510321741) (lf 882790748645785614) (lf 6510321741) (lf 6510321741)) (node (lf 141303352131776) (lf 8707538819708075819020) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 8707691942095406694412) (lf 1597575)) (node (lf 1368227) (lf 954868685058244672) (lf 8707908152260916215888) (lf 1368227)) (node (lf 499739) (lf 8264961092519480180776) (lf 499739) (lf 499739)) (node (lf 6510338127) (lf 1130494775867523092) (lf 6510338127) (lf 6510338127))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 9076473705580984451092) (lf 7453250302387237781643)) (node (lf 101716168335497) (lf 6420241640352802766872) (lf 101716168335497) (lf 101716168335497)) (node (lf 140750441922744) (lf 105564793733166) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004497941) (lf 878287699444989976) (lf 882795691481890852) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 131954281152576) (lf 130306155323589) (lf 130306155323589)) (node (lf 110620845065368920025317422) (lf 1130537660848177232) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31337759285257) (lf 1080971123556745246) (lf 1044936275599491120) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 7527055295275178770462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577716439) (lf 1130534357481406472) (lf 16577716439) (lf 16577716439)) (node (lf 7986896951) (lf 747672308155727880) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 9076861010750892507148) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 116561319460942) (lf 1153056760107286632) (lf 8412490009117514285188)) (node (lf 1466539) (lf 11274928168) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 1130494776001740822) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828892453707914) (lf 3473755) (lf 9002893894868871446548) (lf 918828892453707914)) (node (lf 11611234443) (lf 810731501045317656) (lf 11611234443) (lf 11611234443)) (node (lf 13758931077) (lf 138550143057966) (lf 13758931077) (lf 13758931077)) (node (lf 15638241449) (lf 130852286480432) (lf 15638241449) (lf 15638241449))) (node (node (lf 99516339626117) (lf 1008913529116033048) (lf 7674737337554715590692) (lf 99516339626117)) (node (lf 7583703081) (lf 9297978754052024352796) (lf 7583703081) (lf 7583703081)) (node (lf 61028331806735) (lf 14362001486) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722695761) (lf 1130537662861443182) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1286299) (lf 1134999476013858856) (lf 1062963868517138480) (lf 1286299)) (node (lf 135801968320663) (lf 100066161770526) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159665344664) (lf 1130504670935449612) (lf 123159665344664) (lf 123159665344664)) (node (lf 206715971502136) (lf 1107960283043069960) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 8781388847497343172622) (lf 4764852231)) (node (lf 100617059360903) (lf 16107724912) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559221) (lf 7822230229749414133804) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 90170355744804) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988614) (lf 3309929) (lf 828744798566744086) (lf 95668115988614)) (node (lf 95119232770189) (lf 8855355973274968883224) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077639) (lf 9298113875234985246772) (lf 15638077639) (lf 15638077639)) (node (lf 68727060930605) (lf 1130538758749208632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84023517546404981246148614) (lf 878300893853155356) (lf 1153055656032239652) (lf 84023517546404981246148614)) (node (lf 64325255864357) (lf 10469621788) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 138553498501216) (lf 15101206733) (lf 15101206733)) (node (lf 141303419314385) (lf 5534662808028219293704) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 86441664369572064459407374) (lf 1080971124496269356) (lf 140753461166128) (lf 86441664369572064459407374)) (node (lf 3825655849) (lf 7896161313535881281566) (lf 3825655849) (lf 3825655849)) (node (lf 1827027) (lf 140747891376140) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 9076861008551869251592) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9740061028098481635332) (lf 3227973) (lf 140747018207246) (lf 9740061028098481635332)) (node (lf 31338833174537) (lf 6420178589958019465240) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575607) (lf 8265105209906579554348) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 1130537657895387172) (lf 16443547845) (lf 16443547845))) (node (node (lf 663565) (lf 3449251) (lf 9076734915458884042774) (lf 663565)) (node (lf 61026049777679) (lf 7084261378811794538524) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 131953610063926) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 1044943975603830854) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782145159) (lf 10940022812) (lf 8560181054193896308774) (lf 118209782145159)) (node (lf 134702591025301) (lf 8264898036627138740254) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879364) (lf 1130494775062216712) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566549) (lf 675614714117668872) (lf 8389566549) (lf 8389566549))) (node (node (lf 794655) (lf 864790095440904244) (lf 8560226106682844512324) (lf 794655)) (node (lf 106115288719529) (lf 8855211866882985787432) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369941) (lf 936833944174329870) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 7674584201973245181964) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 8707745985290935238668) (lf 1335443)) (node (lf 29140078370853) (lf 1080969474624847936) (lf 9003074071839315427408) (lf 29140078370853)) (node (lf 352283) (lf 8265006128515753967656) (lf 352283) (lf 352283)) (node (lf 15101321431) (lf 882790749048438804) (lf 15101321431) (lf 15101321431))) (node (node (lf 5167751181) (lf 3211601) (lf 9002749779680795328532) (lf 5167751181)) (node (lf 128105521160357) (lf 8855211858086892765208) (lf 128105521160357) (lf 128105521160357)) (node (lf 581699) (lf 963865983540903982) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 101165472088112) (lf 16577781959) (lf 16577781959))) (node (node (lf 83418980840614172431630340) (lf 878294296514854936) (lf 1062939679261065252) (lf 83418980840614172431630340)) (node (lf 62125695688749) (lf 95667980976156) (lf 62125695688749) (lf 62125695688749)) (node (lf 121509793800333) (lf 1008918473160114252) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913796782) (lf 1062977065811017832) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10268893333) (lf 774711505823563816) (lf 1107986671322202160) (lf 10268893333)) (node (lf 101717107957911) (lf 8264925058224903012382) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650839) (lf 1130538755527983112) (lf 16577650839) (lf 16577650839)) (node (lf 135805928259766) (lf 8560036922513145774088) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 10000375941) (lf 3522863) (lf 666610813397794830) (lf 10000375941)) (node (lf 30239724216359) (lf 1597518) (lf 1153056760509939822) (lf 30239724216359)) (node (lf 2056363) (lf 8855401018067335692328) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 137998776008726) (lf 1876163) (lf 1876163))) (node (node (lf 3154370575) (lf 3408225) (lf 9003056024455457079316) (lf 3154370575)) (node (lf 8633859947400709554314) (lf 819738700300075032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504854511682) (lf 7822284277342989189172) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449976939) (lf 138005219033136) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 1135014318682636312) (lf 8707800041680603316260) (lf 7822122132367603810436)) (node (lf 3691421747) (lf 7896071240443822080028) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 16912449614) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 1130538762775740532) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1286173) (lf 783720904101576748) (lf 140751447654448) (lf 1286173)) (node (lf 9076626847213796245654) (lf 8855301933377975222302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 1130512367516958732) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 8560117987306438590472) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 7674593210272011567118) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 6198808653873847435288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12685058221) (lf 98967589650476) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 1130511269615927332) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288457229) (lf 3342701) (lf 1098960780235505686) (lf 3288457229)) (node (lf 130304812884133) (lf 10201186328) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712325) (lf 123157382692916) (lf 1712325) (lf 1712325)) (node (lf 110016824868412175078228012) (lf 936856485035114564) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 87421443301511) (lf 918823944650850332) (lf 936839987327270950) (lf 87421443301511)) (node (lf 93091568025198314593337380) (lf 116558702215196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430988) (lf 138005084799003) (lf 131956429430988) (lf 131956429430988)) (node (lf 1153054011731804368) (lf 6789041405042750504968) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 999886538786652302) (lf 810743601377476654) (lf 9076680890955053170744) (lf 999886538786652302)) (node (lf 4362543157) (lf 8265105202209998159902) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 738675560569667598) (lf 1728715) (lf 1728715)) (node (lf 141304224686305) (lf 1153056753664835592) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 92919001325701) (lf 3162439) (lf 8781587005880947834894) (lf 92919001325701)) (node (lf 26940786647049) (lf 7822131139562495524888) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819292319) (lf 123156845821996) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 137999849750566) (lf 7449944167) (lf 7449944167))) (node (node (lf 5436219401) (lf 3187075) (lf 1153051257046138902) (lf 5436219401)) (node (lf 91277957943850287122169870) (lf 8855148809891132719132) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 112163071557696) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127393965) (lf 1130534361642156102) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026202252887867526) (lf 878296495940796446) (lf 1153035864956862502) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 6420241643651337650206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482325) (lf 1130504670667014152) (lf 16443482325) (lf 16443482325)) (node (lf 139104664576213) (lf 9002686722688942260232) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6509797401) (lf 954870335466537012) (lf 9003074065242245660740) (lf 6509797401)) (node (lf 106115288703129) (lf 7895990182247599030312) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 1062934733740933134) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 7674593209172499939340) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1138821) (lf 3293449) (lf 1044912086343614476) (lf 1138821)) (node (lf 794649) (lf 12080930868) (lf 8707800060372300988486) (lf 794649)) (node (lf 864792845495992472) (lf 7084360464600666636328) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353237) (lf 1130537656418992142) (lf 16980353237) (lf 16980353237))) (node (node (lf 1138699) (lf 3342663) (lf 9076870019049658892302) (lf 1138699)) (node (lf 31339370061833) (lf 6715371531134182948888) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208975238779568176) (lf 7084369475098456277038) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927719) (lf 936839992360697894) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3441021) (lf 6789149506826970382372) (lf 10134659219)) (node (lf 105015105872015) (lf 7822176177757792567324) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 8265096213702441074752) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 1130531063778312272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13745439023113) (lf 878307491057238046) (lf 1153052357631524902) (lf 13745439023113)) (node (lf 31339772698647) (lf 8264916051025648255006) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 936833943771676680) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 6789140484234552836104) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 8781587004781436207116) (lf 2483101701)) (node (lf 95119098552453) (lf 954875284275494988) (lf 9076897076931306881104) (lf 95119098552453)) (node (lf 1548459) (lf 7822338313941447966760) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1130531059751780372) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95118293049477) (lf 3359063) (lf 1062930883168043028) (lf 95118293049477)) (node (lf 8560118005452542083208) (lf 783709903281045528) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 116559910174766) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 138001997414448) (lf 7584161895) (lf 7584161895))) (node (node (lf 117108525670547) (lf 864780748853870616) (lf 7674674287159932289060) (lf 117108525670547)) (node (lf 35737416605737) (lf 8264952078723155656732) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707800064226900869260) (lf 116561923440716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 1130538761970434152) (lf 1974385) (lf 1974385))) (node (node (lf 10268876937) (lf 864783498371137576) (lf 1098986069003108400) (lf 10268876937)) (node (lf 101717107859607) (lf 7896017198347805163550) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843415) (lf 1130484879725854732) (lf 1843415) (lf 1843415)) (node (lf 7986913385) (lf 882780298319101960) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13221798021) (lf 3473717) (lf 9076473702282449567758) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 14362894422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389140541) (lf 138549740404776) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 1130531059885998102) (lf 1892515) (lf 1892515))) (node (node (lf 43433863667727) (lf 3162467) (lf 1153056754470141972) (lf 43433863667727)) (node (lf 59926672416781) (lf 7822284261949826400280) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503777927) (lf 8265060178308352278580) (lf 15503777927) (lf 15503777927)) (node (lf 16040943787) (lf 1130511270958104632) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 756694358065217564) (lf 8781695104366632828964) (lf 1237015)) (node (lf 16308953267) (lf 7822338307344378200092) (lf 16308953267) (lf 16308953267)) (node (lf 6510223439) (lf 131955623329876) (lf 6510223439) (lf 6510223439)) (node (lf 141303419363565) (lf 630578717843881992) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 846763051944411276) (lf 918828892922937388) (lf 140753058463792) (lf 846763051944411276)) (node (lf 31339772813353) (lf 8855355976573503766558) (lf 31339772813353) (lf 31339772813353)) (node (lf 614427) (lf 1062934733606715404) (lf 614427) (lf 614427)) (node (lf 14020088513050675216444) (lf 8560226073697495678984) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 882783596853985294) (lf 11208351879)) (node (lf 26940786663461) (lf 702645109988229144) (lf 26940786663461) (lf 26940786663461)) (node (lf 16980091037) (lf 105564659515436) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 1130517866685792292) (lf 6778560549) (lf 6778560549))) (node (node (lf 401423) (lf 3408241) (lf 9076626829067826954262) (lf 401423)) (node (lf 1062952877763674252) (lf 123155503644696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15637979273) (lf 105565330604086) (lf 15637979273) (lf 15637979273)) (node (lf 139104127639725) (lf 1130533261996294212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782161559) (lf 963877533110681628) (lf 1107976775717486630) (lf 118209782161559)) (node (lf 134702591025331) (lf 9298239962830412316700) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 698139315229851656) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 1152999579059339272) (lf 16443662547) (lf 16443662547))) (node (node (lf 253981) (lf 1008901984982138926) (lf 8781587028970692018232) (lf 253981)) (node (lf 4362543145) (lf 131951999451166) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956932425629850) (lf 137998239137806) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304157569216) (lf 666609713886167052) (lf 141304157569216) (lf 141304157569216))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 1107962482066325516) (lf 1138823)) (node (lf 303139) (lf 12215148598) (lf 9076870049835984470086) (lf 303139)) (node (lf 516157) (lf 9297969753449839362088) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 698140415546802196) (lf 16980353181) (lf 16980353181))) (node (node (lf 11476787339) (lf 3490125) (lf 1153056754067488782) (lf 11476787339)) (node (lf 101716168335525) (lf 8264898033328603856920) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620231151800) (lf 7822284274044454305838) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 1062940781927301158) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 3383707) (lf 9002758795676143108132) (lf 14161207443)) (node (lf 1071952929991475342) (lf 7527046286976412385308) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 117660629778496) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897071) (lf 1071971070926241872) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 31337759301641) (lf 1008895937332641822) (lf 882806686598234160) (lf 31337759301641)) (node (lf 65424633159703) (lf 6641611579735509680158) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1062934733338279944) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041811574325428) (lf 9002749773083725561864) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 8707908114877520871436) (lf 2483200005)) (node (lf 125906229502117) (lf 1135019267223158860) (lf 9076861061328427384936) (lf 125906229502117)) (node (lf 1564843) (lf 112161460944936) (lf 1564843) (lf 1564843)) (node (lf 17248821469) (lf 140747891441684) (lf 17248821469) (lf 17248821469))) (node (node (lf 774704907278172292) (lf 3359067) (lf 7674674278363839266836) (lf 774704907278172292)) (node (lf 3154485291) (lf 6715425574329711493144) (lf 3154485291) (lf 3154485291)) (node (lf 11953940565910645915652) (lf 9298167915131978907694) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257833) (lf 138004279394352) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516071190661) (lf 954852741401444376) (lf 7674728330355460833316) (lf 99516071190661)) (node (lf 62126769446957) (lf 7822239228152575868956) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523139655) (lf 131955086458956) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856913489) (lf 1099008061853302892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 1008898686447255592) (lf 1098987168514752560) (lf 1269787)) (node (lf 135801968418967) (lf 7084369466302363254814) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101239449) (lf 85221546786828) (lf 15101239449) (lf 15101239449)) (node (lf 1693418338862825528) (lf 1062924286098276360) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 7305649321597894688782) (lf 2617319431)) (node (lf 100616656707719) (lf 15033983072) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094009373) (lf 8855220876281263800364) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 140754333909014) (lf 1990851) (lf 1990851))) (node (node (lf 86871016292486) (lf 3211625) (lf 7305658333195195957270) (lf 86871016292486)) (node (lf 90673421184014633310388236) (lf 105563317338136) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15637995717) (lf 1008905279020580916) (lf 15637995717) (lf 15637995717)) (node (lf 62129722712141) (lf 1130533261190987832) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 47832447049751) (lf 783715955829489692) (lf 9076861023945032040484) (lf 47832447049751)) (node (lf 31339638579237) (lf 112160655638556) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965261) (lf 131955757547606) (lf 7583965261) (lf 7583965261)) (node (lf 141303419363537) (lf 9002641686692668473352) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8117414155484147122316) (lf 954870334929666092) (lf 140753326932016) (lf 8117414155484147122316)) (node (lf 35737953558553) (lf 1080950779504345118) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 1130537656284774412) (lf 1810635) (lf 1810635)) (node (lf 141304224719069) (lf 9076734907762302648328) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 1071934784022118414) (lf 13356032135)) (node (lf 31339370061863) (lf 9297861658262689251352) (lf 31339370061863) (lf 31339370061863)) (node (lf 4228309039) (lf 1008900880974069804) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 1130533259848810532) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288440841) (lf 3252619) (lf 8781541974282720559126) (lf 3288440841)) (node (lf 61026184060967) (lf 6420178592157042720796) (lf 61026184060967) (lf 61026184060967)) (node (lf 1908873) (lf 116560447045686) (lf 1908873) (lf 1908873)) (node (lf 132507057823917) (lf 140750642962500) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488007) (lf 1080971123422527516) (lf 1153022670817132582) (lf 100615985488007)) (node (lf 134702859493557) (lf 7084306415907579953182) (lf 134702859493557) (lf 134702859493557)) (node (lf 46734814781461) (lf 738675560167014408) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 9076464691784659927048) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4362330137) (lf 1135014320159031342) (lf 9076843020541638803512) (lf 4362330137)) (node (lf 106115288719541) (lf 7084324435803647606824) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 1130511268139532302) (lf 8389402717) (lf 8389402717)) (node (lf 1157563658807279808) (lf 9076473701182937939980) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 9002839847275296391180) (lf 1204363)) (node (lf 1400995) (lf 954870336271843392) (lf 8781695128555888640080) (lf 1400995)) (node (lf 516147) (lf 100066832859176) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 85222083657748) (lf 6376054863) (lf 6376054863))) (node (node (lf 1155085) (lf 3490127) (lf 1153003977911222292) (lf 1155085)) (node (lf 128105521160359) (lf 6641602569237720039448) (lf 128105521160359) (lf 128105521160359)) (node (lf 140750441906360) (lf 8265060175009817395246) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577847527) (lf 1130537658029604902) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190542357) (lf 734173610880778264) (lf 891802890870849572) (lf 46731190542357)) (node (lf 26941189365801) (lf 7084333436405832597532) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724033677) (lf 138551351017536) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090799) (lf 1130538760359821392) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3825410057) (lf 1135014319085289502) (lf 1062950674377408560) (lf 3825410057)) (node (lf 93696104703966975552176150) (lf 783713201815928862) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14967038103) (lf 1098963530357309448) (lf 14967038103) (lf 14967038103)) (node (lf 7986667575) (lf 6789149491433807593480) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 1153051256375050252) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 117660831105102) (lf 9076870070726705397868) (lf 8412526037914533249156)) (node (lf 1466523) (lf 8855392010868080934952) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 82466593529878) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 3490139) (lf 1153029266679037972) (lf 7527046286980775231620)) (node (lf 15772000427) (lf 8264952076524132401176) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 7084369478396991160372) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175145129) (lf 138004682096688) (lf 16175145129) (lf 16175145129))) (node (node (lf 117108525670533) (lf 1080953530968047640) (lf 8560181053094384680996) (lf 117108525670533)) (node (lf 7583834161) (lf 100066027552796) (lf 7583834161) (lf 7583834161)) (node (lf 61028197523471) (lf 1080987063388209230) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695729) (lf 1108016358472204398) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302683) (lf 1135014319756378152) (lf 1071971067906097200) (lf 1302683)) (node (lf 7010591510958326464662) (lf 864777995108745246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 882790748511567884) (lf 778333) (lf 778333)) (node (lf 2056315) (lf 140746615554056) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617434119) (lf 3277113) (lf 1153011674090078222) (lf 2617434119)) (node (lf 127005875364007) (lf 16912769148) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559213) (lf 8264952087519248678956) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 137999715532836) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 3342697) (lf 936831191234248726) (lf 783713206178758790)) (node (lf 130303739125925) (lf 112160387203096) (lf 130303739125925) (lf 130303739125925)) (node (lf 1908935) (lf 116560312827956) (lf 1908935) (lf 1908935)) (node (lf 62129722466349) (lf 140754334187576) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87421443301523) (lf 878301993364799516) (lf 828753594659766310) (lf 87421443301523)) (node (lf 64325255864341) (lf 8265096193911231774748) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948557) (lf 138554572243056) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731837160) (lf 6051171642093026263048) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 105014031999119) (lf 1135001675037114412) (lf 1108019656671526960) (lf 105014031999119)) (node (lf 3825655833) (lf 8265096195010743402526) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 140746884603916) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 9076870015751124008968) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 92919001325703) (lf 3260741) (lf 7674674275065304383502) (lf 92919001325703)) (node (lf 57728185999399) (lf 6641539518842936737816) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575599) (lf 8855401020266358947884) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 140748495478820) (lf 16443547813) (lf 16443547813))) (node (node (lf 5436219405) (lf 3473785) (lf 1153035863883120662) (lf 5436219405)) (node (lf 91276186993368266130636814) (lf 7526983236581629083676) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 138550679928886) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 1130531063107223622) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6715326495144419672198) (lf 13087506460) (lf 8560226090190170095654) (lf 6715326495144419672198)) (node (lf 134702322458773) (lf 8855193846986918133790) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879316) (lf 85221278351368) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566517) (lf 7305586267904576503816) (lf 8389566517) (lf 8389566517))) (node (node (lf 6510092319) (lf 918833290969448500) (lf 8707800059272789360708) (lf 6510092319)) (node (lf 106115288719513) (lf 94569274638376) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820701) (lf 1130517865209397262) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 8707601870102859120652) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597587) (lf 3195173) (lf 1153029266142167052) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1135012670153392192) (lf 9076861048134287851600) (lf 88255274378863047984037892)) (node (lf 1007659) (lf 8855301938875533361192) (lf 1007659) (lf 1007659)) (node (lf 15101321375) (lf 1130511268542185492) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217805837) (lf 3244369) (lf 1153011674492731412) (lf 42334217805837)) (node (lf 128104447385737) (lf 94568200896536) (lf 128104447385737) (lf 128104447385737)) (node (lf 1614019) (lf 1008901980485697582) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 138001057775664) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657363) (lf 774708756306296856) (lf 1071946878650023972) (lf 86321931657363)) (node (lf 3288719401) (lf 6715425576528734748700) (lf 3288719401) (lf 3288719401)) (node (lf 130305886822541) (lf 1080976068271784012) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 1130533264412213352) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 101715094462601) (lf 783718705078321192) (lf 140749836845104) (lf 101715094462601)) (node (lf 135802102669491) (lf 8855220868584682405918) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 140747891343368) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928128694) (lf 9002758780282980319240) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11074117765) (lf 3178801) (lf 9002677718788222386190) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 1008922877850550356) (lf 1153056760912593012) (lf 88858040197222780681601030)) (node (lf 2056347) (lf 117659019165736) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 1130504671606538262) (lf 1876131) (lf 1876131))) (node (node (lf 5301854223) (lf 3440993) (lf 1153049057888632852) (lf 5301854223)) (node (lf 1417261) (lf 8264961083723387158552) (lf 1417261) (lf 1417261)) (node (lf 12027664488512300269574) (lf 8265006135112823734324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 17180262427) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309074) (lf 10939990040) (lf 8781587017975575740452) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 8265006121918684200988) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 117661971955796) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 140753864188020) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1946329101) (lf 878297596391964716) (lf 1062977062656868400) (lf 1946329101)) (node (lf 9076653869361651826838) (lf 9298023791147809767454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 936833944040112140) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 8781478916191355863048) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 8560036925811680657422) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 6346382606463792283672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685058205) (lf 8264961094718503436332) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 1130512369127571492) (lf 7315693637) (lf 7315693637))) (node (node (lf 5435940877) (lf 3244399) (lf 1107967979624464406) (lf 5435940877)) (node (lf 130303739076749) (lf 8265096191712208519192) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077637) (lf 9298239976024551850036) (lf 15638077637) (lf 15638077637)) (node (lf 139104396091627) (lf 1130517868833275972) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 100615985504407) (lf 918841536836894748) (lf 1044926379994775590) (lf 100615985504407)) (node (lf 93091568025198314593337364) (lf 8265105201110486532124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 698134917183275016) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011597586640) (lf 7674485120582419595272) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 999903581552459926) (lf 819750800632234030) (lf 1153029269094957112) (lf 999903581552459926)) (node (lf 31339638497305) (lf 117658348077086) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056403) (lf 1130493675953225742) (lf 2056403) (lf 2056403)) (node (lf 141304224686273) (lf 639588116121894924) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10268778629) (lf 3211591) (lf 9002947934765865107470) (lf 10268778629)) (node (lf 57727649128485) (lf 8264852997332330070040) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819226783) (lf 131952938975276) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 1130504672680280102) (lf 7986815079) (lf 7986815079))) (node (node (lf 663601) (lf 3219847) (lf 9076870023447705403414) (lf 663601)) (node (lf 91277957943850287122137102) (lf 9297870667660967264284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 1008911876090347584) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 1130537660177088582) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7896026205551489900678) (lf 783715955963707422) (lf 1153049059096592422) (lf 7896026205551489900678)) (node (lf 9002839869819446395028) (lf 7084324430306089467934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832803989) (lf 882790748243132424) (lf 14832803989) (lf 14832803989)) (node (lf 139104664576181) (lf 9076473698983914684424) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 532509) (lf 1008905283517022260) (lf 9076861041537218084932) (lf 532509)) (node (lf 101716973658265) (lf 8264925063722461151272) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101305037) (lf 1130533258372415502) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 8707610877302113878028) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p35069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26129d5c47b076d4ea60838178a0fb152483e53a5a7124e9283ec0c10e2241f268ec5490aa2153c68e421f841e00ac164821ea6df041c0a05365a6ca4dbc7f080f320d54e9e09c837ca74b344c1028ae6a747022406853a1811203329cfc08901654e763dd87e88f3f1e7c32187a2a73746d48db872923654e6637e87e4a6f34de49cbc1f9040e2d929bccae7261f08045385277836e49dc2f34127824e4de2540c69f04c529b698781f914da079c54052c588ee4b12986d30d272b079c5415391a7222b3c9c9c1ed17814e46102938f83e62a0a9c6c1ff14e14e2e0fc8b44a713082c9c3c207159d4e1623182e2926724cc1058207124d24ce50c820512654e0e10382051a254df6984937c90a323d442853818f2e2b029bfc49f0cea12e4304858724854df69bd8a6b03ce29fa9bdc1ed03f22bea9bcc60924854dde31b871ca6eb4dd49bb820b03ea29e29bbd37514fe07cc564537583da081c1028bbaa6e70b8c17482b5016107360da81cca60b4c1410582070402298a9b8d371040a07cc0ff8a5aa6e34dc453181e714f14dc60f681f915e94dbe07380db20094db604480b0a6d706ec0da80b0a6d3158c3b753678112033a9b2c0e901ea03fc7ef5363842e0ad40105361a49e100409d535f8d1e1c6a9aec38904894d6e23b848ca6b30bac38f53578026194a9aac68d26a71274260535181f640aa9a7c6990e354d3624e805b09854d2e19f8440a693011409e5347842a1a6c3295345821e164c2b55343852a1a6c030825ea68323fc401484191de210299fc6ab04864cf639088cc907f23f441f533b81fe03cc814489ba646226a99cc011002e033a99bcf15266b1e9c78b533385660c2a998c907114723d445152578f72495a3b5c6530f7a1dac2f3532f893a0844412887d048a1e5c261532d8d1e1ae2995c46b090d23ce48387b10ff31fe447953298bde1f0a993c49b095912f624e84bca64b2074991c8fd10f94c86107821e8f8b1ee43e2531f81da03ec07c90048f871ee43e14e459c4a06440c28d8b00be3912707ce0f1ad606146b34e0f8322062c707531d8f7211343e2531b8e8e19bc3e687e5252e4c623b3c7bd0ecd4c662d68784a62f126c32d84ac8ecf1d9c2f353158f061f5a05cc1df08fe035205ac0b5000e02e2463c47d118d4c4e22886d90f91077e0db81dea62317e43699256915b22b440c530f94da07b457e530d94e24c2e0f68b00a613081c983c20103ea296a982d30514d607fc564530583f2081459f47d98c161f620a2c7bb0fae1f643b2866f0ca504fe09f80090289125e10980390cee0dcc14d8236892b125c2118494a607005c0088621019d4c06046850d0165132603684a10b3e1a7426452ff842a0e9c14b8260a5fb197410f52fb8b0a16d297cc69504c14b861da92e0a5ef023c18080cca5eb19ac35c52f3868e1102978c33f07714bbe0228140a5db11842328238a5d721cc25752e9820e05f2973c49f0426011c01052e585660b82971ce051c02179a43cc8b910f1207e47f881ea5c31d943d052df878a2a1296ec1090881208e083804306ee05023fac7f5104502560dd8094a5b7024406752d98d321a8418652d7a54a379296ac22700414b4e1808440a5a31afc38d52cf8d3e0982966c21504c54b2e0838176a48f180c92352c988c6072a448c891121e22ea098c137024e0082091c12302620082963c6490f0d4b161598310839718240e552c389421322960c4a10d421322957c1b5255d4afe22c8492a57b17fc2aa8524901b116c249411d901a0472956c1b525594aee487889091b323bc46c52b98eca1e12425c5ff0a491ff63fe884aa56f1eec3ec52b591fe21ca959c6a104c1225646c88ef10e91fee3fd8894905f241441752b1a4a622f2453c8a7121e2402456c7f91155214e45688c510a54a8e0da92a2a55f1834956c45903994aae43c88b910414aa622b9286a493183492452a38c1e4a8a953c87311fe233a952c1b70376033a951c46703994a863bb844d0f8d4a7e94a929d8d7e1c0294dc84511ea241a94cc2b306194a5e32186490e354a5631b86390e354a4e34b879c91d31fec4745269889e49a2948c457091949f6225927ca51f1004246528d87fa493218ac3c1086a0c52945c0a903994a2610b821908814a1e15982e6a50b13dc2f352838f76119437e87daa5031aa43a0525f8f72497a93fc065019d1ffe3ff884d072949f63dc85fb0eee1f1a3fbc7f7090d49ee112845d05c149e606581e0a4ef043c0ef527590ce210e4828842a4e7128c25285e6a4e31d943c4526f8abe15da936d2550e8549ae36a82d0a4d317ec36a87c8a4cf0cfc481c2b308ba1102472c7b907ba1ddc24387c50fef494c43345b78f72114436a873f11ca239c3ff87f71122240c3e485b70b71499622f812b2485498e0e681c908be0502930c33d0729497e2fd87c6918f06dc0af81de8e472074390c8fd1049035639086410e45034e069800f01a921b63fe886c907b1ff441e47f18fe2231c31a483b91d620ea92ec2fd11ca20de4878836a4b7041c0105259836e078292bc73f0f9249564739253920a240a928c05d019d205648788148b7316e429c524f87f6493622a848ca49711741715249836a02b4923c46303994916324863908ce183c92181cb0fb604ac3c541cb836a04b40e55243836a072a920c4f50a45) (ReplayFast.packedGroup 6 0x23fc45c88c910e6235425786ab0ada1cdc8a2913d0d7619bc3e687610f09074e13282110b16030c97f8151870a1e5ca1940c39f16139489780312276196c3408e651cc2209c415856f11fe218c3c988c910e6235c043c6bb2289000e108913b0d0212747c588cf119a23fc47e87f3101e209443e800302a2091c26080c305d6021c02e905082a73e2c1d981ab052a0184a029143042a426c89d91350d02399c73187a7228213948978571219604142c7815302aa0e1412d8409081611541b3847708820c040e94571a2763e2c14a8061280a450c3d391410356085489a8e671cc60e9c12d82610812102c34d845506ce11dc89f84410602414429b8adc87db3e2c0be800901090ece893909b227644d43408e651cc20ecc86583ed225e196c408910b042209dc3d591430ade09141c293f48adf00c424e8827105623fc4318873110e12b425784c3098215c42b7861709e622ae2e488ab0b2120467c583b3219644ec02f91271022215ca2948d3810a001c0684857842a0ed49674811a276514c89d86a50b3a4ebc34f946487db13947c543b3a24e426c89a8f8b07da442c0308a8107650fb689d827727ad0ece84d8105224e3e2c89d911905124f5c8858215287e1394897865b28ea450c34f88d304c223841c283b31022215c0a8848515120fb4246845908b611541ab8a5d228207ac93885ad151d50fe84d91272276446414493d722163e2c3d591430d3e13942d585b1225e4fdca1f4a81a26a446454080e720a12a067c5909b224e09949eb910b22320854082913b0d0212742728a80a8c74f6435553d7a2761a0424e8f8b2826508c3d69143104e20ac8a088ff10c6139443988d7225e196c01893e1095e44f42b6946122892a06897865b00624f5ca3a91430d3e2a04184913f0e621aac46788cd11fe23f4439887d095e130c2b9858b28c551d61c58154a7af44ec32d8265070a094412488d311c220449eb815091a744ec34088d32823504435554738752102a384c60d0e11501610a9404a89722f4450c90511414b0639486aa8d9f01bc96046bba276126c32d84ad0c6a1aac27d86bb0e4e1b3c89e866f289551c624d84aea8df0844122542384221a0ca11546d88c211029f7c21128820bd49f7546b8e4e1f9aa2ad455256551a61da9464a8cf01ac10a83b51501519689d87ad28c71e843b29140a8c319bc9fd53d584224f52a2fc5c9115722ac47a88b2a8bb01a4961545b8cb619f439886aaa8b34504a2b87a72285515e1d593f48b0f19d42c35455870a1e7aa02c69f2809514689d8681093a130c2c59450a8a71eac8a15411a2761c9c39b8731282244f2a28d13b0f5a1eac8a091430eca513e34f879aa89b19bc35f944b8f9a1bfaa24c7370d5515e62bc85e691bf23bc46f5447858e197c283941aa843068ca104859921e2164210544589ca44baa21c45d07014f5e0e880d29f174f5c7c554418d0a14dc9a9543fa136449c8a0837f06ae15cc605543d870e4bfa89dd13b27ae13bc7c54ff5810a00d47fa80f3223105fe10a817ea5f3085497c543b806e0212a1cc45705c1074e0e99050a86f061484d54358e964cb2a19c79f228550c630481c8a85f1a4435c542d886a0c2aa15d323098520fe41f8824a8534a4c89f5427884e0c2aa12c475076e10942465423870e0912a10c59d075605eaa0fc3750b0a1e2aa0ec36d06ca11029aec21126b9506e35e86daa83319143238020a82f0e74220541585d60342a09c49d071e4f4497f93e5a7ca221228ec51d0a22179aa08d2d1227d503e10a8260a81b221438a88b911c5161e2c383750f15502e108804f26bb1a2c9ae54098d7e1c0aa03c2ef0e2950161d48260a807126c01484aea803066c97453ff8e8a1a3c38f53fd8e8a4b421c1c3830dfd4fee3b287cd0f094d069a08872a7f3070c0a153f78eca1e6a97fc2110d1a0912062c69525fd021e0a8800303a2021c06280d720a14fd62ce879ea7e71274108868d048a130c1c2858b0f414fc617580d6a7df22149f28242a7db160c09e53eba56a21fa9f4c00500224f9e2c2837502814f9645c8828a7c7175c29153e18422126c35587270e5244fc9ef8827105623fc43188c910e6221c25684c327a21b3c2c591430c6a1a5c3b0879aa7bf0844122888304860e148a182eb0d2e4a4c324871ca7bb1a5c3d293db8c921c922cbc5970b27164c2f353d9a64623329ebc0f922314f561778242a7a71c041c1c6490f09055624d80590b1e4f441c1815491070e3c9594153893a130c0a983838706220a9e8c6890b1e130a9e7c8d5100f01d41dfc8b9100d0ef61de842d077d4f3601a939ea7971e141a18788a567084495953c9800a05e2959c68300ae09121c1c8e110210dfe1c1842506fd05fe03792b282f705fc008817aa78f084c01f8230a78b0f7c1e383d915754f0e1f583e715611e3e083813a8f131e3c31d87888e13005c05192628e0b1c2431c8704a78313ac31953bf8c02156c3ee8632a77b15542ff852ca7771ee42fc809d26261b6416893b9921220ce47588329a131ddc3bc8d08a76f4edc56d854315a94ede2a7854915a14ed6103930ea7670abc17e53b18cf208e29d7c3b507560a8a2dbc549066216da9d6c089015d0e963b2878683c310a4211861f03c10e7e1d2839f0881098e23e847f04c5245e9d6892703e6245a9d6c1ed040a)) (q (ReplayFast.packedGroup 6 0x243e22893ba920b1efc92248ff88a249aa47ec1a927cd23d6396944691df016ca0948eb893a4f42470c05b2879235e10792fc9197081c9bd48c58f724c4a461c7bb262922e6306928a8f971ee43e54223841e088a110c20f044107060d881c08953126c25444ab893612aa0eac1b303a9091e1088246847f084411f44c3893a130a121c211048509061088240916f11fc93c48b38f7249a2437c7b925411f1e3dc87c6897f127425f47c98f721f2242ac86f10a9204e4378812916323144584897918a230a447c8c5112d218e462888e9013218c404488591722212446c8eb1119202e475880a908b23d4422485d920a217242dc90510b522264828888915f243c457484d921e213244fc8ef113d206e477881a8c6b232c31a45c99166172245ac8b50b9122be45785c8916322dc2e4485d91621722210c85d0841217e42f842090b7216c21048c98f9a19bc9e9487d8c921c0243bc68d00b614cc9a94873836a50c2430c0552881215e0d493e89057016c97f4263842a098a412c2132761204610a93428fe71ef49b4421f8cc2087a3edc4a526891f6602d93548faf1eec3ec47d588ee4a423e9c21325d91e5603392f68edf06d49234111837204423b0c7bd0edd0af610b82bc84bf085412f425d842a097227cc4a309f1071e0da81c6839306d40e441cf836a073a11cc213047108de10982368467084c1194235842608d212dc21504b512e624f84b88d971efc36545718f761f5a2b7c7bb0fa915ae3dd87d2869708641a544af894a15aa118c213046107760db81dc83c706dc0f141db836e076a256c7bb0fb50fb6229925e876701ac42b40c580d60312174c60b2505030e21a842f0771000e7c580c300be000c1f68ff480070ba489a800300b6442c7c580c3052a0eca1f6c2e9226a000c02d910b01863e2c0cf83b38766449a1b3c15700410ba626c8f8a85cb1c9c38d41d385ca109c17440c381863e2c865805909b244d20aac5c908421e5445b4105802e02ba061cf8b09b2000a043c2730185000e88c810502aa449c0e9909b010e44ec89a8681093a3e2c2b791430f4e45148a084e5225e00c4001910b04e6030c997913f11fa21c446684ad0ec21aac27d913d0e4e5132130c6bf0dfd000e0828155224e074c84d8f8b22761e9c8a084e5225e00c48a2808700be000c0c19135093a399c73182150ae20a541d3887f0816102412d826111fe122424583670c86191431b864110e6110425784ad05720fb42b684fb0f0a13e43e785968adf05548939457020905560828147000644ec89a86811f16399473087ab07d60f5c04384e5225e0ecc885815525fe15bc84d43b3876644ea082c003219650dc88c90cb1022442c0439135227609cca09914300061a0424e80c3227e1a5c082886310564bfc0a684c3110a22e446a87f290233e2c01b8003030601844089127052a0212408d13b226a1a0440893d9010e44ec3d687ab0d7645048a19145227a1614a304811a26a51442b89126901f11ec9334795918a21822b8cf8b0206450c14a80610006060c89d91350d02127426193d10b16432c1d383ec8207018414a94048007000c04391350206442c0aa912703a6432c2b891430f2a23f446691190fe744ec340827301861aac89f87270d2e4f7c08287a390c620aa3cad13b02aa449c0e990cb0ae2450c340849d104a21f4261858b223244ec13994548ec309cca244571a2761d84a0941d39f16069c01b913b00be041c9f391410f4e450c1d5859d28010556043913b0d0212743d687ab04ee45048a191450b0a1d94a30913d02aa432ca11882b10c6221c46b84c30d56162c3948151227d05560438f8b034e44ec340805f020e16740e9815111fa44fc46692c082073e2c00181a7006e44d489d80610ae2432c3ca9127052a50148a184e50f4e44bc8a0858506ea10240a08385020605523cac003010e44ec89a86810f5a1eac8a09143228a1614a28888511722354a30913d22321aee14494488ae344ec2b8912707671eac8a1869f0b3a51a2122c2772845074e108849d104a21f412284c3070a162c0be415389ee14a208ec39b0881021e7c5913b0cb65112001cf8b076606ac0a9910b213644ec89a8681093a021c865811d0006450432c87a72286446413980c303a644fc27283850d2e44bc3d185730b4a2a2a0e9d13b0cb23e2c95984e5104e44bc47f80310ae64baa001d13b0ec2000a0a8c6970f35000e0019118823b44ec340849d04ca504c88c91430006450432c80c3227e1a5c082886310564acc9ef83850e4e1e7c355858b28562332082d13b0d02235ca084003a826450c082913b0d023e2c2728765225e196c0188003070a50a4061c2110d75000e89d865b2826450c340849d2566000c41393e111fe44f4439866f228a12bc2b693fa810f3e2c0d5909b093a44ec02f81d309ca44bc32d8031010e45043d38573228612bc1d5859d10ee10240be88e1069a040c08e4087a1363e2c0e984e5225e00c489d81ab04221a0424e80c3098621fc44288ff11722324439882911aa05443b08f8b09ca44bc546859d22861e540434151a2761d8497f40c38b1605440a3913b0ec2084489d8681018609123b0c2732231074e0a3913b03a6516235dc2ef0e624cfa260d33d0d55074e7c5911904ca084489d8681093a1394897865b0062074c261887f110a) (ReplayFast.packedGroup 6 0x4eaaa7cc6ef0dc6194a9ddc475277521463bb8850a9ef0fd424654f58f62189ca79c89711f153c63548742a9df0cf41e58818a9b71194a6d54ed844a0de2a75c33f06f953a62eb8528916322c448554e78fee1f1aa72c24f076d538e19e94d58ef62062a4ec5f50f6252743e347b38d521eca428c33d10331134a6a439588e218640a7879703aa0e544288818a9b71804a6d54e18c06490aa6fc0d320e12296135915e8ffb22943fe8360a9bb204c45254db8fba5302a6cc2e129af19cc11b54d586be211448387c6a9a71aa419a8742a9a349b43e154cf88ae529aa66c7790f61532e11e8392a99313cc29c54c780ce0082a62c0f91ecd530e2a78e60a9831bcc95b54bf9216225c31354bd8bea21baa5dc3750f1152e66cc818b1c9552de30f88c6a96b116ca5354b38ece1e2aa58c1470ffd52be94d835ea95b17d43ba87c6a9571dd41f654a98272490aa53c4770925529623b8310a947180c93554a1889217cc04f81c182360702a4fc4010929226634a825c907b20f444c549d8ff2241aa4dc8631215526633b8232a92f241c3fc87b496172c2c54881e516ed525627c85e6a92719bc3c386490dfd493623a83ef249952462c28788a91f010c118548d84920c2aa45c6d9206d52263368232a90f180c95654858c060732867c47507ee12427bbd0cf1eee016c02c8f729eef433c7cc80571eed433e026804f00a2433aa41c19927515206336947f807208d29f2c107033a00f49f241c5807a050c0da81c50bcd496e032925aa8fb1a34121546d8f161e1419f946ca8f704241a554798612034241dc2fd1076217a9f5c5490a9e4faa948c573252151de39380d4916b1fec45a53d180ce4f42a3ac6490f1551a622c848ca8cb216441682d0a8c700fc11a53eba64e4fac3ec521f8086487aa2cc62124b1515e336932ca8ab001411b5453852608daa28c76906954fe601e93f8a89b01ac1d3940ea88f010c33b8377046d511633c80470971510636382bca82b00a403a53d98c9218e43c553d58cba19f4398942b288148de08383710281473632d9236a06b19f43978531288d3f5681a8fd501f2473291bd471264e17cc2af922f8a16223445a46878d0e4f5290fc29d0cda48361b882368ccb0d5433251ff8cce4c9a332c66504411b2e27a86caa3e30cfc1dd518380ea4f64400514f8d42097a842c36b282940d681a8035210a099490691f103564734277922f04e6460c87dc06101094216a2290850d0243ea842d08521f713bc9175085a39a453c87d806100ba460c842913d0e422334a249236a1f7453c81a91cd09d6139490f91ff289243ec46691830e42016c43b8243210a0bac9d15035a06a473427580f7243d512639d86aaa41b13bc9065447a8c64d4a2bec57d0b2d504e99392a70d554836917920d246f13ac90f520d89ca47fc8e6828928261cec89d9145119a40d426c920d21f6460c42790852287017404493d8a1f7473439d9145206a00d489d88cd2646018491b935300b2015487d90850342450aa09d413245e1a04a22c4d92419510601582c3264150fe0188353044150f602b838728dd453e32d84e523fd450e8a1914f010948de8e6873b0d0201842988533246e42148a193d1229f0a448a745c98aee228c2e454378cee08daa19c45d250d056e0ad8110a86319b411a542b903e233c355542990f61fd4110542380b61a349ea5413a39a13b4a09541585b608c2a09c0ff243d50463339321255651c29fdd40f04be08dc4078234a7eb19e411b53f38cf208d29f7c05f033e02129f4c03904614f9e40f8220a7cb16140a053e18256117c9efc60d2485450e019865d0d56233c95a881f264e4c8427d82bf2799213e34191428a5b213c1ca45278a4e173c29652c18e424f64415801725814146346805b05de14c482853d98d1a016c39093d7a82a090a9e9c6f50eb14f461848e66a28b451482a476d8ad21db4088457f8d02233c46692b526464c5c2a193528af315fc2bc52e18d3e4b829ddc3f709191b0e22082d90d864d0a9d8c475091d4ebe39d872f223d4dee19f8378a6d31a7c12f5355a56a4c9a15dc2bb0ca54d163d59122a687022c15e533f9cca000a997c47909254c562b685b4a6274a5499653118d1e19a43a286b8a5ff183493552fd8a024c5a97bc6690d710e761ce817c848b015c12252ed8d324b0a43bc05310ed4bae892911d263644828a1d13d0e76450a967c5ff0a454b061c2817ca0ab00b482a52a18eca0542948c66328e14a2e32d8086a5070bb4121527988460f02938c5d70c6549ae22c9242a4d311e40ed4c9d86820442644cc9d029e3222933c69127ed3fd67fa9129220e09cc88952638c1a072292fc02d0d024154923d3eb0985491630f81dca28f13dc04a431588f60c528a2d2a72275450e99e913aa28344ec32d8031119e4ad4a38513f8d024d4a89ec05305da1a0c121513b8cb61aaa89cc73b0e66451a89ad3e5105541562819316a0a341443ec504fa0aa413c29a913890ef21dc34682ed20a144be94b8150a24f1f8c24a511988fa442e30f9258a1971a3c968509b8c06072282ac5330a624152828c8870f46090a7facff5223609bc8864ff584ee0a248824e678d36097a53fcac914fe07a45354e6581d203fc8264e6380b64fca730c7b926212a360da9262810f1a0c04346bb8cae1aea540c68527dd))) (q (q (ReplayFast.packedGroup 6 0x356e16182c71cd9272e4e582f105da3a4a4e5c5e50bb6174c2f08de105de4b8a26fc1bb036e035a14cc21f085210ec17385e5037210c42e981bb036e3ac46d78eb51caa3b84164852b093e008410a830d1cf626f417a80d71bc9087e214843b05ce17940dc85d3037606dc14c8eb11b5e36ec72a82c91dc214a4295849f004208544bd8e7b09be09946ad821f1d4a2074346805b0e42090c17580d71396031c6f244df842a39ec4ce826d09be3ab2770ce55059206e40dd95830a0a141c7548ea1093e008410a8e7b09c2137c6bb82a504d626726ddcdaf1d6210a421d82e70bca06e40da85d30376084c97380210a563a8428389c90132257a4f7cdab1b4636a417682c5137913fe0dc81bb28550a6627f842908760b9c14c85e50372174c0dd8ee1058a0b1c6d4821325ce008429584a11b7627bcac08dbf144a14ccab949ef858e06ec0dc82c51b524b9c2e985e50a5636ac21d8431254a0c2c6d189ef05da1b644f149ef8c9619146d5843b085210c42e9830b1b461c7c176874f256e27baa15c235042618f40104ee1885210ec173829909fe3b842e985e50a564a94a155583837206ec4e389c900415606ac085050a0236daac0cdbf0a0e3b72a15c43b037210c40dd81b7061626f4abf8021139625eca1589c6aaff06dc4e689c912fa50ae0638ded0a0e368a770c42908760b9c14c85e5037206d42e981bb093e4b9c01089cb12963b8429489c70a86026c6df53f1a7e2099c13e8d72a7e339441388d6e9dc3137c27082a5133a224e449827f04e63942449ce6904ce3a2a27fc42908760b9c14c81b90376371c74784ff0042084c73682c304ce26744498ee50426371c214843b05ce17942e98ee1138e14a426f84e105493b860da809b1295356e26884cf0549224e214843b05ce084c7368dc7058606d44a585e50ba6129c295809b138d13fe214843b05ce0a647478dc70e1606ec0db849f09423b9477c802d0d1a016c27f8e6d0586199c13393211126207227fc63d046a13fc78e829f2855224e39092831dc113fe1328e8f09423be402d868d093e3b940168d5b087606bc0da84310cb64fc443c888528e24c9c82a9353098617cc27f855f0c2e2174449853901760bb41858951013e26fa9f8c05b0d1a06ec0db8829227a3b8612193f11bf90a662f281b90ba606ec10a8021093e18f429582991b8e3b847368235286b0a44a15c0ef1b1d3b860da82c32afd0a662e985e5093e14ac2508da5058a19844e482991b6e36ec0198ee11b861cdc340827f2856235a770c5d30bca127c29582c513920a646db850109d236fa14cc63d093e141c2828edd2b023b847779435053203bc6bf5581858a127c39b89d50e9e3bba6d2c63d0942127c0da8da5058e55fe4e48db3813625326d2c1b9036a36dc6dd8da90cbe08d4132828f05220a4c6d98d5f1b8600a402887370d021aac46788d5256a0efca3880750ada060c0ca813d1b4955d6214843b05ce371c6d781b90376372cabe82152aea0084132827f0c7a08d46d4557d9b96371c32b842908760b9c6d781b9086206ec6d5830d05de26f41628da9042600842508dbb2af7016c04349bd837206ec4df89bd004155d633e86570e4e06e40dd821500421aac46693232ae955e61628da8aaef06ec0db80e3019e368aabac4a11b762184ab9d2a51b45230e3038461118555561059554aae309241fc82a8aadf1b843768652aadb1efc36285e6aad7085c10a830aaad3182404880890bce10ac0e65567a54600f4a9f417182d605c4010556586ee5502ab1c2b90621558624f84a30a451e062f695028dbf1bac36f86528eff1dfc3c08652aabf11f4310817303bd557632186370f15556e23e815f03b50586310816103b95566310816103bd555e23e816f03b50b4e05481ce859f0b4c20982ceaaab08040fa8af4aaa711e43f6555184022562a04c7492811553e32186450c8e1e2c0938020849f093c1de55458f725512a97c5f50ef654bc3e5554d88ce15c2a85c60f2a1554fe307953eaa93111418c9548aa8319dc11c43138c1e5502187c313085e0c3aaa5c12d10e554b622f952c918b17b4a5f88c4aa930abc16854f1865653c2458c4f31161551e2af88aeaa8b22c43e454cd87ba5332aa1c60324c95506095953f88ce490aa9ec467254614643eb42cd8eee114436a87c5120e2424422883305990e5619e8394aa571804a95490f855e0c6c487553b88ee4a3aa9cc45b256d54de22a83fd092154d6033825aaa670abc06382fcaa631dd4a97c55f29fb53f44834361889208741f08360aa5b04ac0e354a1818e20f617e883d0a71204e23b928c889f113ca50877b10262434a8654758fc215c495b866f28ea1c0aa95c7e1256d54a62fc87c8aa4f1aa48df52cb874e01ac965552588aa1242a8ec8f307d9541604b951c86b7112419e83c7043a0d6ca8282d2aa4744948e795218ce608ca94dd29b06b9547e28585bf0c4d0b36195821d059a106c1ae551d8226071aa8dc2490619546622c8490aa2f1f7c24a55158bd6189aa89c2332a2319dc33984acaa1f0abc18e82d0aa1b1b642fc87caaa17119c95b54b38bf22312980c6eb260252caa84c467039553fe22294ff10ce121c20c84172a0f0b441af9505908a20c2a7fc82f108653faa81c4f30a15540630e8632a9ff0b4420d835ea9fb228c2bb54fb84aa) (ReplayFast.packedGroup 6 0x87c0da81bb1e1239a410f81b5037606bc05880af09f6147c15f82df1d424c5c72a887b0fea235a0d7c6811ab2025c73481af036a010401f8db31d4239542bf80b5057e235c40e8821264621e49a984c3264e13cc30b8543239915fe0208ea11b661a04734821f09f614649938ea910e215fc991913b0a924d4a799c00525493cbe46b932526a53c7628c851f1db93c260118029004e3a8472a851f05be02da77cc6590d553b9635f87470e3939c66ee88611ce139de35f86990e921c7a734c21f04ca272c7728e691126278c6af80671ced39a67348ead050a3952734c28b04fa39a2772c9cb09fe099406d8d771b16224c13f8d6e9cef272c73b828b01c637e273bc9cb04ca3ab41428e771ca9272e4e582651cef036c449c03f1125272e27f82651b461a544e58eb11b3d272e27f8da304ca272c34a8e771d6319a4aba49cb8d2a19a4132827d1395368e9f88e7b1caa09ac6bb4045808a368a728ce511d62362a728ce511d1609ac7344e5184f20a147284eb19ae609b46b74d8f8332021227fcd8f09fe01747588e9d01ce37a2758c4ff00c201740028eb101b603a40738dfd1d513ac66f0826f1bc9224e33982df046913fe4f1803504ca13fc0dc81bb1d62008410a88929d6310c46c78429091a39b2747ce8f03d207dc4b54e8f92b607ac50d4e6d836a06dc7364991930e251410189909cdb39b44c381ff128939b60f381f312b537f628c936a9b1f06ac6c74c8985ea14dc6448b96993715cc64d4dc7806a021227fc2df09fd363e6c78dc3800a00d44f14d8f9b1e370c030889389de224a6e1c2650109224e4498ead1b8639ea6c7c2650ce608d416f80da91973aa474382731e09087eac08f091b1e371c77c80512b263b9410f8e6d0066560478481b5036e13a478e82851bfa01d446595811e1218c47994dfd843e39b4ac08f0909d23c741428dc71df21a04ac98ee50cce00cc21485d310060efc95a881f11aa51c499382210d5615b427d834d0ef21c9c797855d0f1218c495b4dc7ab02134c784421f9b8e001401f821e9b8f56047848dc709d23c726e3d5811e12371c6c7c4eb1b1d371eac08f091b8e134c77c4dc7ab2a1a04ac98ee50cb603b402895931dca00a40da81bb036e371c7588dfd01624a9427d8067264e034c747887105d65642758c0e31d6156561458eb0ab27560426e8f08ab231c84121558f8082145c9b5558d887610a40da81bb016202d401f82e2ab1706e40dd821500de0082ac2c03d016d5606ac295811b8e14f421d84292b130b8cac3c5e5036a174c0dd80b5015e01042915585ab02371c29e85e50372174c0dd803f2b0a561c6fe80eb1d61561e758805d01fa363aac2d2e70a464daaac0d58101e2363aac0c0df1bfa025cac0558380d60e9c12d558180ba087a26fc06909bd4fb632b82790d55453e2fd84530f9136be037914e9b4706e40da93ec9abf357c73d828b1d15357e13882791d59356e27482aa81b7278c6ad8daf01da036c6bb805d1bc9356e07c80f301ce357c02e8da293c7278c2758d5aaaff199c14cc299264113fe01c84feaaeb1d4435c552f823254ba6add2a51ab54ffe0da81b712f2246c0f289469b7f1afc9ff4d5b9b7e356caba80eb1b4555d6aba8dbea85710ec218942aaafb09cc8a25579926a25ac0f289909b7f36fc0798d5a92f706d40db897b1296079448f55778d1e4ff2abac0f71ab555ce34a86b8aacb0b8438254358ea2367aa15c30d09bd506634a9418a58f4b1c3805419852e1ae2a04c0432ac94d6614986b89cb319c472c49e393c603e46ad49e39ab6278c6af4f2b8d361c6a770c7470d2e4b42760c7471b3d3a4e34c92d09cb31454a044e33a6b2090a6eac0510985372e35f93469b8709b472a4dbb923e02644894db787521e726d9c65b0cba3a840238e549ab736cc6d784eb1ab536ce75480f51b5d36ae4c781e9143136a64ce8099128d36960dc81bb28312c3e33489cb8d721d44760421f843e272c6d78b0f1d4200ec6ad4b0f939636bc758821f161e0b2472a80391ab52c3e2e985e5094e14ac4e58daf1d62141c10f842908760b9c5878d5b81da35da14cc29910412c3e0da8b0f006e06fc70b49cb9396371c6ad8d8f01ee13ac7844d5b939603bc6e349efa54a376a4f1d2a501ba358a4e5c21f139603cc0118d5f007600e46db8d5b1b52278c2778dc293c709fc46b882110f24bf42758dbe939703bcabb49c5837606dc18480d6937b06e40db8183032a061c72c8e33074e05da4bec507264d23d634a825e91b723d446d829990f24c9a10fc42908760b9c2f281b90862174c0dd821f0532084c10d92e709fe36ec010852b12fa26f41638da51b9636acabe830d0e5a0bbc6e186b713d526f62e985e50a5610ec0da84311b8e3caca1a830d1d1e0bbc4f1809f12a125f6214843b05ce0a640dd81b90426008431e823909fe06d421881b712fa253492781e913890a6610f842908760b9c0dc843103760a644f78d5b2b0626f418682150042127c4e595811b66372c39689d52aea370c3aa8dd49b6706d46d949cb9ab606d44a6809b1b8d26f66ad81bb036e26f44e58f2b05e203346fe49cb937a06ec0db80d7037206ec4e582150042127cabf4d5b9ab655e46e349ef8532087c214843b05ce17940dc84310ba606ec295849f0042085418684df139626f46ad89ef1b8d)) (q (ReplayFast.packedGroup 6 0x9c482f46e59eb23d6c1398f608dbf3d641338f568cff413482c826b1eb506be0dc81bb035d19962cc879e8a2b1f3426fc6310fc913563cb882a89834ad498b43838982090a14cc5150dfd071620082a08097199c14c4023804613640e24023838a12840258e69043e06d406d8d7709a6135c2668d871b1635fc39d865b0706562c011803d007e359c6b786df1b2e19bc26a88cf28b61aac6c9867f0d7e4d1c3b28d9a89ab4ad440f93171b4a13ec15f80b4870713346bf84d71b1635dc2698d870e7635cc341884f2276358c46680690e420e0c34c84df25860bac2cd824300ae35aa1c1c069285507160e28e69070613942758dc309aa3ab477a8f050cca4a940758df88ccb018402e8e8b10ee37e226ac665043e06d40dd84d501b5199606d8e69036a06ec05780b1057e13ec33286e500c2017499f865d05323b6476e8e8110ee37b2372c1b5037602c427d80af057e1b9432d8299254a36ca372d2a51bb50a6601982988ccb395475080331039132e02d8a80870719940e2804b1cd2087c0da81bb036e036c6bb8d8b070613c46c384cb0ce2010428f873b016e12e416f85b1054a2c2a1c1c04b01b613741c18d7e8dbf4a441ac94288707087c28c8e69036a37f405a8023007a00fc15f8d671ade3694a0888210ae621e46cb866f1b3e1f341c14665838a012c10f86650dbe036c6bb8d831b1635cc02d86e52b1e1d246bf928b1b251b96332804b0dbe35cc6c18d771cd2087c6c390511d82364a36fc21f0dbe036a332c21f0cca01844f186df806a2712332c727038a012c734821f036a036c6c18d8b0d02132cac78519138a35fc05a803f22760afc6b788cf103e3692265cd8b1b061a0410a8e69043e06e40da81bb09e2361c24f86710082147c01084b9016e01240338583057e0b7c6b18d671ade14cc0178f2e838b012c10f84ef286a012c2778d7709d239a40e284cb13dd15fe346805b0e4238ca265c68f1379071602584ef09c635fc2748d871b0635dc06d821f0cd239a40da81bb042a1a5458794191af6132c0e287650afe364c39985311472194c33287850dbe1b9437395848ccb16c42d2858515b64b846b381891ad515fe3b28d9f02a21694a3041c59af635bc0198667087e17940dc84290bb610dc2f0837b1b2e1994410887928e24a442b681c51acd132e10f8669283213bc02584e31afe087c06d8b0f1ade19a47348d7b1bba367c3e6838310f61fd46d284cb057e359c2c2857e870700cc33391ff28e213ec2b683829bbb35ec6cd87a91b2d376e76e80eb1bd936ce00180eb1bb936960198667264127be6c18d871b2641446b949c5836a06ec05788078dea02c226ac2df015d012e26a821f01b637f402580db100e27bc4e281b71ab3019c9b34b0f8526224a4f7c43b086206dc18680d3138b03f472d404b80961a3c4e249bda5a2087a46bc01526ad2076734821f036a06ec05880af09f60afc16f957f1ca9201e4038ea909aa235c752804b1cd226f4348881d1b4926f6025843b086206dc4de89ef1bca019c4e2830d01a527be40380e51d5126f606d88071d5206dc6ac481d9d7603946f2806700ca39ec4778e38900f087c26a8dfd01b513564de88071d4a001402584d5103a3aa2403c00513c600f44de8e17007e39540208ea10046087c0258e6900a2201c74e89ef2aee39ec75a942b150237924f7c695052e2c3a4dec00513c600fc0208023009639a421d843111ae26f434a89ef1e660c4412f82971be201446f48ddb032a36cc03a880710024c8c7384ddb800a278c01e8dda9bd3038c6f448078996065440388209be3038c6f84df5840607dc52d4de183d6298a4f7c04b137a1a544e2d3fd043d26f64de821f009655dc002942b01c637824dec8d7043e012c73484e92aee08ec002942b01c637c46fa90511c011b7e3348429086e1d943c2878b0dbe1e741bc83f10d71235e26b804a8aff1d4446444cb8cce50fa0d7c213007e0082025c04b01f23ab2025c0db00e2087c0da81bb035e12842bf804b004600a401380252b163c7446b80b709960b7c7c5404b8afe06bc06d804b137a39dc4f789bd0942562c4e280411c3939de06d81af0afe012c4de84a11d0e562c0208e769d0f036c0d7857f009626f40dc81bb1cee4b9c26580031e1e3aa4743865d00dd39de9528e1d9d4236ce0718dec937b087c78e800526d5012e2bf81af01b6087c025800500d237f4784404b809615fc0d789bd13df36cc4f792a51cb527be10f843b086227ba6d9c21f087610c475489ef9cee4a9418549bd8096196c2bf81af137a134c75449bda54a038c6f08db300df013c043404b8afe06bc25080db00de562c01e89bd01c6012c4f749bd80de4a940708de480974734250958b007e01bc32d8e6901c636cc70e867d0e62233c46a9141103e0efc4de8075254a012a8e6c06f138a134c784cea91cb7038c6fa4ddb9c2e038c6ed4e1da54a36cca2d8de48097012c2698df49b6717942ed85d30bc24a9497149bd937a04641104d5981ca4d9c6f2457f8afe001407e881d81ca4b5a2bfcd5901b636cc10f81b5037603f4057857f255620726d9d36b01b535660d784a101b601c410f80230052009c012958b099a235e72d8e1d0ce6224c16f823906e20aa20d7c0db01f206bc752481d89f6147c98b8ea08aff39a410f82bf05be235c72a41af80a2) (q (ReplayFast.packedGroup 6 0x58f63cf91f2ac77006c00680aeac7311843c18607095958de302852b0bba1622b1ac03b0a4d58ce22f96318256518ca96562f8c861ae2a86d62f2a1a3392b17cd13079e2b9ab16c45526b558ae7eb85351ec958a615c80a3228d0b0616087c4ac4f19b4335837ea9f7589c6314cff82de53ea47dccff293633ea42ac85511f5589e1948c1cac4b01ac1875623842e0854186562188a20cc436a88ff27721f12ab5c0cf2ad5587e1bc96010469587602e9366ac3719cc380561986024eaab0bc6690d7258563208700ac2705bc0b48020ac235834035830aa6af1ef49ab560f807a00fc1bf560d86220c2cb05c69b281d582600280d0ac0f33cc622823d196158160038084abc7578c6cb5441811e5102ad8ca6b00e62c227efc4792a990366ad88fdf01b2039480247738ee61fc2169c60d08be0b4aac5c45f026a562aa1fcf0f08be06d430693e111721c24a1f8edca8c75804a318378ac07494ca56560186f219dc1be45c580da05f2284c889114214242e285748f97114416893b90f95539623e94e49e3b0cfc78e55efabde3552affc451295957f604b92aeabf7027436c82ceabf30a8c1558061259957beaf78d2c8e1b182c37884ac825f04bc38655f780ca05daafac695259957ce02e8084abe311e492c55ef88a237c49dc8ef4abdb11bc67945918f2e157c0a78590abd71a7c3ce55e988f24a32af3c28322bd57967cb8f8305063e72af1c3752a7d5766307953f06ea12b2452d5d9223622947d655d9abb209e41429104ab9f1ab43ac4a8f951e573c60e55e180ba018418555df82c653eaa63d4c7183a0fac56452d7a5ae307418f8c90abbb1aa48e355db9f6e45a41359124abb33e141368f94abaf12e4a22804105c1575622e822d2b25574e322864b0e35574623c8490ab9f0f541f58abeab9b01cc7d84cad863e0cd465655cb8bae028404a55c9850e0a2c138916aab8f0a8c3a884949fa73f4c13f8f92ab8b3e8c7db82731fa5570e19f83b6ab8342b40c390e0900f201c17055bf83be019492c55bd88ba04d405381c6ab7702146e38037038d56e69d181daab6f4cc43e14fdf9eb63f7c078906aab6b56cc6be82891b1956ce6bc8e9f051a3abaad8cf5b1e8e037c7d555af8f0a0dea620c325063e3102ad6c083054156ae05e814f208d56a634f806704bd569e02e93a2ab4b1c4469c48d380ba234aad1d16f1f460a0488855a1847a0f4c7cb559f80be05f2acec00902f9566e12b830cab3301849b4559788ee493aa72c16f29c9565623f89029d831bbc7605593814e0b82547ca8f07ca0f3c60a4a8f957e0f345475591888e1f1aac7c6cd05a1562e11583788e1b08ac1bf42b185621c3417e47d78de21f5aac3c6f505c556160d181dea9d30864a2954498b9653a215bc7bf056e11021b3c15d06cd0e4e056944885e7106c1798392ab0306e41a08902a8fb032ca3e549d8eea5272a4dd4b329364212169c13505a555fea658855121955de116936caad34e84002939eaa9b49640449324aa5f01ac12f48958f0a0df236dc8950db554ae0928135004154a604d888d1f1554361f483d1157d540e1f383d118294a0e3029282a27b1adc89e53a788be4e9aa63c3e707d22a3a842c5f90db24212a54c17103bd523627b9324a90708f41e69156a9030f445d8547d81920082a30c1df24ee05f2a29c3410041341e7878d069adf01846b754498c1a073a6f6c60d08be37b445c9243116e1c24a1fc125004150d6199832d17e550ae18693f306210af627a84f7057950a62e985e52b0e14a29f8d24327e2073215dd28905761102a0cc03f2861504601f93aca7fb019ca0253f380ce503a9f8c03d01654fb60e69243007a4e7a9eac22505494d5e1a18440a3ff11748ff532583be4964990c06501a14b9e02084b8a5c3005c0be52d786660c845ff52cb8a321572952c06104b54a4606f9010a517157468e91bc85f3106c17c52838962148a8ffc2e3239b0d8c2204d7f8c1235fa89ec24901060aa2842c09d1f17150ca814ef58db23bd2365c2b70d953cbe23180ad05cd3c7623e84409e1f117c6f64f098bba148a782c6d32a513bd604e82d09dcb142c41ac86310691d5e75487569dbb117c9214ed9844a0aaa760c45d045e3ad615982e29d531c5c38c86529d4b1a0c9f64ea1836a55a274ec5eb0aed3a1e34094488e13001c3844e8180a24d4a73dc44d2a5d1e0629f8780859b0f841664e7784fe4f52738c03328210e76086839c9cb7014c9414e39806647fa719c6971dc9387602d947c9c0300c49484dfd83364b2a6fcc05f290537c6228950c9bdb1824a544de98b3a4b826f2c66d28a5377601f90849bb709cc89e48eb80b223aa6e1c4792215239622388e49b6714dc396868505e21af438a48b9836a22e245bc1b7116d143e22c81ca86d319cc287410986d204226cfc04727e5366e22d952a9b2f183caa64d93853e5202412c0471049361e23c95589b070734ab380b29aff490c0e68089026135ee12493aa9adf01741874d6b849a1c6494c4d6388be072a587c32326552c2e3ef880c9503187c3f1863293df11eca4649c582be11f41db49bd861a0c4404494c69043111ca56451b8dfa1f5a287c03f05be08e21ccc50f0a36179a1cbc399082e0e5a131c26303bd04260849450903b017c083819902f91b96372881d051609e482c481da0da) (ReplayFast.packedGroup 6 0x59663129374ac030df43b28895ac0222525f5c32d06420ccc5f552e1801e4b82610cc2108a22fba60dcc1b295a30820eac619029e0752b24c64f0c7a1e2ab04c46d17c558166cf9521278e149aafec3f7092957de0f98ba8abdf30740f98b74abdb1e24a9191d8ab274f1ca4781c6873711041cd830aaaff072c3c5529d8cd24a72aa2c6770f0d548ea9196af19b5548e3bb96e48c1318240e654ff87ea0fec1a545c18e1e170432954c38f9657daa32d659182a30341e28c1ca6ef089cac9528b814e04a40e35013a63e3d2c0798faa9e93404c07a80fb1e91404e80980ed1f753c6602e9605019d3b0e00396089883067c0ef485f800e00140674815acaa567a406c03901091f2e00b80110199170646b801b01990d3e5b181ff1a210bfe6a982ff069e146c2e0928b1a2517063e582ff08ce0d3c2e08ae703960c4ca858d970cde354c86794cf293e33cc6588c41188a557411e86a904ba1ae48af45c1840a07b4abf8d12869f0bfc3e5953f2ace365c23381b50f7629345278d5318fa0cc44068ae7023e170468981f317c65b5c6898c7d06263374224953f1b2e502495180970226542c36687711aa632c4b3a82af2a1e20cc22494ff1d863afc892834f10bd170663e82ff0f96354c198880d15ce0c4c66e84492546025ca9f81132a161b346cb877108ce433cb668cf317c60cf41ad81b32d9e3114a9d8cb1055e543c05e9465105a20c42e08815106e21140ea82f7070e0d7a406c20503da344cb608be28f970bfc5b281e703fe2f8c689847910190bfe6a98d5505fe344c0ff820503e6111c19b8b6515ce2f8c3e59249259234b46a1854f0bf21b4ca6195a5196211fcaac8d390aba353427986171e32157caa247cb85fe344c0f98be3040a2b9c0ff8b651aa60cdc6aa8a4f18fa1b543e58d39293634b49f08cdd2a465ba4b4288e48f9735546a98c7d0daa32c48e793772b4a475217fcd551aa60bfc3e592491a5a153c2fc86d32bda57bca4f8c450f864954a6947cb85fe11646aa8d5318fa0cc436a95ed0a1e350c2fa95ef0f960abc65884772a7654dc62282cd19b957be28787751a851f2e6aa95ef2bfa1f2aaf6c2ff15ce07b4abfd6cd17c50bfe6aa8b6503ce07e45f18ae708f2361ca9b8cdd2de2115ca67949f219e12446588c4519e657b41e1833d05fe5924abf56f196ca07e457381e717c611e4a9b8cdd18fa12546a98d5508020b34622528b866e4a2ab6bd4cb08fe5b5c08481db08820ae41b3444b8c0e4ada0e0c44b0381532ea9f811f2dae556a0e0c5f703810be611e83d505f2532ab77c25b254a01ac0d656ed8aba40b2b74d55b2dd25aeab6cc60d02525b62b36c1592cd95baeb7581ff03e62beab75cb3f03ce2eeab74c219084a0d1445c947c96372e740f38b1aaa4b0feca9254a98c4252a21c9c4630725548e66e8c4518fa08746a995231aa95b9e13c91689f8f09b47e35695822a5a52b1bd4992a424f1c412948f2c6d5b963ba8cd2adc75264a90856eaa471b54a9156cb8daa5b2ab70c2f522d15b7e221835eadbb1b5447256db80860b82b6cc0a903915b5eab3947cadab4a8cab38d83273e558ab69c5650bcd1dae34e876aa91b175ca4656d1823249baa8bc4012a2d5b3e2388cf290b70abc224885aad9b116499756cb8eee1f12b64c6f51e5d4f6e32193daad8f210c1af56c5800e005c0a056c3aa7e559c0a056c188ce4cba9bbd29d0d7e4ddab5fd29504c1146e232851aaad70064009956aad7b119422056bb84920fe44e256b98452074a33ac6750f155ade11482a2ad6b0b8435f88dd8ce61bfa387c01900260332353c70f0d4e1d0241ec7970f6120e600b801101a1170e3d188dc85fb0bf441e88390b86216ab59c6050bce5ac62888588ad5f1de46a056ad88ca1bf4b2982e8ad571bccb29856ea7f35aac9fc8cbead570f741e58ce4ad530d1c1dc56a7867a0d72b52c2492d4711ec94c569f8ad21d827a9cf531f6e404407891bc9ea75a7c07b80fd1ea55a8623f86470c9a1c6cb11569fa05a03bc7e8569d8f7a0d24220569b8c8e193438d5699802e002405848198ef617d408c8818ad2f1f94a6754f788ea53dab4ac11916ad5a4e03e82aaad23084c10a82a2acf359e4658568f844e02ac0e9568d806a02c2947c479251d5a2e1a283baad1311e4b43c45709255a162348cf2ad071adc3af55418546550415456818d9a1dc4256567f88ee53dab3ec47507ea123ab3dc6930ca559e6ad28d52acef10941dd53f987a232e2082c03d020a4fe2b3ac46b1a2559ce3b2955d0f3959c623c8b0aabdb57b4658435186a20b2ab37c9ef086a35eab36c3451af551061829440acd70fd424a554180725502a12c15f28490e4611d8390a58f19bc963566985c249f6339927caa5354a4484566785664a1cb32c2e32cc700fcb30c66d046d597e1429194a4fb00e411b42ffa4fa337217dc2ff08320beab2ec66b0d72190c3c354d58d2a4fca9fac5fb02365352023c04727e9596e3358786acb3596465c83d919c959661e383cd197d595e23b848eacab00240088084aca70b9c1718cad807e50da620cc41195a2ffab28c019001602c2b27c70d0fd9593623095e30921592e67996498f2e3532b23c47716155676b1f959d0165591635b82aa9e571afc7955643888a0b42b20c005027935661888d59061958fe00780050165))))) (q (q (q (ReplayFast.packedGroup 6 0x16cbb08265085610cc1208385091a1214bb181931c42167440e48d1887a1ef421982eb061a090434b83850b3a1e92172c29105365d84ba6800104ca5d641228e3311a2210446792b50f7e10f42198e8500aa378cbb382eb061a1a5cba98e83262e13ec24282e5067203cc15f93cd1b595d9e74280551bc6034c2ec84332ecb03ccaa68dacaec7020c552574d85220a6c26c97612e9a016c3d58f00aec33b2402d8e7eae731a6439242458e4239f474f82451c7a1eac75e84d90b3a3a9cb9c879eaeb30a6c14f87bb10e25d647578e9f0f5a3ae433b87ab1d7a139475192b90cb615b4a38858500623862bafc72f1d4e1a6475b5759919a0a6c148829f04ca10cc21c8e331d9a3a3426c8ef700b65d643c888ef07124d741dc8e4710520684442934d0b1620747138ecd085610cc246848503262aeabacc29f0522099414d88cd1c663a3426c8ef70d1a016c7939759048620a4442934d0b165d7cbaec6972eb95d7e746843d08660c3479084cb1bf60174068808901e63712baec7bd0f355d6e31b879aaeb30a7c79382911d1a1efc17582ef1e425d5e34b8724aea71efc3de8213093e19e4329547785d61c92719ce3309ca4d3e3df94771cfe3b1c341945b22763b44393934ea8ef12843df85e30f7a10fc2ec85d1042651dc3b586530d325d4cbaac7ab1dd95d4ea2d87ab1e7159d6796945b1dcd51de339867728ee1a0c3d68e96a8ef1aec828c7ad1e6138ce3df905109ca5d4471982eb28ee59d4741974d22761a5c17256758f5a1aecb3a8efb1db63bfc89d873b1e06145477956758f7a59d44148885269a162cba987ab02a23bb2ba9c7ad0d76196c89d8e870f561c9c8978fd51e2e3d0c28a8f3ca8ef5d443df87bb1d923b1c32d913b1d0e1c9c39b92951d963b5c76787e50aaa1bfa719d7511c663b1ca3b913aaea31a043418e849c671efc35d97510d2e1c74393913b1dce38cc77857518f5a1aec3d58eed1faa3cf4780865b1d0e3c5c28a8f42ae9f39fcba6c7ab1d3141468288efd28b6139476d50518d02414476886bb0f5a3cb479a974d09ca3ba2ba6c65b1d0e3c4c28a8f3aa0a31a04398945b0d56195c27297491d063b9c8288ef10a2a3b7aba5d3230e42376c74a88611d095d2632d86591dd51c8e34682671cb61c8c6d2573588b65cd2ba3c27300b60e0a029c05304e60bb41c14263874e098aba2c459038d5d0e347869b05490e0e3418382ae831bd43ad573f8c3e5cf623c81dead0b00a432f9470abdf5a14af7573b8522371a656c37319594f3e014828d0d024f3c89d5739870a20aaad1d5a304ea09a47c9483f80b60bbc343883f06714d36346934c91b7141c01688da844700cc111564180225902b89c4552e261242b9bc45b0add52a623c94a8ae6b1f842b855918c06073a479c45b0fc2124a3e3c6a907aa1ed22bac8f32b2110563ba85f90f72157c3099515117622f445092530aea1f1c3e1841509fa22bab99c45727755cc61978486ae5f116c3ef87d6ae5b0f1424354fda97a1deca7e545580ce23d212ec25d04b618dca2a542587ee50922c8c6190b2144f61fc913c8a2b1d4c28a484f84e6213a384c1b50e11075623881d4acdb0fe4b36412f87fe04bab4fc3492d3d5cae21d80230d9a10a4173554f8c6e553aa3ac60128e94b0603292c0937b588c4de517784fe099c8bb569d83725a7248cd72b128a07f448c572b83d607c448a572988a21f1a6f0c01702793086144828704f63e320adcc211bc10486090815aae4f3eac135915cae4b25943ba8972ae4703ec0748f64a1033f3c0709080ae4301ac9d4571f81b2038c06e80eb1e953d1607e80f71e895c760078005015d5c6e35086528ce3147c3385719850a09ac8bb571788c212b2b8ac31b18cd3146190832d18a15c4e216842306f55c4600b800901655c3e133827d1f355c261099708aaef1174171957705cd5c3630784acab6b09e473e55b3ab6a56cab07d60f26d95c2e04784409e3b06dc78e55b5ab6a0a1c1458eccade354ac92155c9ab925bc2b84c21705c55c1e3398706ae0b583c9cf57038d9a008ab80d13b254e4c5a0adc56702b55bfe30792a30112360a335c66b0cda0deab7ec65b2af5576623095d8adf70dd438656f987f61fa25a3c5f10bda17ac5a349a7933a0cb44d3477f88c21dfc256531f88be04d402081c6a027404c98f80f501fe3d1aae4d5c92df209cc1448f96adf357247ce826f1f795bde306852295eb084c57a4aed81362bb2973c63f0c9a1c1a1a0c67328fd056e1a0815a9beb001c00280cc9bc326140f58958984307dc10189429837308460d4af5842a0a8253ccdf51bc237d453c81fd15e937d61048df49bc307c46f046718ce24b9ab7ac03707015bce211837895ef027404c8af6a39b0dac8e655e5950e0f44544510da21a5bd4b79826d050a5792b7ad10d051a09dcaf256f39f0e09e4883510da21a5bcc13482812bc95bce8b5826b1f794436894910d04ea3e32b78d6f122ae457c1468f94ade35bc47d682771f495bc613c827523295ba61a0812102215b5e03280672b852fae5f596d6adcb117c0da9453a512514c22056d7adae0c7c18d8beeadaf31241948bf8ad9f190c31b8784ab5f084c10c95aead5f5abc190833316d95abe5c9831f16dd56be328863f2b5d5a1610581f516dd59d61398e1c9a4b17bc2f685eb1a49) (ReplayFast.packedGroup 6 0x38847758369030606540c78e1f1c82161441143699c423bac751868100a209941b483b51ba90da644388851012235403a80ed0d7600946dc8ee71c3e0ddc1b443b58b160a647218e412eaa1ef434f83b50f49390e2c587bd11d6513c7764e2185320a3c3d680f91d3d20a63de944e8d0f1c9c72d4665808648da2cfce331d2e16643d38e988b331ef42cc4299853239f402b80f91ae90a6614c88cd0e42015c2cf86871af238841328e331b321e9c6ce8665070a0eac9598d6c8ccb1ef433292931b0a508c6ca429980ae167c3438d791c421a0c13288291b0219e414c8e331df2366214cc7bf0f761c9c39d87371b120a646c8482980ae167c3438d791c421a0c4148d990f4e36747218da08b331a742cc879a9c8709943de87bb2276516c3938d950fce0fd494948299c66167a343c59f1c6638843438721119a3a4c132859f1cb244d472180ef0d061efc3dd97490d561c9c41487a71b9e586c79848299c421a1c39088cd04ca3a4c34186ab0e4e013c2cf8e59226a021c721882901de22149a6858b1e725d2c3cf869707e259d41b48dccae971efc3dd8fd51ba2586e16f961a9e731efc38d88d11e7144d602786831c663ae43d3974b11a23af272cce211d261a1c39088cd009e1a0c2cf82652ea638cc72c974b1d7139662cf8e210d0e20a439088cd1d2638cc442934d0b1603bc7218e2104ca5d3cba984bb1c42167c14e826507e2089489a879f0cb21e9c3518e871faa396478b574f89ba5d3c74386591b9e0da4798574f9e160da46e0574d8cb6500a749c6870e42233471086830b3e09941098e331d26127c33c97532e9e1374ba6574f8cb2133477f574dae9a1aac39d975eae9b1efc2f1843f0bb217447798f150ed64cd2749c59f1c661a1c39088cd104e4ad471082652e925d3434186ab1d263a8c39d8ede9d271a0c3558727009e00a498b854f1d563bcc0438e431e263a4c785574d8d0e1c844668827256a38843df87bb09a63a9c76d80ef1c8600a498b8dbd1df613ec33982df0e0d392677f87a71e011a1e132859f1c421a1c07c8e48ae731efcb9c4e498d06013ca3783850f7a3a8c7198eb91c921e9c75e879d0cca5d2c7534e498cb6233c46a92b5077e500c70094150ada38640c1804306e20504083818b1c7938ce3de87bb1c911a1e3438e32ae971eec32c87a70d563af439386971d8a3adc3f290350c623aaa719c4dd01f63aaa343c04f04ca1a1c26e8e3301fa3c4a719c4dd1c425d4c2cf87bd0f761a5c077974b1c66390c3d391352e9a0da4aa28dceae9b1ef43dd95451e6144d633c87bf0f760dcc1128f311b9e147c3834e339c4209942cf8683009e51bc26e97530d2e44d4ba588cd264638caba5c0fd1e2d4ba603292e8a26b5d4c34b86990f7a1eec78087a71dfe39261b995449c871cdc7524e338f2e4d32710c59f053a015c6c68a7f81f23aba43bce8d1d5e1efc21e8433061637ec39288770d323bda53cc19700e923463de879b0f3a162c1c28a7e8b3f167c02b82a88b3f1abc109866d2cf629e472187bf0f7a194c2cf8ea701fa13a4779459f8b3e388421c84330772234435b88831d35388621e84331d7a3a6435b95d3061a392479c459f84ca1ef421584330f761e6c3ce858b070a29fc35b859f1d3529fe89a934c94f338847218057042636343368a7f1aea35e421e843308721a4434783b91b3a0c3453c8d9494ff1efc3de86531af235d43df8e330d6e29fab3dc7bf0f7a1284b3d56eb820e06740be5477832a5052a1ec7bf0bc610fc2ec85d11dda3b6c250876aa7bb1ef43dd8784a6bb1eb478a4b3f8cf21ef43dd8b3ea5831eb46cc4ed18f5636722c0c7bb0f4e3b4c2c096ce9cb7220c76b44df8f76137a721c0570552084c33686af1d3e39fc3df843d0f7a10cc3298e43061a3b44724c2ef13e5390eae9874b1dad38ce21e84330e160bbc18689f29c43015c35282a89bb71ea47918b3f8b021e1253fc71b1b2929e61c482ef191923461c48a10910710ac21987bb0b3f12343f344c99e2e1eac76542e5aaaa5baa122ca7914fe09140f781e5167d09165dd81fb15f5090676b87ab1e8508fe33b878480af0a7c120805709b23bda02bc241053e0994bac872105363b341488e8d1d5e015c723932300b61a3470e882b269a1a1c72d82eb070a13242c593dd1e41015e3df8057287a0e1c343867b047e51dc7904241aeb24c8c390829b052209942198439048a09041db82e50b3e38fc4418e4d071220ac26c8e4291071364721805b1c3a4d3434382eb0b164f74724459f8d061efc02b943d1106090c3438ed11daa0bacbab42e5852210e4219829b04820edc1329759048a4c8c21e87bd0bb238d426c97511d0a016447584c31d32162c3d28697061a5d2c6f181df01a50906148824109b25d42120c26505220a6cbac82450e421ef412082e51bb651bc1c284c911a21a742cf87a491a34c8c13287210d0e51bc1c2824305d61e7c3df858b09863882264c2652eb24c8c14d84c91bd61364764934d0b16068496044c984ca5d64390935d1c121364780808326464d342c5826525810b96120826505220a6cbac82452646136474284c30b161324bae82e4899310f42ec8433061a5d2c6f1976501a50b96148829b2e9d0906ba684c92e9a0994148829b2eb2091439087bf05ca016c468824105de3886bab8efc8483)) (q (ReplayFast.packedGroup 6 0x37eca3182bf06720bac17795a91d19145628a8f2886d30da432d86572e923b9c28a8ef086d308ec12087b70ee6233c46688d5256a4c8c1df8d691da635747758369104613ac6cc48238d0200a4a0188231baa3a04993855f0c2e13cc2f988aa9ad308ec02b94471afa35a47638e1f09d63604012c051004a36de0ca80749ad3015ca2386770f7a1eec3c2856d28e25d3401884eb1ad11dce340823b00ae1ef43dd87730cee511c6be86ab0e4e137c3c2856d1de23b5c718803128e221ec4048db709d636826dbc05128ed35f602b94470cee1a0411d82410f7a1eec6db8ed51d8e386c01887850ada51c443893231afa37a44148e3f0b1601642614d7d9cfe09e42758d7c9b6f0a3413b8db70cee1ef43dd84eb1b3a1e142d288288ee73b4c70a836985123ae211dc24109d238cc11d8f231e7a1a04ba488871d2e0da446687731c2b1aac39384df1e811dce1398eb886d3221c74b805b0d021ef499184c30b161e6c34b8f352af63ae211dc241047613ac6ce80f91d7908ee71984e900ae0da4443823b1d1a1dcc7138ef90c6e13ac46893cf1b191dce7718663110e3a3402d868d042212742e887bb0bbe044c2b98e010b1221c4390932328164d343ec86970b163c843cf8385048e1c4c3b98d489b6f13ac6ba423b8476221c2758d7501f239f2443c7bd0d3e36da11dce332e921c9c02b823b0e9e221c70a82732af6234477486371c023be47154e1580ae3a8c7008e191df218dc27592b31af1221e34092b5119e1aac13c8273104f13ac6bc423b847638ccba48681262a3ce49a6858b0f3e0e14413882b04e638647518e01256a233c89a43699c6613a43df87bd0ba2177c26f93150b1248dc34095b10f361e742c5859d070a0ea470a805b28464d3438e888705d60da270ace831c2a38d47008059248d56c626f869f1d361a5c34f8e3309d2137c98a85d10bbe162491b9423070a1e7c2c58f392699508e71984df104e016ca11913f1e733ce443f48279e72209aa11c05b1c665d2434084df048e508c89a88cf1e734ad479c54238e223cea89ac4eb226948de7718e271c0215cc43887212646502c33d869f0d2e3a34790805b269a1f642c592370f3d502e3de879b0f3a162c1d4934d1d194c5627480571df20dc40d4863708120ea427593151b1a3a3446893cf84e23aba98acda11d364ace13c88d0a26b44d43555237870a091c3888d469c7b00e41b881a50ccb59540a04241a56613a471984eb04821e8c6c6424184824acc91b8e330ab61a24274805728463be40d48655262a4f3c46788cd256a4c8ca0188eb0ada199407c8e3ca62b015c77c865503521e4425d85d90bbe502c2d08e4711d621fc95a93152805502e7198f2300ae3be431b837103525134a058e8d10e2102439083851d5e09c4415542384824acc91b8e330ab61a2427485d10bbe1624a118f231c4e3804438932311d63754723858b034616d2a11c0511c661a2402b842b0ba2196c9e788cf11aa4ad41df9423282a060c10381f9248656c2a11c28b2846380475c5423851638629e7c7270d560a2c9e7540b8cc63804a018e270ada19929e7c7a71d714ace95984e909563ca2959d237048213a495992c189d656ca959c7270d12015c89d88d5077e1eac2758d7d00a25054103855b188948de27487a91dc5090626f8240a41b1eec3f2424189d2090479451359b4209e474d42418f223b4471982409e733d047788e011c613be6021920c9da33ca43d38f409d333864a238eb89d271dcc4384e5b84ea502a72cce9b04e23b12721c6310f76390a725c0570bc6174429288930a45390e3aa87e49c431d4c2494ddb85e2328253fc2ef18011ea63d587a71d8e38cc77547a38f4e36621b4c7a3048d0a66109866d2cf5015e14c83691d4e03e402b429980ae0a64147829304261a1c33b87a8904701340c794148f5329fc07c8e9f0f5a3ae235dc02925f91a1e3df87bd09425c6a2c0cec71dc61eb4775405786d20a64147829300ae1efc3de82131b1a35f46c284a10d421a1c329436986d2015c2c08d8105320a4c6c68681051e35f413287bd0f761aec3d68d991b4255143c28377110615b46b4872722811aee14c829300ae0da46c6828f1afa1a1e33b92c08b030a64149805706d236341478d7d2ea61a7c76844ab885610cc318848d27390ed63df869b0e4a1c6c1848dfb0a663c1c3a78f2886d30a6414983690f7e1ef41da867b0d121a147938f210f3a092439243b585320a4c14783691d9a014413283b50cee19e47918ee30f5200a42c043b585320a4c14783691d9a014413283b51dc600a42558f230f52160679388290b163754443880900ea16740c78e46895700a414c8293051e3b3413287bf0f7a1eecaa28785044a0ddc2b68e27032a01d440192b52d0a12ac78f84fb0e0d0ed614c8293051e3b343de87bb2ea61a7c6ed8f2686d30a641b497530d3e0ed43d687ab167e3cf21dac29906d25d4c34f828f0b023b521b4c68105320a3c1328e2106d23a7c7638ed3076a08ac11286bb0d0e44ea35dc029119e4ad498b84fb01de038c6da939f1bd50da67108299051e0da435d8823031e392c3d58f3d1c231674414482380a24f3c39388831e811aee028829904ca1ef43dd8677076a0ddc35d941510064ad43c2856d2e991aee0ca818f1c2237a43d58e2c876b1ef43dd954486d3) (q (ReplayFast.packedGroup 6 0xa2414582731b6a35846d684970d3e373c3d38dd08e2b015402b88930476392c33988090cb608fc25d84f10ee600e49938237256a1c52404cdc501ee3aba3b9c67300ae224c018802d1b4e1dcc6d88ef9051236d238ac5310d0a015c21987bb10fe22749a9855300921894406928d0fd11b4611d8e4b00aa14143ac45158a062892282c5310f7e1ef4109866d0a0a28f432945058cda14c43df87bb0d2a1ab437f84bf06d310f4219830d06d112fe280872b1a3d0da67488eb30e660bbc65040558476392c3df87bb06d23b8c33680551dce1bfc3a88ef080ab0da4771823b1dbe1efc02a87270e564d7c774405584763b7c28a8ee90a6214547748685047601541b48ee30cda3b7c72580570f7e1ef410984ab097e14144718db9110a02243ec93531d06012402880590d2a4fcc6c08e41101a057c067451580aa1b3402b83691dc619b410987bd0f7e1a3c329800d046e08d49e88e8311ae08fc11d8e4b087a174475182711b0220349329576897f0da4771866d0476392c02b87bf0f7a084c2558ea3097e19ec34786951dd23a0c35e9406897f1efc3de87bb0ca6235c51d8a390da23bc43a58ee90d0a1c5417582ef11ea3a0a255cd1f144a1ab4329405586d23b8c11d8edf1bde14cc02a888109563a8a02ac0550f7a4d4c25f867b0d12162c3cd8eec89571efc46f8db31dd21a3c38d874b1de10da611f8ea300ae0a2414582731d8e36047418061280a0ce211fc23b047e3b7c07f8ea286af0154299913e86731ea4776423f8476392c02b823f10460d5c336823f0cbe0ce4018823b1c96015c109836927ba15b4a388e3310f63b2c40484ab09de3622255c0511b6d0da608987bf0f7a17443dd85df0b123c542b988ab187226b436986530d5a30da1abc23f067200c4089823b1c96015c2e887bb0bbe0d5c33b858906d21a041da8f150ae630e461386d322810ed697e92a710810da67838f230a0215cc6134357847e08ec725805706ae208c783435786ae08fc11d8e4b00ae0da4280873518550da6340823f067208ec3de87bb1d561cdc1b44357847e197c19c803104761ef43dd8727076a1a043559141119e15b42b992b525fa0d5a1dac727047e197c3668339006208ec72584bb00ae1efc21e87bd08563c1c28089ab264e13c443888750072236411a82bf28363c849a382e710ee450c746423f867208ec72587bf0f7a1eec11f8f0b0ce61bfc39383b51e0e1a041b4d1410ada15cc1abc7851e2908fe19c823b1c96015c1ab823f09560da44418573135a1dcc28a8f1e8ee7015c3df87bd0f76084c44986731b8a194c35686fe86d3015c2818c270ae63cc41b493111e4512ae11d8e4b06ae08fc19c80570d0212ac2819145184e1cec2b98eb889570ce411d8e4b06ae08fc340811300ae10ac3dd8439110638042b987a710e230e4613914126461ddc393873b0a82302cba587d906fa221c73e423f8f7a1eec11f43578476392c02b8c2f0b5a311429f8c34867308ec72580570ee60ce42818c2e86731dcc02b833906ae08ec7258823095521063408735227512ae02b9447108221842b684ab1df219cc78f8eb31d0e233c46692b5264651c425480010a8644fa255c057288e220c42088e1112612aa470cecf0f5a3c7a441c0571e62224c6e748618cb6198c79148418a2a015c411c501185d1dce02b8339288e0d5c021823b1c9610e410987731e0e19b490f966111c24e9c78588230a0e370475588411b12038cb078df690471efc3de87bb135616b43298f1b0d5a1f923b9c33904760d5c7258eab0ada1dcc785868100ae511c78a866300861cdc35588cf256a500c4118d8886af0ce41ab88611105238633688d18f7e1eec1da86fe9107015ca23823b1e2a1efc21e87bd08661eec1098eab11a219b490f8883136e194c34a868f1d120c3478982ef1805220e3df87bd1e36220c35686530eea26b2468c4bb09e121861ab83390476218475548ab985a1dd461348618476210602b80431047069c042805d01ce37da3dbc02d12f91dce02b94471e2a1efc3dd86730dfe3be476583b50f5a3c1a1dac7511e350d5e19c83570a02140c1da851589de015c28a88931b22167607e8eb28a2b358407e8db0876b140c2808057288e0ed42558057288e224c76790511e3d12ae6da8dcf0f5a37121dac057047612ec71e84f086d33cd42988c2486af015c11d8e4b185d0ce611d8e2304ea392c02b8c2e84eb015c28085031c52224c6d342419b220a2c759423b84820ce411d8275047612aa13ac7ad1dad090612084e91e4e3b8c11d87bd086610e413a86370f361e742c5859d1c8e0edc1b480591d9a00a40c792c100ea200499184c3097e1a141da8f2084eb09042748f2704763b34771833900ae1efc3de821306ae09d434f8e111052194c72384eb1b1a063c96084cb8b56247213acecd1d1a09d41b4c4eb1b1909d602d802904ea234434b8f21099637ec1b4880114f10da6390932311c220ac9a68e47070a162c0ce92e886af3b34771877100ae1efc3de842b0ba210e42ef821306fa1624713823706ae15cc00680391816194c6c6869f04ea3a3219cc23b09d24b041b484e904763c8c3dd86770f7a090479387850a2a3c7caa28057288e3b8c757856d1c4e00c432f947110ea21044389323085610e4794863109be4e743a7872709023c8446d88611b8a) (ReplayFast.packedGroup 6 0x1949b3404f84220a6413a823b00de084c108804f0d0e19dc02b805504ea08ec29e8e4b010e05fc75c87a70b323af20bfc501051630ba043c2130422013c343867705321604108804f00ae05fc1d48338809f0154108829904ea08ec03787350cae08fc7518e83009e0d5c04382eb2e723ba211fc23b00aa09d4108829900de1cd435d92b5119e3a9473e828b0b3e4d3a037c0fd1d5d015602a82750b3a08ea02ac36904220a642508275047614f472580570f7a084c44986730da208fca7c86870d3201542818dc51b9a36c46d6865b00dd015610982110ce60a6402a82411dc50da611d853d1c96015c617836904220a6413a82131d5e3acc13c86730d0e39f21b4c2110532128413a823b0a7a392c3de8213051609c478f8e8d0da208fc35094f8842309d4038823b0a7a13c413a80551db600a411d853d1c96015c109866d087e3bec32f8501264e21d446c8211057e0da477e84850e4e4cb21b4c72b2835084602a8edb047610fc77d850104ea00a432f932710e21c84336849b00ae1efc3de8213291250c400686530d221a541088f011d0a3bfc72d83731d9109d611d853d1c96015402b87bf087a1ef4215821304ea19b414c8edb1b0a00e46c9966106d210fc77d82e70a02121477e84ab097e0a22242c7bf0f7a1a3c3298a2d0e963c0a21fc055053208ec29e8e4b0da21d44781436980aa09d414c8ea7047614f472587270e721b4477d427580aa0da46c2823b00aa3b6c77b87151df6140401c853d1c96015c21585d104263a9c2428dbd04ea3a14139884f135637cc02e85de851314d46f9427580aa015c11d8edb1dee1c5477d8ea70a0214f4725842b086609d47648289087d09d602a8274890b1cd432d88db01ba121477e93d11be51c5602a8edb047614f4725805711261b446de8ea70e4e415495a88cf01ba37cc24293d11dfa516c14482751d91121674297512af90da611d853d1c96015c1098369090a13646c88d81112619cc36887151ac21a1c6bc87270cfa55f46ba4715894208ec29e8e4b00ae1efc3de8213112619cc36886870ca61c9c33d86991b9a3adcabe8e94890b0da411d80571e3e224c404436989b20da221fc48d090a30621b4c36909421efc3de82131b1a365434c86530cee36643d385991b390da626c8d79047613646c085011b1a1cac38586cd0a7a392c02b843d086610fc3ac8c9918560da418695b300d2501471987a31b390da6615870b087a10cc1888daf19320bc41b445df81124db40428021023e490a264c7550d71084633d868f0d221a5477e8f011d0a1af43b182110fe1127602f8d8e86af09e41ab4497851656d21abc04f070508ee11d835709a6015475343578476134c1ab443f85d60bbc6d78d7486af015427580f91b0909d608184971c9109063d4943c8477015477982991e0e08ec02a8ef305323c1c25087bf0bc610fc2ec85d1042619dc3b58e33099108fe3df87bb2e0d08ee78a87a70b323c5a02ac241047608fc02a8f0704ea3c54755828b051209cc6c48ecb1d12040c99a42759d560a2c1448d89092e3b2a02ac23b0482392c33688d10cda090402a823f0476392c02b87bf087a1ef421985d10bbe084c78582751e261a1435e83570ca61a4434a8f171d1212746e096631d560c34177827104de362476584bf092e487c6fb8f151c46162429b8c9a893b084432f849d0f6e21c499187f10f264d321abc057001a50c4120823b1e1609d478986bd0d0a015432f823f1c96127421e842b0ba21eec2ef82e706ae3b2c90f8cad1c46162478a85731c02290c4888e9286af3aac02b866d001a08dc00a843d08660a1c1378d891d1212fc18888f484eb090411d82750e963c6a13ac7bf26bd090611f823b1c96015c3df87bd042609d4120866d0d1e235c329800d286208dc13b871b001a10f421585d10e960b9c76280eb1c1a4f4472c8da11b8e49949b642778f7e1eec3a286fe8483015402b83570a02140c1208f1f11263712120c27500aa0d5c280850304ee015c12088930e8e3762120c05506ae140411f8eb304820a241398ecf1d22040c24b8fd50f4e3cc213bc23b1c961b4478f82770f7e10f4219871b01aa1a6c185435784ea08fc02b83571d5e03ac6fd93d11d1a09c41378d8d0e2a3b321abc27500aa08fc11d8e4b00ae1eec32d82770ee614cc1ab8d2110fe4ad498b84a9006203ac3ba8e988ee70da46f3828b051235946f58103092e38243d38e0684ef08fc02b93d104ee39f414582891aea1c5473f4277847e015c13c827304ee35e474f871580ba06ac40645058d361c921b4cdfb1bce09cc6f1427580ae09d41b48f2d1126373407b8eb686d309d41b48d9501fa3ada1b4c0550a021b341b482750476392c3ac80390e4e015c3df843d0f7a10ac109866d1b26598425585331c0a0b9c25fc05d0072015c2e8936d24ca20321b4c2750476015472586d11e5a140475b87391a5d09d611d80551c9614c42828275097e1b4478f872f1a3e08ec7258055097614142988275097e1b4478f84f1047e140c6e48eb306d20a240308ecf03565cea368c7bf0f76237213ac23b1c96015425d85050a6208fc02b87bf0f7a17443dd85df04261c9c36888930ce61c1c3ae88090e2a53e451284f10a0636c41448db51df2125c2c482751b9e15cc51a471580aa015c4498809047e191438a85031b62)))) (q (q (ReplayFast.packedGroup 6 0xf5411e916c8e27448488782711f1d1a261fe84948cc7111ca734635889a1fdca5e459d8f7606d4307927288631dd431a409f80de10c404f4437a3f6141c816437d867e0fbc1be44318bfa181c30285d10ba6128c2bc81e8841f0cfc1f78475076d07a6325863d001a006c21b8431041e06fc0f480b70e0e40dc2ce81fd12421b6449e459d94961b644e8420f92d625cc107894d0b022584280c53f118910c621b864b0c7a10c44b9820f0e0e253436c90c0886310dc006801b03d2198c05b81fd08623faa21bca2912be07f4495420f8b3a07a4b4489150e2625aa04fc06f003e003409e820f013e1a240f4862d0bfe42ec006801b016203d47f541e98b3a07a449a81fb2d12286a0f4c20303fa5a24494409f841e007c006813d013e259448a85010b3a25ac104895b08f25c940f48492813f007c006813d003610dc280876312421dd449e860b013e24aa3b1c1fd0cc6182c3ba8a4a8cc72744006801b1452027e05b809f1fd5140624f90b70c9618f431686010bfe42ec38390c10a021dd45184437893e42dc325863d126207f451f862d0c0217fc85d8707144e1404860420f8c9618f4006801b086e1d8c0df820f0ae624c44e781fd147e18042ff87071486289c05b948a841f1d8c0df800d093e006c80f80b70bfe182c10781fd0cc624c23b1c64b0c7a127c4b28915129a15cc0c9811923be25543b1895b041225ac30085ff12e61c1c4af86d924011d8e3228015093e1154a5383fb07de25444a4940f12ae08f48b94437886e1a2648a86890b3a25acb4487138412256a344c6012e4910de21b81170e2624a4101868912691c4eb44859d0d131804331c775127910de4b2893103f6079450b9689131910c604f8920841f28fc08b893483d3182c31e800d00361f4c23287d108c2253405b89550232427c86082c91fd501be107927300de07a21acc91512ce052c4a241e9836a06dc2ce85ad093e3bbc0da81b7003e003409e8e2f0ae626344b281e5126101be1079273085206d421881b706b207a40d484910b6601ba0f4c49f1dde10a40da8437036e12941be8e2f0b120ff42b98965142e07a44c64359841e49cc2148571093e3bbc25283591c5e16242b98a430c6b1ddc4fe4359836a007c00683558b62050a107c4390856013c107863506aa013c73c849f1de21294718858906b10d560278e7903523b5c1aa8a088c6b0e040d4837a89334f046d0420f841e1eec3ba8a58841f291424f8ef1009e39e4019866309423c0c21584390c8a007c00a864f041e0d341bd85a500ae1e6c438887b1e864c8c3fa88eb0442393c768817d074e13bc74d826b1b41083e504804f1cf2083c24f8ef10cc61284781864b0c8a126400f80150c9e0d5476b85a500ae1e6c43888791e861c8499186890ec623ac31a8e4f02fa0e9c1c28e9b00b6091c3ec82eb0e261c9479d484f8946129479f8f410bcd210622c845512a9208e393855c9013288c0ff89768cb318043dd84a3094a19623f8c1ed040a261a3b5c01b002a033c3b58a3c8f271e4c4b047c9802a00349b589e28f6f1edc29b853120b91ede8bd853320c11ea63d480ed01f240223d4cfaf01e63d323d1d2490e011e4e0f3898a8ed71c443b592c513e51dce06793648cb306dc32c476b9446128c2528e6d03e6179c30f899a8e7b266c05e89f28e2b296438a8a2d0db2275238ac6d30daa272236dc47928b11b462f386bd8f761f9a35dc0c120dd1a7623b93328d335ccc9664679858a1c8a32cc61f0bcd190623f95588b330b242cc45df8b96490a2cfc5371471167648c95788b33141c4e4459594861de450243598ae60d644fe45818c2a258229ac5ff2ac112fe35e86da895714c451e443f8b2a10fa24dc8e90e7912161929280887f1914327879a8753115424943698a8e15345124339867228942a58a38867314fc2a28a2c8533235c068411d8742047213ac6370c821c0a120c119022a2c1a11fcc0b1606045c542423b88b2529a108c4510daa17bc3e440f188b235fa043c495091a116c3f2406f9d1e264202bc03328e1014e3009734809f013c26e806f00a6015c783406f89c6013a02bc05700a63b2c9ae8b3f009d015e029804f2ea6015c023837300de1a7c043933709ba013a043c04f2ea601bc34a805309ba3c1a037c053009e137403784e31e0d01be037805300ae013c26e8f17008e0dcc3d38f1480df015c027804706e6013cba986970d221a7402984dd1d563bcc78a8e891e0e3c4c32c957a80a7013c272806f00a6015c6c88d79112603dc6b0406f80ae014c07e8eb3112603c46d840538a7a013cba9867900ae084c36680fb00de08446c68735010e014c6c240879af2363421e84330d0e1a646ba87591b2a0c341398a7e80a7015c0278d9f0d9a10f421582e7093e19e4ba980fb00de08446c687350cae014c0448d790cf612ec11d8d75010e09ccba3869705d6367447793211ad908ee03780fb0422363439a8057009e367c366843d08560b9c29e97530cf2127c3df87bd268e1a7c3ac8d951b3a14c461995b3195a1e8a029cd791b1a14f43df843d0f7a10cc6b280531aea1a849a38d850eb23654188817f1bb50846272804e80df013c07d97530cf61a9414c868f0d2a01bc273808682ff14cc2988e04810f36146bc8d951aea1af429882ef281a1f62037c7390e563abc3478eb680ab) (ReplayFast.packedGroup 6 0x193c00d8a3d027a033c14c81df294e0c342468751289a0a54278413d83d205fc09e44ab8d0224e21acc1e909421eec00f8a4f0c9618f4006849f00361c1c05983591df63cb47738f0b1b9214c428a4359801a006c059804f0f76127c04f854700063b7c2cc8dc085130b244e440d7809e000c1628eaa813f28ec51286d91399007e0f4864b0c7a128400f87e30fc218bc3158631013e1c0429a8715043e49cc77d8f2d09563c2a04fc457003e18c4315862f0fc21f8c325863d013e1bfc92485b3128207e44bb409f92be14d4ac6927300df10f448a401f803e17fc301801b001a02c430085fd0c7a193c3c281e90c5a172c325809f0e0e01bc3ad8808813f005400d94cf01a24d92037c1e90c9618f4383875b0e2a027c91c401f851218741ac8919003e01bc32c801503021914327879b296a035a1acc06f00a6116c23a849107de16b4b2442898c6601bc6cd86cd0f7618a4011927280df01bc2ad8a3d0c66187403786450c9e0a243cd859512320d622cac3f7224d0d660f484a1245248f42989212851301bc54087a3128225dc0f2899a827b07a42508efd05123bca037c63d0c9e04f4314931900dd04f62d9813d0f46192c31e801f002a003400d86330bb2187430f81790b2a1bfc3b580b70e2a40dc86090fd037e0d623b5c6450c9e1e6c22b94cf092611d449545958b2a07a4325863d0a6a1c043c9876b0a924892404c6450c9e16a43cd864b0c7a1c0429a87151faa57f448c413d8f4604f43e4c1a9092904f600f800d0b5a04f23d1c64b0c7a116492187c9101224b43d186fe925b24b42ce861d003e196400a863d0c9e014ca0f951908ea060432287a5125524b6325863d0c9e11dca6795190e02507c029480988b2490ca43863d001a193c00d88090f92295400d801501a2370c4f98a3d0e7a1c440f49088901311dca6795190166507c40485349257246406b47c9836a1f24939861f0c52187411d8459248607a43ae8495092613bc0d4921f08ea1adc49540d7802a1914966801b01ae07a4250923d2426440c8478c89231924ae00a801b01ae24b449589ba925b262c0f6892c9257005432292cd0fe207a4250892b209e07a4250826b04fa1edc8ad492b8c8a193c3cd81e9123258aa3f8c0032e1e5c9a3e4c4590866124a0f4c64b0c8a574c0f48a4f0f921fc43f1892a8fe307a452787c90c0606d43f8927312ce1f044aa88ab00dd25560f48a4f0f92180c21581cd009e10f4ae9800d00361d3c3a382e30a6a02ca3f8c955128207a4527861f0fe125f62fa855f023253f24b3c96714b125ae23e81de92cf07a452787c90c06574c00d94db08ce213e3ee87d727e12026314806f80de213a3e4c1e9149e1f24ae985590a6a1bd424f84a30bfe58ec29247c99012259cae981e9149e1f8c31686290f9249cc219842b0925259eae981e9149e20243f1864b0c8a25ac4b3496f84fa099c13f8f9c92cf259c404864b0c7a003400d80b70e0e574c0f48a4f0fc61d7c277901292d7533c3924967aba607a452788090fc6192c322845b12cd257e00a89e324e610ac21e895b809e0b824aac1e90b66293a3e9d107222609c47c3474da2ae09b48ca456f87ee1f5229cc42d251907a6ae9820b14461d343ef8a59040225dc22c856f146615343e4849f03d212843a584f10e8e17b4385864b0c8a00543928a3d08ee1854279949b0c4e276c45d928712220acc95d844105c614e41a5973b01761a723a6c56f14661d34105856f03d2003400d87d3205a02c40de81f512a91f4e0f491bd0416288c2b78a33002a006c06e809b210625dcb6680ce8e9b14fc51e41e992b607a422a896a841311543e941e98e9a07a44a08209144507a63a695d30e9e15bc24a895f081225ac22d81e892d7574c3a7864b0c8a259ea53872483d31254312801f001a108c22c936103d1257e312801f001a11d4585849308b204ec0f4474daba61d243a6874f12b6257cb9b95390c0e59224b2d12512c3452c139911092bf18f43278787001a1254200823707ee060c2658a590eee2822265c645002a503c327879d246648fc8c59155123209b4265495b8416288a4aaca2312ee5b344cd4945865208747f9492b84761c922b7c92b09f6574c393864b0c8a1284251849f126a15bc30689452dee14943a391fb241646f490c86810cb624e4001889304ca504c0148fd105221c948be82eb2e8d25162ab95d2927b115c94749398cb600cc13f9412926b08044bb4931817a0c6c820492b8a8e28f22cac96f132a079449c443188621652494c96f0dae257a490c71524410d2e00f864f27764a341a5491d83ea265a48cca110f2e291a48ac04f05c52446027843d08560b8a47ac1f5133523be325863d0946127cb1d85250a4e182c38048eb840207d44a248e3927a24ac496949b124115be251849f0e9a1d14b7b444b88ca15bc379844b2c912386378950a91bf45548ec8267231523762a38a3a91b306d4306927291af18142c448d187561252430c7df2a161bccb97860f08ce2182455c63d0c9e1e1c7878784910f1dd42ae921c9107013c9fd45f78bee22063bc926e90f7183c233950b0fae21da2b7c4650de615ba43cc465298121de3798d8290c3006c6c147f78c7a193c3c3878b0c0e1fd63ef86f32a711f663798eb4839f119c0e747d387de4ec21bec45506f91f463f682fe8ec7)) (q (ReplayFast.packedGroup 6 0x13a4836436986d2128600d845703d219142508477056654ec2b7942a8943006c32280150d310da600f8a4f06d223ac322864f1b0e1e6a225d0752dc2475221fc47725310bd617a907286d3007c5278369016e006c22b801f149e07a4322863d001a12349469299080208dc35c844b087e27ac19a89a08897459c89191c504da12fa21fc325063e26ca05bc01b08ae007c52786450c7a0054006864f043e112c26f85150f3a4b3421f84791b0e4a3c94689190fee08dc2508431016e4b24251831f22ce080411e895685eb459c17a91d28a2b087cb99801a89bf087c00d845703d2191400a84772532137c9dd940e89bf006c10f84572a75128600d8727057e12040f484a1242248ec8c4915323ae099c41f44a384022542225c01b001a2184379972f0fbe5cdc225845726e60dcc24a449f87de47c205bc9a50eee26da00dc01b043d027e7fa809f04f609fc133916a813f1d3413495e6803702dc322864f087e361c00d879b0945006e21f8d870c8a193c00d879b0949006e006863d016e08d404f801b093d12fe1008948893f13ac274910d1375006e1fe800d0c7a02dc11a86450c9e10fc6c387a5123212fc2d89649003e293c0c184a1035606a40d18f77003610c4a9f89348037128400a849f00363f6c902921122a64624014826b230512fe0d19268894b0fdc0af83bc894711e43228015281e0fdc0af813c887f007c47a8a4e86b3033c187434b836a11641a58440816f0d6405b809f003e191431e800d003610fc059952d0472128c2ae443f86b202dc04f86450c7a00349f08239087e128e2008103092a1d54afc443f86b210fc22c8401003e293c3f295d111e910fe2878459013e003400d92a30c1e0c4c05985192c9212b221bc01f11d6293a1acc359003e293c1b4c47911d50d66200809f0a7a123422d801f149e08044b988410b0217bc144d4bf10dd02de14480b7013e527c3aa83588513116ca9d40b788ee100431e800d01060aac9468238813f087c05b809f003e192c322863d0942193c24f801b051223bc306845911b2490c2d5819d034e13c435c953b053249a43114289803e293c0f4849f016e0a24b1d84a30a4a172c10f84370c8a003400d88eb08f2231c99281df2856404c21393ef09190a2610f801f149e02dcb97809f0c1a116446c85b124ca490c081828906d110de250849f0d6e020c27843698c8a193c3ce863d0f1a007c5278431244e07d448c8d8713350a262a389f90a8e28d4089854703ea17ac46e898b29fa18842af8a36843f007c5278207128105fe4a081fd12ed04f6b3b93ba820711649dd40b78c9618f4250800d093e006c0bf813d0e06129427880b7000608d414880b302060a2410f91f520460da48d9428983d2409c8db82c7087d087e32b800d003602cc2508729145a275404e9021200a55ec7fe410383d2128424f9207243647dc90a91792dfa46d205bc64b0c7a04f4381817f086e0a24252817f016e040c4ed82c52365040e05b813d02fe07a4081821f236d10fe0f4849f23f2003400d89c90a0e02cc813421f858a1cdc4ea4103816e128424f84a509e204f40bf872913aa0b24162900523564f342cf906a816f127c325863d027a1c0c0bf91f70cce129490a81e924361284903821f086e13c404f8103243a1f3c93980b723ca1eac21f8fd4816f10dc3e784a50c9618f409e870302fe48540f4921b08b60034327801b283e490c8da80b71cee409221bc13d02fe007c3f284be82071eb43d391e51faa040c8da957b22f10a26006849f0036542c91080b7086e0a2481644bf8c9618f43818920894b003400d80b309de192c31e813d0e0605fc2528715204a03b47e444a5801a006c059864b0c7a04f4381817f003e293c95184a504022532252ca33013a0804494902486b3007c3f2413d827a0d621b4c65f11b50d66006801b0166404a09ec4ef027905fe00f8369149d04f60f4864b0c7a1d743ac87df0e0d027e09e84e9027a10ac21987bb0c9618f40bf809f09f604f41ac84fb009e07a424f84a51dd23a8c72e8ee30e520b142ab89d4894b013c0f484a1097e129477e8e5f1d4e1ca433e8938897f197c0278f211cd63abc3968e39058a12fa252c65f009e07a434084a51cae3adc019872928260a1441344a58cbe013c39b893909be504c14584a489bf013c01484a589d635c21acc04f03d2128424f8eb31df63cb47378ee71e3e1cc413f86850066199ca09409f885610cc246801f013e1eec2ec8433149e005400d80cf2b0a081c471409f8f760d64325863d0e0e013c25284df013e14d429b8ddf0a2a379a29ac04f03d239cc75b8515858a276a26fc1e9087a10cc1888f2d1bfe3acc29b82f113c9129625084de86b31284252835909bf3bec250804f1cbe37cc0f48efd087a10cc1888ea7058a0bc44df44a5827a145425284df1c19129625281e9094617642e892e30d0a127c6f784fb1c1a1c9c0278ddf1c8637ec49c8de68a2b28f40f48537027a155c26f8f3a86b304f421584330f76192c31e817f9c421c0209ec1e9094204f47898ef302fe37dc29b8a3c82ff04f41ac84a11de607a47898685093e3b7c02780030f76192c31e85d10946148c380872709f610ac322864f00360a64a5387511d5624e4783413d8f76192c31e85d1093e128c1ac85230e0207a4250843d085617642198645002a) (q (ReplayFast.packedGroup 6 0x138610a821313fe26ec4d7821d0e25136e10a821312c90e0e3e982999f4a09ac8ab41c5842a084c0e2402b80464a2422c800b003202bc22a8215003a084c32e802b0f52402488e916101ea46d427091a50cce13b48df868304da36a4b48840126c236ec8538953101100ae944845900160064057864d0c7e1c04973877301ea155c809802b09ca4682015c00b003202bc9b292e709f6193431f87010e4e0a6426d82130006199c015821522ba46cc341826d28250a6632686470c7e194400c91ab053208548ae805b0426000c3338727042e0bac1868745236609b41c147738aae1934323863f042a085c328801926ca1dcc18682988ee71d1c808465d80464a2422a84590ee6002c00c80af0c9a18fc07980ff12ba1c04973872709f6155c9b2901313921d14811895705d608547fe86830426000c32e89392e8e406c2689020939303fc10a80f31ffa085c18689c9204d257607f80f3042a084c3d48ff71ffe409413389cd12ba157427d84ed09c240bc80e868300960cc449c49cd842a03cc7ff8217061a40c44e4c2ef13ce08044a7495d8e9e40da3b9c00b003202bc31f86510f0e254c3b9895d01e603fc81990250ab626f23b9c64d0c7e004c00c870125ce17fc2ac8a810ee525764a9863f0ca21e1c0058019015e40248e580f5137a25dc8da809d013215644ae49538c7e19443c3800b003202bc32687270e02272480491cb12ee02644a9877712e12726326863f0e4e1c04328878701e60cc44bb90329383002c0098019036a02bc4f149bf842e086422b97092e0611024deca010eee29424ddc9ff0eee29224b4c47908b64a220adc15b1b5625a24dbc27d04ce3e7a489c9250236244a4d9c457100f002c10b82130032201cb844963822a258a4d6c909121a20cc43696430832121a4d5c42b2485269630f8013003249140ef847f01a1268e23180b2933726844cd8926934308140fc8958933707fc4894943931a250c4c246ff8c9a18fc92484630dfe5c224cbc32d066e274a4a1c1ff1285264e4c981e712d9265608b811912a5262e0d9861b13152646005801929b61f5c059498d83e6079c4ac498b89e648ba4c4c1b50f76119c94449878016006405793df016525de4e0877713ad24ee4928777127525ce4e0891f022a252a4a4c1b51291259e23a946892bf268c3bb89b492af004c00c80d092ab1adcb48495194061de4520494d8eea27ea4a4c47508b24a224a0c15f0f360f0249ac47b05660c440da846308820d141a3834b0142029c010492d8a82532206cc0d92e3e3d147af80ef1fc124ae04e809b162924a61888699061524862a88547179d10f618896230e5101be027843d00de0b8448ec7470e0d246600780050161245623c88f288e3053c1e5879708e2498247ac6fd1e5d23be3dc85f510b923ae23f910a91c711fc45548dd86324caa46cc4590c06521446c924291b74964adf871491b35cfc4208dc286970acc185928706960b8245bc61f116d22ae30f910b001a077a44dc2d705ba11021c5c38b070e459a1c4d0df07124332445c07f00f20082443c553113644fa430c06728f12106044803d001920fe92c84230399209e300861f08ce490ca4295672216077c044800c901300bc3559141119e04649f340578cce01349a080568d2f5c8c840457f8d2e21c439093230afe192473147f78d82023427c400d801a496a078c00d01e11f3e00694a88f4b0034b78477f801a1dfa3d1c00d29d11e4e00694528f230034b72478d801a54aa3b5c00d2c250d9e00683668eaf0034a65474d801a50fa39ec00d1bd91ca6006947c8577003415d4715801a35fa383c00d137906be00681ae8d3300346e54685801a53e232cc00d1d51194e006875682e300340b84123801a048a327c00d2add04c600681308c9700349b14645801a4d1a0a2c00d028918f600686528043003401046238fca0bfa2e0c58325dd167e02c90348a0b1efc282459d8abe16662fa94fc8b2b4da41dd825a809b009c02680748b27164c2ca8c530da631622cac6d90daa33222c9cccb18b61b5c66f45818cd21d443804537809e09fc1398e528a6b013c13f828b1ae114560278e5689bf09fc1338e8c81af035c78544cb809e10f42f1842b0ba21eec2929564897f099c13e8d74894b013c73e8e5704d635e2251cd3519561c446a744a1821649dc24fc423248510de0db86030b26077a218c00d05ce0b8c04492d486d310d421383788483090454483dd150909061f183e9180d08fe120823e869700343398dca867300340d789e2843f00249e4401f825653b2006c00d149e082c00f400d8b66003205bc8a3111500360068a23040a250200fc00d1445006e2e885d90c6500562e59324801b007c5278015043e07d428783390b964994b2492ad0bb2006c22b801f149e003425682d9069611e447a400d803e02dcb2481830036115c322863d001a10c43f290cf293e1ae411b84ca8673006c924850f016e007c2ce88ab067211e40ef87e50346125219cc0b70c9618f437f801f149e0ce448e898d13122654369888682ff1b343c04015803e293c00a817e84bf11d424f41e987de4bc200ac01b03d20054250843e802b0da432280150946097c21b87911b0e129448c44a386d2006c22b8401251e27cc322864b0c9e18f42e0873d003e293c05b8a550aa20c9483590650f56) (ReplayFast.packedGroup 6 0x11fc30f959500de126213bc2170426201cb8486cd00461bd439386470c7e08540058013003a4b2425c82ef099211fcaac9289061a4b0c0378e791d363bc413b8f030cce5d1c79442efae121b3437a880725920bbc31f86510c06550c92187870ee6044c52b831708f611fc4c18981130a112e24187c5120e21143ec4317ae121b34011800b003a4a240378f4085df0744225956b0c06550c23d92430ee6044c17781f3143d0bbe0f98a1313ea282c2fc94ee85db035c4ec86ff062e0bb417789e9129e0cd40fc81e7133e248c947897e85df1bfc48942ed85de0bb218bc6ff042a085c2118457062e0bb2177d6a112850bb617889e081af27641908a21042e084c22b970905c20bb437a800b003202c4175821501fe0c7c07380f905de11e4387891b01ae1d44244969081af035c3a49082923725e40fa81ed135e246ca5191270fc606947b342ef842a15d424987470ea63c4c1778e8885db115c27086ff125e0c9418f81f9132626c4947893681af035c84482ed230d24be4d9832512d9247e3dd96bc8f431e844888215087e26cc3a3823a9227085421f89b32d35237e1ff813289b7085426d884f22d209b48e3484f84ce09fc8bf4819842a084c404c7d304ce09f47cb4575937e00aa270c4e10aea2882270c4e1041629323ecc3c5067a5b7a3d4c4650fb115d62708575149a07d44cc47a188ee26fa3cec21504263fcc7fd82692001161e4d383330652270a270c0190c021e7423384e129b6213a270c587127e081427045878f3a191c31f8215042654fc2c387a12b5a1ae404f89b88f43066c4d2458789c207cc4cc44e189c21f8451044e18f3a365c4c484670f7618fc32887a109c228844a494a3092a11dc3d495e30b0e10243c582650ada2024529832513e1202601582bf0426449473891a88f5318fc32895432afd1e86951879d8f3a26640f389748f3b14dc2bac1b70f7625a229bc2f1144113863ee89908993112c4c2820b131d112e0fa81f314310e3e7cc826d1f890b26b848eb105910e2e28e80b0871308641099442870f02644044317ad360c32099c219042604ca178c1ff12e90b0e1368d74839f17d43ba857482670de409995ae819b08548b486470026007432885a302fa1e8487091db25860e3c06691b0838b0cf440c419d833a244c497419d932a258c4fd41998c1e073a0bbc997143a0cc44e140cd8b1e2832015c199019a00ac23b847508f2108c3238013003a194410c82130f3a27644cc89f1063607140bb83fd033a0de20e2c215038a0fec1fe89b9127e08f40a490cc838b0714161838921a90b0e1c7838b22ad07168ce838b21bd06660158475141d03360158479133200ac23b847508f2085400982130032281c4ec8a0f13e20b0c17889b9038a100406680bd0636413482c9065070e41041a9819920790bc610a8213062e08f410e9104858700ac23b89d908ea283c23c8013003a05dc49f814913e2004c00c80cd1261035e385844b05e20bbc831402b80561eec52b802b099218fc32887bb0f0e2764215849301ae1f9439382c30eee281a161c7bb0c9a08541098e751d2e3ae416182c51b9e3cc4973858109f6147c7918eeb09bf1a0c49c40d7805610ac24989d9099218fc328802b0f761e1c2f185d10c9a1f8c38084e10f52137c2aa8a510a46035c25887390ee63ae2270c63f0ca21eec3c38f311d660cc44de44df8c7e19443dd878704261b544de8e75058a3ae2264d24f005610ac24683fd137200ac4ec8329042a254425242c9842a084c1648eaf1cae09b473e42c9842a084c29b84df1cd50b1e3d489d713a61b4c4e3402b842e0864015845b11bd00ae31f86510056132416384e1123e115422c848b12961e1c005821300320b24366893b129a1b544de84ef09d61d7a4a8c00b002602124a6c1f912e1252e26481ab058d247e10b821911bd13861638217043213841fe845512f61102270c2c7042e086427088df93821102270c63f0ca21164245894b0f0e25dc270899d080207e448f44e1842a084c46f42c793b21324246845908aa00ac10a82170ca2084c270809f092a596c4a687550e960c341638a0313da087418b83e122250b1e1098215013e139c366800b00321b6416389f7015e149a163c213001600640578777058d25361098215013e09944a3c6470c7e1ae23d4c7a914a21b5c51747a98db21b5451544e18056115422c8a5713721b5432896912cb625540058213003226f4164c0af058f138416482c7224113867fc82c52019132601584c90f52138424a4809842a084c7fd8f4704d63fca270c45908aa1384404863f042a194410987870cba26748ec82c522a9202610a821312ee257caed82c51f2609c488844e18c7e002c00e8651042607149b0878709c225dc49d8809213e0b14856480990120b140c88f92901306447db44e1842647648aa84e121891ea6264849289c30b144b944c98056085c10c84c9088213242468213042a368c0da81b70c7e19443d493ff12f2251c4da899d07fa07ac36a878709c21f8c4d847a9899212340da81b70016004c00e81c507ea4d840bb8e0f127d1326005801908b2122c57a80af202613244a389b5133a1b6436a89a91362156410089ae8993002c00c80af20262bd4323863f042a084c264809e8ee725443bb894c8e2709cc7c6465d8e2626dc8b2826b1f65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99404282988057492c015404b842a0074109815b013e012c27782988097012c1f3801c8097085400e821302b6027c1328651009601bc2708a1f0266118c22f89c30b0e0672099c04b02b60074132800b043204cc4a58215003a084c0ad809f009601bc2708a1f0266270c13285870ca206764fa965b043a06748904133842a0074109815b013e0e1cb84406f842a0074109815b013e00bc01584570dfe1d44b84404b82b60c9c10a801d0426027c13286470c7e012c4d986b88097056c19384e100961174099404b89c2287c0ad8327057e01bc10a801d0426027c32889f52cb606741f0804b22550e1e017801d04ca191c31f9574864f007400580190056270c0578959065202643ce42c980160064057801d13862564194838682b7056c16482f1064e0c4c9648388864f206417842c9858a28820adc2c5019a056a162c02f003a0994323802b08ae0b24162415b805e18fc32884e10f0e056c00e82650c8e085c1098a1f13ea0c9c7588405033a448410e89c3270a2542193c15b09c2287c31f86510f0e067400e8215042644848b2826d23850b1601784890ae9056e017801d04ca191c31f82150ca2084c24082c5114a251c7588405064e056c3c3865d0ee604b4178415b805e18fc32887dd1282056c096878b12350c9e1098215058a007431f865105e254fc3c3865d0b621dca163c5cb03bd0b162708481003a0994202819f034a12040178647042a194410c87e905e2180c9218423078216a43cd427b84fa3e8a137c2711f2505de36f827104fa412a017c17700560afc037802e834309bc13d8f8282ef00bc066c01d00de0c9c510404b803a08548b28269233500be00e82150426576c27784da803b00bc105801c805f26e402580cd144100764dc804b019a00bc00e894f143100764dc804b019a00742ad86ff02ed00764dc804b0b12180c066806f057e05dc0d085a71372012c066806f057e05dc35b86471372012c2c480cd0c06187c319806f057e19443cd81770e4e138431f82150016085c009801d04260064b4882a509ca16b45468785016613ec4d2817d07e211f40a08773264a10f43a382c7058a45348999149221e197c0188682858b0b147ea91fd230248b43458938858f085410990bd213a428426f90b4805f13842c489b900961f4c30182c70c9a00bc92189550b4e250c1f8892e805f0b1c2ad84e10096162422f802f128618fc328845f0f0e180c84d88e5215610dc3b985dd2d6100be02586030b12187c319863f09c2194422f87870856108c1638727036a08540058217003a084c00c81132136239427d84370bba1d2428896b3264a1dcc21e912122ca472c8d3874b005e19848e186838d06504a21bc6030c3e10ac21181b5003a19442f384370b5a12ba326c603034306842119243035225520d0c61f042a084c0ef958503420a82163c9b90096162427080cd0dfe187c30187e70c7e19343808633239e155416347d3819a18fc32889330fa61fa43c389bb23b124ce06689328b1326e42c4804a926f1adc1524589819a26640f98a20833b1ddc4fa40cd8c7e00ac27086510dfe06741fd878707ea100415f806f126e476449d8773019a162249bc63f0ca21e1c01587e3091224dc75c893b0b13081c4dd419d8056115cb8482150426571a025c4e105e226e431f800b042e004c00e86510426254c015894d08ae0afc17196510a4213ec28f895708020fd41fd813b0f0e012c2c485a50b5a17540be973d26f9012e31f86510f0e002c00e813b042606743b9909d009642d24abc9b90426085415184ef0541254e10a82131342249cad695511432254450589a1124e25641ff89f5067a287c1ff89f507864fd42d78a1492a32634aa88985143252dc4cd494f865a01ba4a6c217042650e4015494b8256587a4a0c647042a194410c847d2ab225024a4c4610f15250e005801d0b5a16cc0a0493fab4645bc896826b1f8524de0da8463251124c62f794bf29790e2631f8651103204ac3c28388925f004c00e817d13492396301800b0032490c4d1909a91bf0f7422388e5263a105ca57481988be04ac4c3952c8fa7117c46f4299842a084c3e9881905311e8e1148eb48d7f1d7435f875e845b08b43d14883855200e4151467780c200e433b888287630ec41d684408bbf177c0ef49238c921c0a0ebc06503ae530a0aac55f0c2e13cc0aa41d781a2075cb8548618112218248dc4672e19244e1fb879e8b07160c338489b801200140be4827ac0622f2082c1c302091bfe27086fe900f013c44d45f7823617da3fbc1b72b291f163a2929c893b00dc24e47a59312209a3d0c4572cad07a623a81e88447199c11147498a261fda343c2150d0d1b2e37486ca8e7b013c729470f809e35c229bc04f1cd51326adf9460873711ec1cd42f988de0be225cd3e10e79126622d947489074b84ace444b88be1e92197c4492d950c5e19796dc85e7114477a42ef88de0bca176c04f239909de23a8b0a81af0accb64406f89c2035c4ec82ed00de115c231853680df01bc3d089f080df201cb8486cd00de27b44f081f3040a082c4bf892313ce52dc301954313be490c4ee81130eee112a037c8070c7e194413b89330c0601bc3c38317143e27d448b877705dd0c5e31f86510f0e081448b893b05df11fc18b406f92665c2436680230016007410c80f9122e) (ReplayFast.packedGroup 6 0x263468749259a9a259403b898712f624944a684592a76268e63c8329187d26864d08bf1066230f24d0c335065231da493c4770fca4afa492c92518ea0c6c6544925924a0804588831b163124964938459251e07d4492497b9a9a25ec4a6499f83ea080457c4935926a32aa4bdcd4d12f626760fa8bde92f725944bd8986933303fc91349879332343c4c381f317b926664cc899d041607fc5af499d967a0804686499980ee26644cdc32d1a1d26664b2894f18f2265e23f82b308c626042ef86df02e2085cae592588bbf055c08f85de929f01dc4a78d0e932b49d4b6f407780ee354243ec63b10f9264e48c936680ef25942d980769323524cb29498f88a617ec36995291e0926360f98bde930b108caa6496d83fe2d8247fd00d01da3eca03bcd4d04022d840fa8bdf1312120403b896512ee250c22c953b0a1e11dc4b6823b02064a3469a8789130a46e447f898112f125b64b28989090201dc4bb969712d926266a689878416343a4c2ccd90ef634fa03ec6b300fa55c24c0c463251525fe22c898692db34d447fcc79293634a203bcd0f00ee3532459c8b3277223fa03bc20100ee2d82499c6a929a101de0fa89650a1e26044998b9b170a2f5422882af0eea52b44b689091216183495793e11066225c9358097174e1e241658113023e166410e874d0b7a2dcca8a807701f63eca499c1f5130225942878479130a4abc9f0954d0c2224cc4bf4987918e25ccaad498598f234a44878caa93071d34957498197be25944bdc50f12f634d42a3861512ff33644988d3e92f704a4a96812b0dff028437f497985661d3c3a9942b05c618dc11b49778c1a4abcb6c926b0146047c10b86de907711e4a3445c78b8e20ea4bac6a907c21ed24b9c5cb27d925c64b8809d01362c424b8cc6901322d224b6cb9b1786243c5c241298252029cba2496592ca2b8a4b4c7bd25e5194e301865292cb08144a8495f88c62362209c0c10e22104a4a8cae312a2257a4b1c47708ae0acca0b87d492bf07e45b046e388aa529a14bc6cd004619a422b87a105664b1421f86e3052e1a549f980210f7a04724aec2af06360b42209c6d30a9e0c94730873f0826103c92e443d88fe06dc37a845d05663b04a199357122202ac0999581087925464a8895983da2f7a4abc0f71fc925464a8893892ab117c46c495186ce343a2dbc711018216da188c2b308c611fc0db8ec126ae57540998311087a032c06489512b01254e0b8962892a31744164494f864232aa4a6c20116c124e649c8d4c9297185456c494780e60cd47db415b8196056a4a1c5470a9a346a4a0d2af1172049c05182190dbd24ee1fd8ed89273081c5714935863e30fa499c5471a6924be30a8d34924f249c625832917f9249e18d831f17e124965c2831b1735245ea9a825b00d649a247ac25f2e4207a2472c61f277d238e041957091b711fc47581df02ae05c246cc603290a490c01e88ab88fa015c044910a911754fc00592a290e705142c3484188ea0fd4a3448358c1e1fd2415d5e30929207e2ff855915010eb61d68807821a201a40cd53f023e4a8cab386df0146085a403c06b02f920060998d588fd70acc47a47d38fc608ea3e7c7e1299d1e7604b82ce8f1b116c9dd477f8d621d7a3b9c71108e654ca38ac4790c421c5436d407d80fa59b403b801c8ed7188409181e28eaf49d43ec474d814602a400e474b80824dfa394c6210db611e4951953f0e2b002c0ef45018c2a1402380c56702d6049464e45458a8a189a37fc2170cc11b7e23f817103b51b0601788728d171fac17f468588b211e41c3468384322072330c479058e49aa32fd44b0c4d0e5e11e83968a371f8428d46598c3a1f8c2ac86328ca7118c3b780a12486029c21b46518c06118c3b7800b2485193e190932a8c9b1f8cb4346478c3e180c319463f88aa4d2a31ec63d018202f45e7463d994202fc5cf460985aa0bb22eec17103c51626ae08fb68b0f0acc212834505c64a1c01f801c85ef11bc11e831f05ed0e36233860f2da908861e883d707962ac20aacbaf03ea339202bc61f0432077a026c68d0cce00a402b804d1006200495a881f0e424c8c71c8da5044220ac70e8dd51d0217cc22482af067a0e340aa4575888a5cc2250c1b50942179a270c6f52551137e23396fe85e70c6c1579085106a0bca26dc01d0276050405086088973118c0e6449b89362422244c66f0d820082005c00b1081112e005888a886f002c4714431801622aa1c4c00b12690e1e00588da86cf002c46c4327801610c2006c00b001903c600580f085e3002c3e742c98016112a162c00b0efd0a66005878c8433002c3b5421780160d9a10ac00b0ead084e005874c833b002c25c417180161ca20adc00b0e29051600586848267002c32c41318016194a091c00b02e1033600581228097002c327402f801604c2015c00b02890086005863c803b002c0104019900e08d2009c32103fe2982005c0190026085c0058215003a0994025802b058a04cc0668085094a103448b847d0f22191c00e8265005e00ac10980cd042a012c0058013010a22947588217058a103492582f10591033601582c5019904ce01582c500960074132840a80df433413690d88057085400e8213013e00bc32382650c7e1ae43a8804b042e01bc1f383e107d62494015892680df012c0058013003a)) (q (ReplayFast.packedGroup 6 0x18c1038a9f121e2baa521c90f153d290610e8a92947f1b646ab4a3d8be22d3a51dc09d15d91b2636484f894731b4c36b8b8a944f2974545811b1509288e356875c8d931b24220467f8a82289a168c33105a10a5e3a882968027081400940198ce600620bbc1770cfd08e611c8a2293cf1ce44f349fd88c627f200fc3ff003d18fe23a863e80af11f402b4677852219da4dec465137928de02e8dc6946b0acc4f74a3387f61e22502c7d5056611dcb958457140926b622289ac946324448ff423f830608fa0cec1b5033928be23286f3095911b6235846d174128b630a8b96944f1c445134a2b822e32f2513c6d7144d28a609181de91bb111446e49b790424ac44db4a27863a1cfa512cc7f0da63202511ca2319260cc46244a23864a0c6c6324a2198a25c5464a4239866e0c841968c4e833308e4021803f033121ce15988729417008c505972a943f0a1489249f393e6000a50ec45729ed286e3cc96a894330a2c138917e942f0a2c13e914a942b1a5427845358a6a35e20c3c18721d1284e0408a11896a13c24f9d17713e5283e826906d04da41624f9d15d04da46ca4abc47512d1037606e89f312ae41d2439c25510e60ce422043898d3a09541c449d58566115c4ea4a0d8dea4e62505c6cd2b1921ce1a3825710e528263bc8bd8940f03045b84a0585da0b82501c5cb27c5192e21a81110c9528063bb865c93ff41dc8c980e31f7527f6093896c93f7151c2a68cc493f317c42f58b5c93ab4aa44ea82e293c727e405e89e293f32f4c0608ba093ef599417349f5a2d2471c136912493e7037484149f18f7a1ba448849ed80ce017415449eb8566115ca6c92a893d34e6c4f392150e62486a4f3c72d0e6e485a392c1b925b91c4e03987128d7f1d7435f872492df2ab405e80c114f514d629a8d8c8e2722944b787131f0527963e58df502811586173867305c112e62b084b893c702fc6514095856a02524f0c6b32d6d17362e68f0893bf0cdc190833318010b1630582c493bb151c66849db86422e824ecc5ef0be22d0a4ebc77719ad275601f936c93a71b9c9ec891a84431b1404884f882eb05d411089d282eb08844ea416d82ea05b400e49d587d20f7455749d395760f8c65b49d19a1233043ba8cbc939f0f5c60942b788c606d422082b705661c924e6c33f07811ba637d86e9004103764e680eb01ba40b24e6d291237927263ba8576938f15444e349c38142270a4e3c54d1a5d26e62a389b88bbb11fc2ee46cbaada1b2a4e1c0a7024526fe15989be8acb15943b049c1802e159ca4a49bf88c64dda4b6c0a112d926f6379928689b717ac26d491f868a247a4ddc5ef0bda34c225cc4630b9a159c25c9243014e05024dcc54d1a4526d62a68ad0936710bcadf864a9243188423f925903be05ac0b845bf8a8e153467c44db8bda349a031c20100c6136c2dec1f5160114e60a2891080c7136c0b2853908c6072c031924909b607d44d988132a7616f449085bf17b124862b7881308ee260415981b52a7e4a8c48f8707823e1c1a2dfc62517ca1e245bc8bab0aa20cd43bc855d237116f623b81f5056618943e08789124215742de87750eee2e922ded1b901ce03cc07c907f20523f34af093668a73136c03181f51366204c41a8be903ea49244da8bca8a17152c2f687750da64ca448389091216228c44688970c4e16fc2de850b2a0a3a72031c9b309b6081c0fa89b900c62a0a0b2c207024307d45414063ab7a3c3c2319265062604ac1fe81212a5a17342e580a1003a05940d680630b4214e4b0049b983ea081c26d8a8303ea26cc92484db137220d45e5850f03ea2f6c0fa8be703ea2e840fa894d17a526e60fa84db17d207d492484db179626cc26d89b58a1e07d45d68bdb136a2f4a4dbc6150a7e54524dac6150a7e24c24d9c4db135f07d44d4c20b178125362a68615126a2244a8a44db8c42253423184db08fe0acc92c81df0192048c05396db038d136e4a689a90c4211e40ef816b0db6361c26d89af1075136e23c95bf08c60344aa6800709b65d124d8c71115b926be310847903be05acadf81b72b7a192caa692ad2e8a1744a0e4095814202542e784b8838b0f240e249a9841616ac9c3401f88c6007a4a6c94d134f082c1008b4484f709ec888494d9b0e4ed23e4c07713121f846a6894d054f01dc1538989134e1f24a9f4923a7e2022c2208109821251ec48d863b12450a9e03b89890fc20a9c4d447078e0e4a5ca3d49a9933a35324d3c2a717be07b457149a5823a25a4099830c933700440028140830f061c8594665806e1992153c0770c1e26244cd847924d606a4a34404d84ca0a9c27484e31e223c348fc90f3241245ec7e5804d0005268e1528408933726241b38938931b1f7443d49899312343c10285b315c51d6e099875a862b0c5412b82ba930f11fc3d24807900e0c2a1c6cd9712361d1c1c6497b868a0f021a8c82f088611ac157835110b525b6053801c8f5f1aa4a6996810f5d0b4604e86d705a1259638893b28df31be43738020926b185406089258e2224b203bcd5100ee2594492893512da25ec8938401134525ee03b893518f20cc46a7496d933631e24a7c47b2a3524d6492807712ca253c22b893508ee54ec3268d4f066a30fa49ac92500ee25944a7896d0fc6527c49a496d99560c946a7494f9a1e25b44a789250ca6) (q (ReplayFast.packedGroup 6 0x1e0cb2788c290b33b0c9cf48438fd258f23dad3e12e0a54b21aec35d04360aac35287b48a5b0cf4237885b0a590b0619e844910ce0b0442196a690ab11c442a883c85831ee4432886710b2494c16046f9a78e1be2458c279209505660ac968a915b109493c486d884a044238ec71d170d214e5c3871d175120961369162902f10bc21a83f9076d181e2af945f0b2112b630384ac8fff5cbc68946898fbe1a223bec2992a7d19ae3d39122831b19ac0cb818d1ef519ae7df818b21c907a61f7833f0cd61ae4ab9869103d1158619585608e875694658441188221ffa38ec21d16e91be641295210a5512de2938529096e13dc00e425387ba094a37bc6f7058919fea1683c08333119c3079511033107562c888ad03a90d0e2168435068624a22fbc84310ce23721ecc3f307b1158610e911e872f1e5c1ea814f0b22214c1cb41c1838253742fb4473aaba4bd21ecc33f2c650c8e40b81d485e717cc77242d987ba2c3a129c3e7181902de57383230b4e16b456b8253016e0b643e087e3261a29841ec8b11090225443e08a5f036222c42fc87b90abe2b7427985430c2e48bc36c8a9e85b312044a883670fa62c1c56e89e3155a2b840d9861909e60bcc2af88ef153e205c32681d508ea2b0205bc0b715d6245498640b7854e528c0899487012e2b845758add0be6366c02986cd0ee23e2c05b926e84a72b5c57482d904a601dc2398aeb14e2263c56e4473960e3c3c5758ab90da617e42a7886f1202242442688e908e2534c560884115250b6612982d90ac22baa16cd4a30226094c03b8ae915d62b842fc86d30eea56dc937425395ae245416c930d00a61df43f088c3122a366ca4382a708e6533c37c89fd11e6125406a80d308ea1e7c20482530cfd0b6648a82d926190d7e52e81e714e50b6615394a3290e24543f080531b3611cca6786e705b212541af95e30f3e2794aae899b0e3a4b3433fcae915822ab43cb832505e911ce3f0845b294e11cc57443d98dc60f62239cb07153e11cc55645758abe2722191cacf06462b9c56b938d0aea1d0c9c78f0f0bf2111c55c83dd10de2434436864f0cfe2c6454f4743a71a15d43a1938e91632a6c4878aa88e8717e457087430eea2624aaf8ac108d20f44331832d064219fc54f47438c0617e457087751042241c451926f0226426c9218edd012e118c55c8a9f07ba1b6419689ac8aeb23949c745618bf21ee45718a7115c22b742af8617036222c4a554323959e2b9c2ba8ae90ac20c8c33fd38d0ca62ab2191c56105d603544d88323271a118c46c8ac10cfe169c4c4467f8b161e5c3cf91d28c37185caa3457595ce15842ba861b15aa2a74a4d8ada8c3715d433f8a990c362b0a33fcad70aea2a7c2238f05121223a4419880b0da60cdc4878aad11d6153c05d87430d4a0274afd89ad0202086c14183c300e20aac549457595d22b5c5758acf0aea261c9c64575953e0cdc36b80d50aea2ab405a8b111362402a2bacaad08d61e94951847d012e1114556950f105e219c47385750cfe2af230dc7c114a91586541854183e62b3a239c47315b914e63108a2888e7150430d84728737282c159847708ae15844ab89931ab20e6c38c853894c31f8cb4448518bf2214252fca5f14c2299c537444f87ea449a1ecca9f15d62ae4538844f15c10f361ec83cd25bd0f6654383d9155d2cfe21382b927e123964728aea94cf0bcc53344ad88ca12b4b1c9652967b1034523840a958f0cdc544491f856611ec48f4ac593622ab2531ca63158e046c558424184820f849e14abd957a0f445624b19a9362b72588c09d0136297a583c36715052bd64b6876e95db151c68c4ad98fbe5b02568c2b900392b360a6814b175d123e213848e95571decb68458788fa118c0db82b30b0d0fc61f895c295470fc4a754aa187de4dea285cb890a162e0a54ac28f29ad2a2e15c8a4692b71174159895b0fed161e2c389690dde0514099959a90e71c940a04587856611f423181b5250e0b8c48880a110e6110418580cb0b0d2a164dc862694ff323449a8cec94f71e5c60b4a79963a24d45aa49a5934a230253ad56726de54fa52cc7971769295e0a6814b176924be309892e90c7218c0fec165040e07f452b892114b20804a4d8a712ace2baa52cc20715b9295e0318a9e94ab2b14a4d8acc94a718546824a51840e2a0a527c6252d2d293602182a494970fecb2b4a4997121b645f24a4788f64d2a511c719144529160278872948709041ef93c2934b23a4a78456185664b94b958561009e2692496d49710dd2236b6388bc83fb07f4431c20715ad07f60fe8847840e2ab20fed38903fa081c0b2872915d6018c5214473863a0abc23984f30e2252823fdc5ed112e218ca8f435faa7e1eec22c81b508ea18fc39296c283fb0d7c9c4930f03fa07c458086db01762d545b486150e2224b43fd88c116aa14fe29f86150bda189a1afd389148a29243ef8a4b2a16365c41a953f25461b343b88113012e293454a92bf092a11d41e195e315462a84224833d06be211c4468a46949b292c95180972a7e044c3ef8d970ee2542c36688350e5207c45be92bf092a11d41e195e317222e3c224833d06be211c4468781172d292e5258a6103d659c453a4a4b83fa07c4b388aee94932914031820715562a54a4d8aa6948f1e045534a45a7122914b388164948b) (ReplayFast.packedGroup 6 0x24bc09789a703ee17c4b23854a83ef1904497812f0be208445a389a72c8e07da3b5c797166d08464fc820116ba269c3b582108f07151c498476b9b0e5cbc03b8613025e17c65958b6b118624c2108c9a71b0e2d844d382110a9711e4312850b87ee021a108c9a71b0e142c1088b6a8a17269c0fb809503fb184c53987010aa21de41e5879729e907de22d953b0a9629520b2c3cb107904be09785f10bd617b40b281fd03ee142c787820703ea29f2285c12f0be217ac2f6816503fa07dc98441fd840e29947878ad283ef05940fb8f0f276907de0b2812f13f20d340f8850b03f9059609785f10bd20d3493281f502ca02545804165825e17a493285ed0be22d3c0fb881302c90ffe1fe935a82cb04bc2f4926504160592115c5ed14790596312816483ef04bc2f4926513f105963c189d8825f05949c4876b24ca172c1a68827012a11fcac281f70ed60c4c787834d104e02549f0952d24ca172c23f9259273e04bc01f931f279a55644978165118e18943f4963f0256117cb1887b52d9e4f2c961940f2c4e24fc278853d0c4e22f4929820b183504be1ff958b025e08ac35993ca8407077c50b8a1883ef05940fa834d0c4a231404a81f704725554101861306263c3ca9695690fde41d407487ae918b059431287ed0ed60c4c9f08705104e11fcaac89c70aba24bc910820b1a2e33f44628a24904f05944d747af84162efc5bf882717711dae4d381658f5e05943b58f0f08aa263c0fe47af8ed64ed20b2c1650ed711541a683fd139a1eba108ca550e021f0403b82111216225c3b549a584022d723b5c6130ed51ebe54393e10f5e1f040fa834d134a07dc3098b8d14de2a124d2c7c10c4a26923d7c3fd08aa0d343d789cda6b602523d7c7af03ea0c4c5f447afabd22a1a2a5c7010c26152c10085510c4e230445f88e90ff215445398b4f161a1e5c1ea860b0f5d152e309854b13992a1e0fa86448ed71dac3134a5584022c52453c8a70b21209e22888270c4d26961fe8a550929152e36b854b134a189a533c45f07fe299c027937a94e7080459b4a6f917a494c5f494b31795299e1ff845f067e59b451695df2b160072115c22b2d2528965128c6c947728ec57b8b8094ab58b43f44a4b80ca5892516c1bb151528a6a9693e12e2258fc0c049f5a2ca3ecc13c91c2939b0804586492788f609544e646f78c4a249a31cc6370c721bda4b0d2410e350b2630687090591213e4fa8961109e27d2403c8070881287e96c945c9433076c0ef93ad2891285ea248041140527ee51b9634939311fcb0881da936f0cb45fa49b5936a285c7e949b5a38e287c7db499d80725bd20c4d5c514325b9c8e34187830e06223adc5571446012c17c875a92cb2b44b06494d8a8e26d21bdc29106f51abe35786b50041201e21a88068eff1154525476b8aa21c061008b688a1711fc38082d302e258a43b541f183ee02540f893071e1e162c0fec6250b6907c60f88a5083ef07dc04a899c83ef07dc0f580950efe07f40fa809512ca018c0f58be9121e2e320fec1f50c8a13ec0fe850f0626018c22a894d121e142a4a6cbe517b225345e8496589f61a240fe477f83ea02543bf8bcb27c21912423cbd30e222f9a3bfc09514a119161008b0083ef07d410581f6840759649f0955483ef02545e041eb990a211c04a81eb03ee19149f0850f03ea2e545cc854d082a2e6c5168063118a2df20fbc1eb108e02543bf81f704062bbc6b193e117322e544db8b968eff07d45c941eb908e02540f58cb48c8b07d41008aee83d72e840f58313163916562ca820e85df1b1c32242d785ae0b542934095841602541778c852bd232523aac8390efd0bde22b967c85df02544234195863a259204ac2f7139206543aa82f7012a49249648cd119c233344a68cd6812b1d54031819505ee082c661847908ae5a2449e87df0f9212349dd8913122e025460882ef0f2e32ea177c31f22ce080411e8b1e812b184c49e92492592349404a80bb13f6189c45d8cbb05de304204ac129012a085c934475594520bdc3aa89c9032a1894b6687e52a7e277623c81a9010d25feafa82a08eab1d5417b89c88eab0654514847908b21d54a9f87df10f64a8cae8800f033656e23aaca29032a0bdc4ee89fb12fe116423c883b0802564c52a8917063e1d5452fc19f034a198252acbed181e243c60449dd832a28a46c3845908f2177c17b860d2db24abc93580a30e9a1a0c10b926900ce277422c847910761004ac98c11063e1d5695f88a50eaa1fc204dc09b0132314a514c2f70416330a4e4c2011655065617b82071571061e0c38195031e425a341c6831273569c934488f80ce555a0c4cf811f8606247b842ef8f2e0bba3d9c3d50f651dfe047801c85f3155c3bf42f79272082c44742ef909a20dc18f83d505f20bbc17b488f840257a44e445b9912e223c2dc862693932d14189845f27c2072c68b8cfd1a161534487841518ce018c03b49398402082c3128939270e081c5388f0f0e5216d24abc7111a0924e69c3820708aa18945388aeb12ae24e44c7c71510c5255e7878ae10bde255c56b854d0829255e7878ae10eea49243068a9f1dba5ca408995308e2b18349358715039925463cb8cf692970f440e7490d8c26252a477cd3d0e22355a0e7c797039d23962a8854716a5230e2a38b5490b700d49d6478388c2)))) (q (q (ReplayFast.packedGroup 6 0x22fc95d87f902fe2cdc3b587b282ff081c5388161134e15bc53c404d83ea14fc02682a7105e15141278a50809b54fc08984672ace4a8c0fa82070c4a162c026817f049e49240518ac115d22a0c0978a9f0aa22ae4224879f27020cf420f8ae1024e00bc17e86df0196207434b851925f6246a17ecadd15d22ab406a871108de3cdc17e417f809a14fc10384db276e2b5c56e85ed0c26162c95180972a7e189431385b50b0a22f40bf891a89b7184ca9f811302c2143c18984db0b72265c49e89c7012a189c45d92bb0f021e3420f8d468f1b184c26d8627117e1fe43cb841f0f6630ea3c0ccf514fe33aa2dcc1f50f190136309858b0a7e54fc0899567254607d41038781049e49240518ae9150604bc0cc82190aa22ae49348add083e02ec570886d005e2ab406a8683111e01a438885b911da121454983f500991e0629f86132546025c0fa820702064edc5748a8315ae17b456e8627117622f495d8889126a1e0455686d710c62a7a3c6cbdb0f1a107c5d6453f83ea081c68a8acf178205844cb824f1a0a325467e853f112224d2116c2b308ba256c11682e090db11644a0486386a21eec0da956712c61b7a42ac1b502560fcc9bd804f148d2126159847b12d204cc159847b12d24a6412b8a45028a0b8a423ca4f02c115166c385448aef040c2bb48458c2624c241ec427228d093e924816082c70cdc1968a9c82b30fe40ac896d02c6093a417c86300c60582322c64500ed209e2f7864490335a240b047fb881212521b0d687293e10bc1b047d987f209246bd83b92a82059c93347b58ed62d823d7c05f02f11e362a8854d178d171e060831b0aae41aa17ec0c1055e0c6c2e382fc83934f1ca4781c882cb05945c6478b94c61d5c51547838f2e339a3abc11502322cea2e4c7b90ef6172238ac5cb03991bae9c08ae283e307c404a8a768c8b184c1444605acd20b9a25bc605096d07a622a81e88aeb17d42ba461b8bea538a2fbc77711bd17ae0958a6685933c3c16442f98dda0be22a2c459131d0b6622182d8884317d4555441d929a02da14bc745052d0f1e22c871486a306e448f41eb83d6320a0f8c34d03e10c6618c835086c31194b55435d837227020b0c1f502c1059610e8b7a82c315140b281610a1e19120b2c1f5083a07d40b2816117b505960b0812f02ca17ac30d83c70ef652f448388450ff207d42a28161020611245da83610802020c1ae43c783ea2fa21b0cb7b078e2ed20b2c54502c21d5c3ef972f02ca54fc951951710f6044c04b808d03ea06d46cb860f025e542c375878b0ece18443b886cd175a2f2c2a695150ff622f4424888906c21e045b8416583ea1d5c2fb85452e5e02d43ef816115ee374c6eb85ab08921f7c22d8201133e591c8678aef15e60abc19e816508de1fe421045f782c204bc2fb475782c21d5c0fa8be68eaf154409781610bd6186ca9f8113083e197e2d582a68c3707d45d645eb83ea0584322441f8bd6184c20f4615908e2e822fbc1f504022bc21aec3cb067a0d722f8c779079621521e3c449043a0f1a2ccc75708d25cb22a5c6d51a610f1e1e396a68a8b07d40b089a886ab0d540d6441d82c22e321e2c6150a890856064844a83fb230c14441618b6205820fbc5b911f105860fe8215083a05846a48c731a4e243c653416183ee07f410a841d09be54fc089955b02c20a9c30992a3012e025426d8d27194e33bc1e2854d067a11bc3cb83cb0c4e49a4a5888ba878b31cc6538cef078a342a20ec41d042a02540fe8d491a6617bc30a85478a8e0a2220ec1fd03ee54fc312820b1a165cbc4ee438d8a9a2bb210ac1fd03ee0b2c09781091a9231cc699949b1a4d0426165847f036e1eeca9f860f042a119c08f93f105721104a28838d02110b2eb6c82cb02ae254c10b42cb88fe1b7c0ef811f0bbe175443641fd83ee07f410582cb1b0e05843208cfd18ce325426f890f1a2d0b2e10581fd03ee0a9c309841d012a152c16545778c2634c467b854d02ca53cca8a42cb8bd626e42f88627126222ec45e88c11a2e32046988d3d257620bc4058449055e0c6c04e80c1126a0b2c0808d57043608740388c47080259122a5c1f703fa082c153953f0226107404a86130bd626e420fc54b0c4d10762af86130bd604bc4dc8627117622f441788a10aee16644988d17190234c469e84592a76112404e84f3188e0ca410e82cb083a107c30d4599825e31746688ccd0a02338a2bbc47f036e1eeca9f860f2ace4a8c10a84670226047c9f8857705721dc42208d971236247408441fd8bd607dc097860d041616642c58d872ab2557c0fe8a5318ce34142118ce70ef211242a39243067a0f2c31381131119166610581f70c1a17ac09782a7125e157c3c180950f1a17dc93581130b3234f444085470cbd1e360978783012a17aca9f81130f1a22f431385510a8e34ecb978d048f1b2284440478392ee206466185f79a2e1e0c68245f199461e0c65a454ba89622020bfc88902fd0f16157831908860f142fb88dd0fb2219c3b8882f2b1e246a0b2c77902c9084622d90ce83fb330c6c38cd8827b0fdc09e41f7934a08040fb89a71b0e2d820fbc1f704222d1c0978613134e2d3c0fe878d0be107f6309812f0be2025405a858b0f3e1dac49581fd0fbe40ea0fbc211016a189432081f7128601dc4c487c912e2591cb7641f78c82) (ReplayFast.packedGroup 6 0x1243078a2f0ee2559c95180a1042e54fc08f896d0226110c1a6847d111e05641e08253067601d64ca864e809301343e84027812a009c0268d55009a01243ff953f08ce183c9f6817f08f21f7c934819b0921012630787f50241009e026809503a20d342c581bd03060bfcaa9920d0c461fb4233953f2546559c2ef967901aa06540cc81030f3e07c41069151103620140d48983014601240ae868324d23f5c0338027230a09ac03a41a9a546119c30781b51245065602682ff0c460354b3c9567254654fc3f692490142157434181030f3e07c47eb80fb244502560d48195012a16c423689db07ba18d45ed41a983e606561588239032a528c0d4912685632f042d882b11442325404a87c1069a27443c480bd29bd0ac69648d0b012a08e42fa855f0c06118c9218113249218640d98cfd0b9213cc682423982fe0134287834d04720252144c04d017e02f464f42398f82162ca91878902061e7c0f891d701ce03cc07c908b20720ac47ed41f1809a592a0cac095032a07c411c8b930a1e528c1038b98847307c40ca8239012a528c089850f0b3a329a11cc1f1032a025464982890472312419782cd12022fe44268471190e0fe416885af191d0b46197890910661b543bb87c1069a15b42ce87890226466c84d83530f390a269648289191d07c60ca81f105a2528c089850f012a16745ed42d183e2065404a8bbd05a22dfc2db8bb685a3180c23192c92486081c5dc41f1832a07c4287809505b2025416894a30226521c04b850f0b3a31cc15787772c410b4628782d105b3351c10394a285a34924a5181130b3a143c1e28d2683e302f40ca809505a208e40f842d1a5920a2468542b180ba4e82144c60308c6490c103c1130b39065602680950f82188a04ac195040e0252118c04d1961065604a819503e62fa20cac231032a02540fe87dd29b65424951950b012e1b340f98bcb17a62e345ed84f30a860bccaa44231812a0134105c1f317c506560ca8be903e602520cac095032a081e0f98ba0832b02540f9953f02265424190846b08862f6c5f382d90ef221944358599106e4aec4748bd30c2e1c440608549032a249439f82fb090a1d04158853b0d4e195c36e805b0b8651ba100c04d17fe3134645832906b507f63ee88e083eb06a48ce4095812a07d40fe804d0b6635520fec60d24d6047cb6c81fd0fc2014c47e849483fb01342878d430206018a0facd17009a02542338d13290a4924051898d14422f0464a80bd03e3345406980d512ae41ba0c0ccf102cb02f40ea4161809a34e2097c04d05fd025602680950c2e034c0b084590a1e05940978d5517d234c46a489e30fc606cc27985f30abe382c867885d064633da097c50f01a6185c5f48cb51a62355c6a489e301aa06cc477812e82cb1164069834d0b164a8ca9f9567023e07c43ef9517106a433c118963f0302278c82b904903ea053c0b241f598c2087460b41f181a6278c0f887e12a7e125483a81a5298907c602680d50aba354c83e8cb082c3345c06992a32a12025c0b0817f0fba542c3668bc11a1633f44f1855f0be6150c705898a82ff0134689416181a6185c5e08c951a1633f468a89e301aa06cc4ab812f8abe17cc27989251c0622d204ac095025e341469e84590b164a8c3ef84df2e2258fc867818113c62f4c676814f209104be09788351a7904be6818121809a536c6894095812a3414090850f1a65048669e850f069a54fc0898499009a354c6968cb118fa17cc22482af05a220c44518880812b02549648d32812b34140818bd30be233b2031c04d19e617c45f1404d8416080403193b500c601340b08095040e07c4924812f157204842a2890d02fd07c60fa828903e207f41888ab883e307c4097845908ee06d41598a051d824d5c4004289905e24342f7841d0511093e035869c83fb04bc54b8ab30a022ad20fac7c10ded07c60fa8a7682c302540268063040e04842a2890d02c205fe2f7854715b905860fa81f0812b4e1c031c04d049e05fc04a88130f82058403180770c2617bc0fe8b2a812b093c0b0804d02fe16f423c84570f82018c03b8095277612343cf876b104e03fc07d81ab1f6905fe127804d0f82058403180772592260492482fd02fe02541b081130b3a0e342f787c102c2018c32243c5882634ca1b0c6ff2e890bf60b09249009a07d417e854d17950bf60fa816124922f2c0fa816125922f6c0b087c100c6105403b424f809a2d140b0824f132e07d45e0424f82c2492496487c100c601dc0fa8bc11a1633f404a854d108908ae27e87c283ef1f7c344836082ff265c0b0404d840e07d4026817f134e2dac5388b010fbe20620bfc1f5040e05fc68b8aeb17d20584127850f132e15146a480950aee0a9a0bfc17f106a058456c8a8282ff54fc0898acf02c24b24189824f00c6342c66185bf083e0a9a026c1f5040e18940268d1716d6355c5758be9108e1544127850f0a8a32d406a89bb1a6235242ae8d3d125e0a9c47789350abe3c442798f0d116901360fa8207009a269c3808a7111ca2c040b0893d161a0cd4354817f0dfa0ba43b88b5503ee2cdc3e388f711f223a444b8741078a1c444fc8b1d056612b20fbcd8716c2184c0b0893d161a15bcaad8b1d012a02ec38881f712e905fe4d3820714e207d45808d8716c2184c0b0893d161a08ac5a786271176)) (q (ReplayFast.packedGroup 6 0xb6c51a808904925a3449b40b1946a02241598327082e0b8c01f80b0882f1b34377802310910c9eb528a3504920acc04489192d324db4b468327044e098433482a4882b0accb5a92868827187c8858ea108610ffe334826087b31ef43df8020878b19b49ac428f85665a7475a87a302660a3c186438d809a2ccc0ff8ce486c31bd4b47435386320d3e04a832e867701341a7432f809a2d940ff8d12832b06541604323809a2c6a18cc93d0623025417fc2f303ce06a217ec6031db90bee03492ec85e701345b242d993a207cc168c2d1174a1dd45d542d18eee2822160cfb301c241c2158c60d0e9a007441e81cc84a7013463188fb1a2108ae0269434841701344294207809a53ea0fac9ff01d603f47ae41cf839e30e43bb8c0a839f1dd43bc8c0e8397013431141b381fe039c83f419581f2039c7b1412da0ca03a48c941298e8a27da084c01f0b520a9a04ac01f0cbd009e0268108803f009c22f801f07fe009caa1801f0b1604a4096809527c254b423f92650366172c92c93cd03e21e7c0aac7e91fba03e48ed4095809a04b409480272a860d3400f809527c23c3c0d9819503e6094c67d8c6302aa1dd44538df0832b01345dd819517ad06ce2f583d8825b04a4013954308be007c2c582b3132e2154a9680a103e21e7c3f491db01ce03e484792511fb904a618980268207187c46d4063865a04b2013c5b30472013400f858b004e1164287953b0206018cb2395230f121e7c0f881650252564c0c0821d22a504a60268027003e018cb23850f08ee1e24a91858b020611643cf81f123ae08eca9d812912f226620cdc04d1aa905960268c4480c70594081801f004e11dc287819b0596018a0d4c04d17c5018e02680631a85066e02682ff241a1f940d4953e82cb040c00f802708b254ec23b81b5056604a4a6789eb241a110415987e50e0e54fa081c103004d04b6226848702ca198a013c04d004e04b49fc87c10b161fa43cf81f123e610148ed80f901063f720b2c5bb058104b60138777003e04b40b280d7059605fc01387c103660cb40cd83dd0596035c0d9804d065a11340f9871d0b622f5c31a94bd082e4a6a0d9c04d03e62e1a0b2c0270eee01340bf802702ca06041ee8d2d065a1b6404e89ad2965066e23d824907f21fa48ec95410fb21da435987868303013463e4165809a007c23d812d02fe009c0da84630566265c4b4960902ca0f740c085f91a59060633183332bdd0596b52824907f22784099412d804e01343e0868a82571fbc097410990f20bfa013c04d003e082c4cb81091aa9007e013801f2a86321400f80270256143c1b3954302062eb466b8165197504ae00f9543004e0604a5b81b30256072c096819a8397335c4a58cba836704ac013801f03020c84aa18ce30b16007ca5b80270f3e550ca9f8cbb0f2e0f440fa412b803e009c0954181803e009c095801f004e550c0f98bac8257550c661411fa66215d204ac04d17c207cc0e7401f809a009c00f81eb062654b49328f0f195e172c6528095173a231c645894b1fbe324204ac04d062632bc7878ca50eea1ee493285e927c2325ca968097036618640f98c910206322c0ea86070b2203a4454850924a608aa00fc027003e025423c928d047102562c58027003e02543cf81f1023e1f043f4817f0642476a08fc04d004e08e41898d54812b013446385cb24ca337200fc04d004e0ac408f850f1a86013401382b1023e143c0c0952d07fa4f8409580950b161e7c0f8801f145255a40d6812101065bbcad58206803f01341fe812b0b161e7c0f8928d085a007cb7781cb1762081e3b18b748397013405e81d519e50606026820719a5047e04a81cb032a047a04ac04d012a081c189818117c10ac6081820b809a082c0bf4239809a33720e5c04d0395025602680950a1e334c1898d40812b073c04a804d03e60c4c5f041cb8472117c12981f303962f5a129c04d1a0d08e60268095197d081e0268cb902ca2ea20e7c04d1a220c4c65f4195809a07cc5d89481039d047e0268bbb02ca339204ac04d2bed009e1038027023e02540cd812d194d009e1038239012a009c08f94b70336044c09681948473025408f8367040e066c0968d0a840f025408f8027040e066a106d24503be108c9f6419b8c06187c84d898524850656190844d0eee1664677411f809a047c6584159809a33ca090c04d19d2243c62f411f804e1f0404a858b023e12043f4832102421e7c0f891da8243013419084810f821fa422687b9069a556c09081cb025a4b24aa58425012e4e8c42c888f00ba27141e183f90c9e58dc4338ebf215a576c18c8bf28243013419084810f821fa41a695ec823f013401387c1012a0d342c5817f0a1e1e24a9181030f3e07c441d91d714be01d607c8fda804f009c65a8095023e0d9ca5b8027069a54fca848075022632542218ca7196632343bc83370b31047e0268027196101d6301861f036a542495195670fba536c3238d972602542a013c5b3009a009c6aa804d012a5424240804908860d342c5811f00ea07c49fc864f10d21fe402694cd1a8501d6a9f81132546542423387bb08860d340da847d02be556cadc806709be1bc438689050ee255749a193f708820ef419d83c300e9047e026953f02265424307848100920c84221834d0b1628bc3b8955d0b324fdc679804d0902) (q (ReplayFast.packedGroup 6 0x49e07882a7003e056c01e81271e1e049436f92e105e1049e153801f02b600f4b668367024e16d20adc0f1054e007c93586610c1a120a03ac1f10f3e01d2093c0f1054e007c23c8459024e0e1c36f849102f901d62f8878900ea475a078c2a7003e0d9c22c80f124d2056c0c682a7003e2b64078926908f2077c2e592ad011219841b380d11272019c107884105b620ea17acfb50316437a16dc03d046208e40cd816505b61ddc18f8cad2cc227d216dd2fb0472066c5008164831b0d9c113836705b649240c08367054e007c078926908f2077c16d924905ea186429d85cb255a02240688067041e24e406a823102c208e42db819b033206341fa856102c90bd60789269054e007c1b3845902b7056c2da42db81e249a423c81df0b964ab40448661007a11649f682db02e20acc1c442db86ce11e40ef845924d2172c9f692ad10720b6a0b7cfcb031643ca078c2a7003e11e422c81b502de03c4af885cb0bb24ab4935803d0432022c220839d091903c6153801f02de0d9c07885b4858f071c0e69401058d005623c92e1002a0d9c41d82b10e9e4b8444d940100d62074006879f06ce08c40b082f5018203e47b242b18fca035430c953f1116559c951855d020e0ac4aab92cb2492145c2e2806b0f3e3f5448d90872406483c8c291d3281219e48a84491903a0d9c0f885cb255a002c3cf869708b24d6c035869d08f20d9c2048a4b06161d3c36381cb0e360664ba142f1842e0d9c17843ff8aae072a178c2f10b690f760508479002b0054935438988f211640da83892be2077c086800d08821744935438988f211642e585d90e4a49aa16dc0ad025e028423c80a70a721f2400f8459036a25b4adf85cb0bb249ac2ae82db07ba0acc0658389100e1b7a1eec4790a72035430c8683236e03e47e542db9a3a0ffc2a182da871b4924982434788ae561a0f5c0d50d75031e14f856f018e07aa164c4910a7504860bf82c90b9217bc2f683d103e60e341a983130aea007c9f085af054e048432085bc859305fc24883c3069e177c05b83dd0a9a0cfc9ba930529ca0b2203ec47b0492057cb5d966f102e0d1c064951b00fa04ca248c3e902fd11b623681ff083d11be4f389e90e661cec915439589220e542374625852a43ea311c91b08ce1b0c951404d809a5a5230cc04d2cf1185e02687428c270134b0340b7809a02da303c04d110d17ce02694648be30134a9145ef809a4fe22f6c04d2a1917ae0268a8e8bd3013496b45df809a531a2e4c04d2a05170e0268b9c8b7f01345b145bd809a322a2ddc04d166516e60268ce88b5f013467845a9809a2b7a2cec04d1a8116660268d428b2301346a5457d809a2bea2bbc04d178915d60268bb08adf01345d44565809a2b222afc04d19f5154e0268c568aa30134663454d809a2ada2a3c04d19a515160268cda8a7f013455f453b809a2b9a284c04d14d514060268ae489fb013462f44f3809a31ea26dc04d170d12e60268c6e893701346354499809a318a248c04d181912160268bf288e301345ba446f809a3052236c04d183911ae0268c4288bb0134589444d809a2d2a221c04d164d10b60268b56883f01345844417809a30a220ac04d0aa50ffe0268d3687e301345a8439f809a30c216ec04d192d0b6e0268d2a856f01345e6429f809a333a122c04d17c1089e0268d5282e70134696406d80da017c278416d8c6213c20b3c16704fe0a146bc41679b1a09f475740558e6e0d5a007c0552d4a003c20a846308ae05b41ff81d3053a11ec124842507724eac89781730b4e059c122416d80aa5a94007841508c6115c51a816d044e238c982829f03df032402b416d80aa5a9400796bf03a502c65a081ef15f9003e02a972b05665a9451a824908f635ac058813307b20d1c4b482b708ae003c16e8745054a0a8c1fc816d01924c14040805682db11ec02a972b05665a94058813312d2003c16e874508ae35ac1ec8347056e092415183f926e1003e23d80552e560accb5280b1026625a422b8d6b07b20d1c15b927b146a09240e9816d001e005c06486b7073e0fe414d822107e21e64a2e82db0ebe13c43f485ad28890fc61a388ad07e205e43c4856487e30d1c45687f30afa05e21cfca352d4a0154058813308f60d1c0b6800f002e03241248a1b275644f40bc4327960207fc5e0416d80aa074c11396a5016204cc1a38a3504920c9c0b693aa864f01540e9822708f65cac15996a5016204cc4b484571ad60f641a382b707f20a6c80982db00ae4c1216dc55b05c905b610c927e81631bbcb5c4055946a022405881b508c6015420b87a31091015605889bf146a02240b6821900a905b6058884102da26fc04a8a352d4a092423d829f02e244bc4bd429f809a02dc0c3c205272505b623d8249016226fc51a808902da0fc423180952d4a12e4b3f955f0fce061c14f96bf1d690a7e02680b1137e28d4044816d08c60acc0da804f26ce01a44f6839f0b4218743454187809a02c4231967f08f609244df8a35011205b41f88095016e0acc0da96a507fe24441718441053e0a741a281870282168c34540b1946a5a94058845708ba0b6c124841d054a0a84193841f07f2013410280b6883f1a94385841f16862d0459c8b210bf21b4c2a7849b10dd107e095936d007a0fe43f385ad0f1627443c490c4883b0224b4643278162) (ReplayFast.packedGroup 6 0x2a8212ec47f03be1b7c2ea96e88417082c05f839f053e087425c423b8b8e33820fbc2050a75050e9c180b6813b027429d819b044e157c2be823b03ee089c0cd855f0afa08ec04a81430bd226f43d489192d3200fc9b6896508fe0b920a1c55f012a11b42af8227033615f424d85f304760254379814303a626f416d804704ba10148cb918f0a0e0b720a1c5f30de6119448c969902861ea4171825b056a5a342028382828717cc3798047007e0b54a1b84ad02861014851918f233615cc2cc42db880a400211dc34f093608ec0638b1508b61f7c99781e709b508ee24d80c7089202d43ef845b2dc608ec1948ff3265e0d7a11dc49b069e031c20f845b0fbe4cbc16d40c78fbe08ec0638494893315bc24c449b8626126c3ef953708f20bfa2bec227056e066a2bbc1f10c4256122b7c1ff16290ade04a972f065d0a2614485c301820ada2afc2270336157c04a951705c9157e2b7819a889b157c0ff844c8adf0d3c22d928e89370c4c197422b8b7e079c122409d813a4e0a049c0930881081e1158206889324ac2dc849a813b089c327819b03da0274113433d89b6005458a42f58ade0054221409d85ea060c32a845b294e5cbc0fc932f09b615f42b785750aee170c157831b013a1124a858d972a7e0cf41e486cd0ee2044ca8342f583f20bd232ac8352d124df217ac2f5105615f2327c7df033515e60488578886b10d4b0c4645aae610fa31aca572701189e1278d4e870f0e1c396872b237518665ae81191655184e52c8bde8bdf0b440f287770bdb1de45ad45dfa126062c7b645db8af204fa2e7c63b2eb517269d7911a8b8f1ddc3bc8d448b8b470c39791d085770f6415d45bd8e7a1454138870e860746fc39591c084f733845bb821d171109be13d95db04ce09ba061c303018516ee23d867e8b73027404c844c8b5f1e2c3ab8b208ac31e242a591e887bb338408a83dc8a9708144e84547822e151a29cc5bb03f214fa13dc27b22d114b6787930485bb157c16e94830b71148e39380488a2f2b6c4d88aa689bf137c7b0905f04d6414a26fc4df1eb209b47ab44df850a22c2248c49122ea09ac89b4491850a09e488444718d8a14a222ec0032e323f1c7cd4429885234521f4c3e9139d10ee1c0833f081507ee1e693c5156102c605881fb03ca2ef2214c957192910462e7927087bb338408c8b58862b11ec18a43c78fc208221cac71119d90e263c18d0e870f474c39c922286f30ea43fd4367a93a1044478435f8416079c22e821d08850ce610e823885eb005417942f183da06a216dc1e708e10b1e2bb81e708990ac6936914e853318dcb0a41c7a5a225820bbca2502ee1b5c2a54177947e34ba09dca3917021b545e440db94922f1a02ac0db087606ec0dc81c700aa3ccc00e805d00ca008c3668429036a5c7417182250276383c0bb424f829605345d94177838e015479981b9036a06ec00e971d00ce01a40328176840315643af417780461b3421d842905c611dc18687d529ee0a7401186cd085206d42ed85e1036e4df46cd820114da4a5c94985a100ee4e0479287371d7501562148477091a008c36681c7087610a414c8a0b2e560b8c51b8cad06720194033805506e20ce401186cd036a06dc0bb851709c6093c3af87e326f9093e1278023036a06dc707835f14da1cd4465424f836a06dc7568e8b1b163914138835e82ef008c36685e50ba6148c2aa824e80ab5cac05580230d9a10ec21482e3037206d42f082eb2cce011c11b813b02ee235c32a8055047e289a02ac0231c26385c71280551acd0a660dd81b7019e06d4b8e80da84ef07b45bd424f836a06dc9be41779b4605dc002833884031f8ca5341d9887610a401186cd2b11071e2148477091a10041fe81b90376112c05d8f33003a019c0bb840107ee0ff41e18429036e11dc2d585b30352124c1ca87c882ef368cb308d5f1b1635cc1398d7682b710e40278378818f5cbc3ef818d018e09dc20440c788b2183c3ef92b70d9a5cbc0cc801507ee4a8ca9f84df012e58fc08981a504b605940bb80c7040203840ad418d88b2183c2b894a3290a00f4b8888fc82b70c7c7c28f5b017a082a00ac367031a116423c80150c42077c4e181cd0ba2071c6c383c7016e1a14adf86db0e52557c0ac819b0b32071411c924f02b656ec0b28073140a245cad082308393429c0c88fae831b00541b383c70e5205ce0b9818102c2526c0cd415b836a0a64047941c824f1d4c2ae40f186e2072200ac47908b2124c0ad8479024e0a9c00f80f125c24c940ec85cb24d600540c6845927e20d9c0c082310636058406092ad0d063d6c07d906b03e2171c158415b802a049c07882a7003e11e41b3926903be172c95693a31272019c41d83c30a7608c40ac81810636053471b8e3b02b6493c11c81f10a59056e309816500e63dca00ac0f1054e007c23c8459002a226c053871503bd005623c8459091a0a9c00f9249016e049c078847906ce11640ad8015127207c43cf82f502b2053407c8f7e802b116423c80f102b6049c00a800b07b9005622c847901e2056c05082a7003e049c1b395f10b9649ac34196cd03e21e7c00a8696824f03c423c8459024e1f54159815b014e02841c486df12da05c4127418d81e20a9c00f847908b2226c45c926912e6077a093c0f108f2116441d812702b7073416385cb2b7d))))) (q (q (q (ReplayFast.packedGroup 6 0xb362ac8ae88273528c09c8ae10bea02dc9248a9f0652005454181990c061dd41668ae90fa619644b781d5054d0b3636a8932833302dc924845929460c8c56e8ac1153e15240cc8aeb0daa16dc556967f152653c416688e71572494c09c95ff15c10666560847506462b7405b854924922a7c22c87e12c9a0664a9e967d15722904001432395d22b0405b9249108211643f182092b2600543e980d30ab22a7c5498ab9043a4cfa09dc31b20d5036e09d80da858f08ac1fe9126845708ac129c08b003e16ac03b422b84561264045822b06761134129949b03fe0fc2115c08b07fa0604af482c70646243c115430388de27a418189e90e5e1cd48e442df82c62b2a0fac2df0e0504b60fa812c862303ac7aa409b81360c421f4c333066a0c7c649417980be567c88c817887cf47b48f1873323290d5e23a8408860b1a8450a42cb860a0b2c8c943058e761cc48f341c983920c143958fab03224292182cfb1032242a2165c72f23310b26300808a858b1b3ca2e830a856f0cc419a848485531054303889d00021302148c1830b5d0a3e08a811718a9085e85881911f8105763ba89d681571e2411f81cf216101fe1f4919c80d301a49d2801526f201a6026855708fe404c9b2807f0192085c0ef85cb0bae1394292404d8aae013437886f500d202ac0ae861f0fd207c43cf9229274a0b2c07d80e91fba216c847415d815601a402685130a421bd437686f10aae1c9c23f81b702ba012c1ec85e70ac60a3c12e95850b690a3e23f828e82bb11fc0ae828f8b66067e92c81df09920ffc00589aa82bb1fa451140ab809a144c29081b70c4202ac35684c5058902ae37682a9009501a6026851f0dea1bc42ab84fb103e00541f980152e3a1c9c23f81f10f3e01a403a803510b602bc00b82b92ac6259418587c501060a5414882c923de46748ee933f0956478203ac79f03e2107a034c79f03e25c7436792ed061e216c20f404d8aae01d40ae86cf009a00540cf80690d3a5c72026c04d02ba01d42ab88b7033d01360ae80ab0e4e097420584070a5a01320aec0750c4211fc2cd81de8157190403a85570e4e0bac367879f02ba187c501809d03e2134426787c11faa02ac21a87e91fba463491a865706ad02ae393809d0f8202aa0aec0750aae067c008800502ba17720cfd2ed2b9e4b0a081c7892d3d01d6182828f0aae11fc03a819f0206262415b910b0f3e28dc232841e820711fc00a87d502050ade393825d813a1f041f3419f80ea0c14147855708fe102c2048015087a040e1ff820280eb01d4182828f0aae0b2c081879f03e20adc05584350fd21014914843d04ba03ec07493ad033e3d9221ac2cb08fe01e420f819f040502ae0f8879f0aae0f9cb1685b10f1217c491380ff23ad01d6182855708fe02a401a80ab0406226c0d185b10b660adc03a962d07cf04841f3430588fe556449080a90b4e4de2162c2c50aae284449042c5806a2482147c5570d6e0a3c509892085530f64b69428f8aae0a3c16288eb0aae0a3c16285ff1502187c39386b70ebe1d6415487c90f3e0bac06580c906120c1444182a3009e10d40ba844308cb0e24102938088873f548ce91ef22da195cba391e0886b11fc21e879108690b1639386b70eb20aa43cf82eb059207c48f5919d23c247bc7ea80eb0cae41e4ba3830922d90aa63cf8083055216cc18481f10d2d0a3e2ab86b70ebe0a3c02684010b660adc3f4404d8aae1adc3ac87190e2e1d7c0268407087a0b14b7c861f033a10d623f83ff03c60c2442d941105490ffe970889b015d01363cf881f002a5cbc1fd8a3303e204fc2f8804d21850a3e2ab86b70ebe1c9c23f92830962175c27b84f10b5a01ec040809d003a1f043f480152be2122c147885a87e7361c9bc42c985920054b16853907960f5c2a643e9a03203dc8f543e783e2210a1eac3e907d60f9c1ea8aba87d30fa4af243d388c21f743eb407d87f201f2045c7c10626022c04e872707a601241f0c01526f10f4e1898367835208660f6853a81170c4c045924d26e9022e19f831308c21eec0458a2d043233fc3be924d260908660db87bb0116203c2308f1d06260fbc982860f2a7e0124b7d8b3e811711f40db833f06261eec04583ef260a54fc1ba862281170c4c045956726f1022e3dd84611e3a11f4189836724b2076c2e58219011607349bc4367adae1d52189c4610f760c4c1b383f308fa3c74aad815f011e5b5c21a80d086cf0c4caf487c10a460272189c31305fd0c8eb168322844b0894b8942018dea08021afc48100910c6686290c70f4e42fa188c92b16450b6e1e98cb6809b0134284854d023616a2026c04d0a8e110a160c3d70eea0d9c3d841b383660b0211ec1b700d6100424595f1073a4b4a0acc46b07c21512093c4572cce4c44334864480f30c640b2845727760c4418c835f024e01e403f815908f2115c2468c4127de06942ea92692746192c302415980fe11e404a831906be0b6c22b82b30faa272406489eb18825a34506823d05c6011c50141278622361c23c809506320d7c16d815905661f544e489130aee107c11e812713a908f6b5683fe82b305641888319122e361c23c823108ae0c7c11e848d122607c48b3441f883e03e407d91ba883f3ed407f8fce86bf0254af482fe869f03040b042dd867e11d42ca42db812a5a2417f42b588aa) (ReplayFast.packedGroup 6 0x81c2f4840326ea03e407f847f02e23624ac04005834e090c10385e9000a57cc8094005856617ac003800510be076c40682e108c64c12121c5a7034e102c121425d84ba0ccc19a8aca848703fc4c481a707aa090a12ecac7152108561ea821484871e7c8f58a7b06661e0a110ca89063e2a9210ac0f901fe3eea0edcf49045a100a0e8c1fb03a2304c1e48c0683a34f1416d405180a20cdc1998b76835b0c447bc405180a22ef20d3c5b30b56007c03e82fe803f007c15341a3a7c208aa0abcb05063e2c5a0aac2b9056602ba03ec5b300f904f64ef843c80fb01f409e8231064201e40bf413d80fa060418d823080fb074403e85b3044e0cc402480791b0e57a419e82b70442154ca9d842508b65aec27984fd0f2e1ddc1e5951c824308ec19b89d0820b1e5c67a40cd819a0ccc19a832918c903360668331066e2fba066c9b7183d01f607c80e701e619042d9807d03461c9c0af809d0f8201dc00f815700f2097203ec5b301fe03cc07c847f03b601f43208727013a1f0403b801f00d207c43cf80cd016a107403c8154819b3d44275902a80fb16cc07980f9019a01f42d9812102fd033623f81db0192032c3208079251a591c1fb813d277650942e783a504ae1e6c0d381ad019a04142f88f4e834f069c3b6844a82af055c0af806903e21e7c05a8f51042a3f8a110c9890f92527c4d04121866607fc04a8b0c80a30cd45b740018902446c00084eb09a613747c29117222a014432d8029005a04840c185b3282a200c95a932709f6196c34083bf11aa0882090c481223600042758f8509ba4454269911700a200b409080290cb6505405b880309f64d52090c00109d604847c2422190461aaa090c0ed01c206440c58ff308a24132018c555016d00b6892800109d63e14039848122360a3488988a504ca134c88b86310d52089c2ab80b70b56068c3e490c901c2163c82693fd2245000600084988007034c06880652e7d000601680310b66000c240911b09ca136499f9115222e017432d8681024208848a286ab1fe6233c4668a3701124ad43908295220a00049eb4221824200c42d3933f00ba136488b84e5222a00b42d980030902446c28a8e550e4e0f9439a9125223a18ac317824301020a543e49105076a3fcc044801d1dc2448c2c790c9021e179c2898220876b4154438857f0e4213548914243800628dc9e88ff3220a41542bf931b09150486018933f0b66000c1328a3701ea3fca016c0310b66000c240911b0932139426c933f222a445c0168265013e28dc9e88ff3275e447c2818308805b120488d849909b2445c34084e5222a00c499f91130b66000c0908a371fe600b48a283b507ca1eb497541218902446c24c84e5222a196c26c91170062169c889800305461eac3d69123224237a495090c90b3e447a018c031222e136424c4031893644540018481097613c4018933f048603d47f98035146e06ac0d39113024201e49e692ff27590c2629882a884870174240911b0d02196c1328083010212a418488cf119a4ad439090551fe6022400e8001206a447c41c886105d6090c8824001a0aa3fcc000805900b64c5c864910509f6002c14a80b72132064c889430984ca120488d86810cb61aac1f2854926a6016402d90c9220a0a54184911328ce4d12254c6810cb621fc44292b511aa1aac2a785b50ada12a2018c49b090212ec27891150006446c2c584ab04ca01ec0408e65095a21fc95a90551fe6022400e9303006112b634084c3097a00042a185492e0100c62b3848122361a0425d865b10fe221495a88d50d561c9c1f287350a9e04bc88e9317006242640838ee10b4112ae24d8481097613c488a8003095603a482644ab8b56162c240911b0d0228dc7f9905524be21c402d9323220a12f49e88531223d126e27284999f0a03ec001448b8cd64482240c46f09de3e12237c0fb09d2000a228d09900164322210c117023d0f7e228821d07be04643bd87fd084111b691a92290e5e48f215ec2bd268614a2232c1f92615047e08f94ac889b36bc44c92a509e1110e0f382d083e707cc0f38b44887b10f41f4832517f110f61f48c1e862745c48d18267226104ae189812a886b01e40c0442d89020cba1f3c85b201d0b2e16583e6858b4b641624413802a06a21f2d1390b910b761f782dc826f04dc20942918522298a112c3fb04490f6e0c18a4283df07bc47543c58d2a0f121e9c3d30115056e215815a85930b24b8b43cf88f6291209ec47b02790f361f283db079e30120fdc3cd03f62a22202c603213600dc54643f38bea17ec21643f1a49202da1add193232e1cd48ca433ba56e25242b543238f922624a9c807683ab0acc22b8477088106660dc85ff0bce187c99c414f840a10a209dc6c90bcd02f605e8a0716d902f605e80bf17f504e60cc80b7002a180c541813915d21f4c32c896f054e16b409d41398272152456e413b83aa2b8209cc199070a005454180b724922a7c30181390fc207f4a9e950115d20a9c0bd8331029e435a09cc0b70aaa02dc9248a9f15d604e4549813b15d21b54a43833108a200541919597236a2ae43bb92c723710c8e1988a83012e2ab44ae882d106e1dcc56e413b816e492454f80150fa61564069896f02762ab209cc0b724922a7ca438199012e528c089845904ca0ca409c8ab92b260d6c10e86d50006)) (q (ReplayFast.packedGroup 6 0xce40b2417f82fe02540fb4143802a4924121814282ff00540bf424384ea09749248095016e01cc3b784630c06490c00a80950c3e090c46c840b07aa3e9213ac015012a492405b820518450976231801511b20012121ca37093a07720fac67303e908f61f18b20845717fc0018091011214aa110d36725b614aa10ecf75030a3da210dc7771259085621d840c842325f4661420b8bda2ca2049c0930bcd081e321863704ea0cea0ffc291027e27448584105820a353a0f5d6412dd504565ad8115033b335408b8b2882e70a3c58a4171812a0d9a0a3c45b091902ee04c80ba824716f425f84a4823f05ec97084790c3e4c92080d7032851032e159847b101e21ca064c4770566115c962843f1ab2015442f928705c20bb454a40c181962a7c064808f159e03045758447028e2a0c031847d0a76187c05b81ff03be557cadf8a7102d22b8c4aa874d1572498c08985f7023e1b3436a8ae1059a12da065c08f159e05cc05b40c980c614ec0a38a83011e2b3c05b8337065a00241908ae9153e2ab41b081ee8183023c56781471506018c23e853b0f4a4e32031c53b016e040457481471506030409180cb019211fc0478acf158211a430f81ff03be29c4026888b249206741e886c115d62a7c55c815d00c504060a38a830182048c23f808f159e2b04234853b0c3e02dc0ff81df14e2222c924819d15d6040454f41239582023c5678aad064211a429d80b702460f440b881fd271905c629d808f159e2bac223848710ce494c41085ad15c1048e574853b016e15540478acf155a0c8456e8ac501aa15248db40c182e2048c29d81471506187c0478acf016e17fc4758633155a2b742ac832101822ba406a8ac520dd048e0478acf016e048c54f8173a4924e32091c53b02e61f74575808f159e0cb4222853b028e2a0c30f80b70bfe23ac922925903c22ab423e932b10ce07fc9298a71104220fc45c80a315c22b740918f0f01821bac3cf840720f105ce0478acf065a051c541853b15d22b744758aad158a07aa0b8c53b028e2a0c30f808f159e496423e83d11581051e047854082030c5c55c408f8a7604e453893950a76169c04740bb855e0c74459408f8a7602dc40f8ae9011e05cc0808a9f01760cc40b841018a762454575813914e2023c0b9914f121223a405b881f15d22b742a484790c3e56fcb9f81b70faa0e740ea94d313e22a4c2aa85ad2d9e493c0ae8f14817714ec48a8aeb027229c48a789091066202c480884d016e207c5748dc315ba1524b9f8147017611e454f829901320cc445992d102020b3c15882ad0832106c038828504361a9454982ab129e0c341e18391158105c629d813914e2245457580b7103e2ba46e1808f15ba15240b982b10d4a114c2fd92570e16453c4848833101602ec23c861f2b7e5cfc0db8171153e02644598101059e0ab4038828504362a4c1558eb3061a08f48e741738a76245457580b7103e2ba423c861f2b7e5cfc0db86cd0daa2a7c0b8c7d512220e740ea408f8a7602dc40f8ae9027229c448a8aeb08a617ec23c861f2b7e370c556832515ba2b14aa680d10a9216dc92b808f153e1b3422b82e682c3108ca1340c78656031a0acc171010701e405a802502b2020c8094159865e05840b88727013a11d40d3807907ee4a3405a8449200205640b1c7df0421058601287c102e2069c03c822b016a11248028161201a52640b18079089202d410389450869058e14f85430aa1058603c87c1045616c42f840c7843a0002012c173004a058c2ad8557042a090c03c8161002a1164ac9850f018e00042f88789041641c4069885f26b64e7c0d588fe82c301e439380b508920584110809d08ea0fdc58581592001088603c8449016a10d4a4d8551082e25143bb94992019085610a9379042a02dc0f68412842b01e416341738ab6155c0a1855b02fe156c21640258ab61c9c2ab8215004a097414681730f82027498282e5010644f41fc82212ab50a36115930482e708542ad855702e509762ad8557004a050e04a8142804b0974420825d07ea085435b826502c6156c2ab8727016a11248039001051a1d3c3a9900b201219f432b87ad0d56403446a84eb09a60efc1558f47200650240128fe6851b59ac12ec2150aae156c393809d0f8205ca10ac55b042a155c03c8243816e07b41f081a8842b156c2ab8215028508860af88391d860d5210ac55b06a5081e242846b082e526c1cf41638aae156c0d380b702c60bc20edc1f9016d058e0b180150aae156c0d38171a72e02da0b1c55b0aae069c0a1415782ae3ed40758fce82af038c07291ba81e70b7c0b18331153102ae07f90b880fb11ec15995e080a30144196833317ed0146611832918cd004e09f80aa801301f400280090bd22fac4af801302ae07e4110400980fa00140048207260a161c0244009800a03fc07980f900fa22dc0f7800900a202dc12e855902e21d347a5943b24c505c6567833303fe2972028c20503f22d1410281f900a2001407f807d12aa261c2ad85ad081a0f6c2b04051819a194c0ed4005834e00140b885550ab602dc066813d040a07e40f681db0ca601420edcb05066a2d020b8c1a7040e0e340a14005834e090c2f48207056600144e49374800b090c2f482070566069c002840302e257549824005834e001451b821482e3069c0028a370486) (q (ReplayFast.packedGroup 6 0xd4404a80a92d85003602484630c06003492140bb8ede0122007c70f05863632006c00f00920034053876e815316b402440a38b460122006c0950116103402484630c06073405081b5056611ec4b48095061a0c2c00683bd076e10e406585a302a1022e02484630566528c23b87d30faa4924479808b1082028cb51929504c23be417140a380921f4c231847711e64924159808b10822644a4380a701421f5404a81392946194c0da862504aa04746fe802f012f058ca5c408b8092194c92494a3022611dc47987d50786022c5f48bad179621445da408b809202540f68138810f1cbc8ea4079810e000403c8382810f202414381a080f309a41408f9480eb01847334069813e49f4ae44059a2b209ac7d3404980920094079808705e607e429d806900f201646c3807480d301a403cc08705fd01a602480f3010e056417981f90a7601e40d380591b0e01a4118808b012e03a40f8879f07ce41ca04bc1a701e601e4043900510b60d3c835408b83f214ec07995e900b201e40d38097037e03d42a984fd214a0f2c0d29192810f021c129808a810f03cc013808701461e2428782188147028c10c80f3002a009c28780a8814703cc00a8477014611649ad836701e601c401381a70a1e17c43c481ab1f65022e29d81ed010f104c0794049826e0304024808708ea142a043c0490396069c05d8087080206ac22d812f05e601e4045834d03ce06a46c3879f03e2107c142860b2a26059205dc049044e11e423b80d30512035430b906e81170d7c09b8239011604ac2b2408b826e030411c807903460bcc0f3815f0116089c05d818082bf0ff4af4962d0b85022e11c808b0335028e92780a2826f07b40d48049002a4e5a097c12f02be1fb2007d249001d01c600a8071026e007c1b3415f804e1f9209bc13700e2009c01281ca826f038407d80f920d604dc03880a282871aa410d413780e204dc0138459002a06f40af818d028611dc24683c3032a14fc28080b70a9a4bfc089861b0b4a16a20cac1ed0322169417a82450aea186c5ed418d88b20054a9d80d282bf0054acb80d2826f1164b3f814281bf529c35f407180e2042409c40718b4e037c0398183290e528c01e8071004e005403b813702be1e7c2d6841f14f60fec5198141267205fa0afc13701be0054013845900ee01cc03885ad0c621e7c249847701a6057c1fd8a3302ff06540b1c1ed05a1057e06980bd14f603e4839413781be005409b8631092904de0c1817b01f6062c0cb90e281bf01cc00a896707ea09da04ec1ad1ee9009e22c81370f82124c23a8027025e1c9c04e4027a54604dca858749002a1164249847701a611d424a95e3004e183c2b8953f281219bc0da8109027216149f2941f0b0659ccb62818d0ece4f6c06f85190c3a057c153816301a61a5c0f681050c6a185419890da804f04dca85860f08b215c43378015057e009c41a86fd0dce521ca518095016e1f3c3a581f50142125447995e308ea000c3a4815f81aa06d42c293e5283e215caae96730ece4b34314861d267e0a9c961815f02c713bc0b1817183da18520b1c16308da093c87f41638c6a44020afc0d50d2e07b431a861521d643bc82290d10e46436a0a1c01501a504ee9628f2b0d3904de3f0801502e102460488089257902a62f880a8826b2344b9f409987361e8204bc09701324abc179405981e6005417981f9018216c402c4083804a5a0a02cc08300b20122041c059002a0bcc0fc80c107ee11f4043405980b2557c2da405988fa5564041801f00b1020eaf480f280b30bcc0d8813507e6057c3e087b90e4e11f40798079118e0fdca128611092a1b3c3c485f107da240403b81a7010646bc86e84fb0b1a01644578025040646e43a8852f0c0e470a09ac0f3002a0bcc09a813709e601e40fc8500826f03cc00a82f302c65cbc0ed413581e60054179809901e6493400a82f308fa557c58585910b3a07042a241218b660302079c32f012a4e9206fc4670c1e1bc443b40a981a6069c14490708127024c09d40a3812a0d9c026c04d02fd0236800919301be4192026c095011a492430680150486013445c948511b2490c05184370152102c5f583d5026d02a62aa808c809b023412192490c3e183400a8423084e10ac0f0846708be56fc0ef813501521d340cf81c3115620e40b584a10a22100c16284f1009a0f54b2e85ad026e03cc0908216826f464c07d8fa4826b02342aa845f011a498c211861f03be041c09b846703c2109c12192490c1a191c2d38274811b0254046817e8167560c4b5825a811b097417e813512aa117ca428603036a050c10693ed0166120c885808d0866165a142c0250ab907461e681d084bb050c00a8051028605fc106828500ca097430193ed0386090c05b8015081a07da142c14302fe0834301861f03c220fc46c924327e258fcb88817d0b465b12106c6030c3e08320cfc6030c3e02a43a6850d1156041c0b5849f033d097612e8285002a05fc2aa840d016e0f6c8cf42858c6205fa09bd2ef0af604da12ec17f2136041ca4284270846187c301883f2546090c0a180150c8e170412e955f04ea02dc20683db1e9109d6293852509ea1604a468a1f09e109762d3817c8487090c02f849d1b8e426a121c61f248a077c02e84232b7507de0fb819703263da20fbcfa50322428a0b2c0010302) (ReplayFast.packedGroup 6 0x4840ff804d037a069435b842313365b140ef81d10086020415541ff8f1207e410281fe819f032c06781ef850a0482067c181081a1adc20381bd0846033c0ba81df074e069405482a526dd033e01290130302103435b8025019e1d640de8423084a06940f78407102237e41e093db02a107be0c0840d0d6e101c124823d037a06940b082a503de4ce40548140854b0204526423d83021034203802526e207bc0409012819f060420686b7080e033c0ba847d015256fc0ef83a702d204841428181034a0954b6280430549033e0678747015206042069371037a109c203894f034a00944f29364819f06042069371034a06f421392a3080e02a416c899b2d8a52ec067908d13de278a05ec09d00e603e405e904083ff08f40ff42b196c22dac5ae8e7b165503b607693511ea10a7e248829e83e705943ae40ed81ea03b47e7401f803e07ca157c13102ca092a156c2a30a86153c69d42a39a5e1524691429f871e3e2208bc11715e1010e083804300390a760ba896a852f081468b429587ba045436a8172833b11e40bd4115833a0d3408c811483cb0b442f781e5164a1dd4594408b852a115c23b80550566356404582972622599a14bc2b308ee58b49888a308117565c02a8477052a0acc6ac868f0d6a0f640ea933910be022c9b687d5053a53fc1a39296852b115c06992a90566217c14b82e1140a3794865843e844738e495582228417019c06741938416064a149c84f047d09de060827703f20134586429181aa44bc2dd419383263eea147c18b03224242105c191032e42ba0d3c1a7018105265348149166105760ae820a805700e40154149829a052457c419383263daa146c1a50af21b02144c191030a3df2143c23b07ba42e2142c205271509d62fa87c283e707cc1934269a0f603fc8364261a2c209ac7d741bb804606ec94240918b8a46e2024c091009104d609a8048845708ac024420d841a0122090c1210091047e08f80488007000c024425d8a36012209cc13900910956202804882f305e4024419983320122129c84b0091093e967804884030804024424d922a0122125d501009109164aa8048848710440244239878e0122118c2fd009107be0f7804882db05b402441fd83fa0122114c44f0091089e53080488437194c0244219930e0122101c81f009107ee326804883eb22ac02441f191b201220f5c7d300910786323804880af015c02441db8ca201220e8c4310091006e00d8048839b528c02441cbae7e0122029c0530091070e47980488383370c02441bf950201220ded485009106c6a438048835b442c02441aba48a01220d4d1270091069684d804883474ef402441a1a77e01220cfd3c10091066e95e8048832b1874024418d8c5601220c4c5fd009106062d9804882eb187c02441658fc601220b1c7e10091057e2aa804882b318cc02441458c62012209bc62d009104c630180488073180402440238bfe012200cc6cd0046213c0c4803929ae0cfc00c412f84821034165410980921a6c2ff869908e2008206bd1c10e5e2092053cfa91f2a00c602d868d048d00be02485ff0d1e36fc920871e8017002c01780490c6216cc27585ad0aaa02dc09f8da1032238c2017c049001618c421985b30b4e13ac2d684e90aaa02dc01782092a4a1e7c0188d9d012f07e43da40318f7601dc018807314f500c60c8818b1c5a07ac726402f816e17642198da126e2065c0c881df2b7e3b5c71896eb06ea3b441d58f42801701240178f0f2a86174492181cd0062012431884330f7613ac2748da10316065c7278ed7001652ec768910b28423d0a017c0490b5a012408485d1039a490c01e85d908661eec9b784eb03be15543c48097016d0036024860308c6490c024802f0262118c159800d08f61c9457a400d8092035c04a808b081a194c065813108c656ec00682b3281e05640248637012a118c3019249039a27f405b95d702560094182402f8092035c04a808b081a194c06581312752118cadd800d036a10e43dd8433105204bc1dd80a1015a029ca07802f016e553c16c94b8817725b405d41318092025409b85ad133504be1598441009e4b9206bc049001a025430189bf0492092c09780d7028a187409895eb0c921ef40af85a306ba05020afc0490f7a192430e80d708c6180cac8835d12d904c60248145025e536c006824b137e025423185a302621e24b4f896d028256420a2c0490ede0124006812f02be194c124809502f6092c231896d0092536c0b18131849a051475a82930f46012409981310c621d620b1c56906921d84a48811082bf09243cf412f8092194c045815f001a092404a840702ea01242d3812a82275384024400d809204bc04a9249016e0034045865302ea101c06589890ab6044a097c04908c6180c9218049012a0034045840702ea04bc32985ad13363d249b3812c825f012404a84630c0604bc2d68665248504be024800d0116025432989bf0b4e01ec2d684ef080e0a8c114815f026e04bcb62835882bf02541f8412f809204bc3c48653001a02540458989080e05d409b81410f3e5a7c099811282b307440fd41378092118ca70412f801a032c02480950116101c0ba87eb016e536c329812b9312044e3cf817b0226439c8ce8acd066e093a089c17b0712041431a833721a903ce10283888197169c024400d801a)))) (q (q (ReplayFast.packedGroup 6 0x60413280092caa000446980cb02f206aa004c4e5001209940c0815f0002032c01088d3006a00c4b2a87af0e4e00fc27d812113c6010c83490410b1e0062021c26503da5aba00cd06d20e6054400c403584ca07cc0b2807505060be4a3f89f301d203fc507403193125cbc03b402182be139c002400984ca06040af80230012056427784e51406090c0cd8893006a43ec427400984ca02a406581812caa12bc2778001004200240a8804302a20994acc96550f5e03040b1879f0b9e05c495c820f0cca07340fd86a92461002601082650302000446984ef02be00c4060817100a20184004405184ca06040af83030002234c01f86a30dd20d0419a933f01ae27ca021c26502be0c0c27f818d2caa02a4011937104aa144c368403180020352010c2650302000446984e509de057c01f863d26ca00d487d80d509f609a400c831f04e632843db905a803341bc833906b061241a2002c6ad0d620082000c4e504ca0604277815f004602a40658001018200640028a3700aa017411b852704a606c4265943b0396093440a824312c649344648299038e00c402182890121010e1ee823b215500c619a82a4800b000400c82650302057c27780cb000a010c018827f267e2034a3f92951add010e23b82b3258a115caf08dc7069500c6132965503821ebc06083350652039c4d08b890296410a002c001000a00660b2875a800b0604132815f000a35bc004cdc726c9001600084770386060400084ef0196001409d929e800b0994b2a81c10f5e030423b815f0046149c19180351b8e43ec6b795e10d3a05840aa81eb039a123414880f114ae01bc99f4001807e09940c0815f09de032c27d80010a4e00d451b8dc721f60c3c036800502a216ea002c40b07aa00148ca918f232241948c9835b0a660aa2000c03f04ca060427780cb05d600240218019146e01740248237101a11fc116809f08160e14028842706de0c3400087470eb5000627d8265019a00040d78e3910e21c84018826d22ca44bc3d39166806300c48d64051807e09940c0815f09de002400c805d101a027c205838513e628dc12985e30092010c11b822d287613fc05482eb09f6085459e866f09121e14a20867b07a61f3406680510002021c71c887110ea1c8444f841500d209b4123805b235901a68ad853122c500660c0826509de002402180a902c201a4205847b067e01f4042899d0cde1e143e6801880fb09940c0815f09de032c004806908160c3c021806d02a2249a034c009061e0584132818109de032c04f83411126203403e86f506960f5423f812b0181010e132840d00d1002627f82650302057c0308dc704a6175c021807f081a09040978009084e24a437686fb019a0232004c2650302057c2778061025e10340658dc704a6178c2eb943b2b764dc40f18009102a0ecc06183b0825f108c23f95bb26e101fe030943b101a01fc1bf83690cde24a41a196f280ff43ec169840b08f60e9c0f19370808709940c0815f00c2371c12985d721f6001ca1d880d09fe13bc06580a904164f4418083070012010c205825704c5010e2f1837f0cde1224a3687850d3e0f541e982cb020a01fa004c265015206042068241025e010c02680c107ba002485140318062457a0d7c1af062508de0249250845f0f74060405184ca0c4c0288001035f09b48ac403f89ae00fc26c81ae8043008c01092410dc21ae20d7c0cb0d9e0a02007c00f092e14dc1358e8c807f133413282cd058a08bc1328637098a131c01f889309b204460af9012807f3be40af81a3049e173401f81af09ee08dc11a8181003a0d8c3048111033b0e8c0ce840a845f09940af82c7059a0b1402780210ce6068c1278ddd0bca060406592c328ba08bc36782cf05ae1a7459e42cf8ce6068c0af82651bba0b3a117c26502be0b3416282c7004219cc0d180cb28ba4b0c26c8ddd1b5e08bc167d60506e2044cb8e422f84ca057c3398181058e08bc206828303821b9438f83030c790b1e01182c6859b057c0118693099e19b401082c789ea49044498252858b136406586cf2b910a2e4f186e4850705941004281914a1c4c0d3416782ce14d4016828b0a6d09f613e8c2100020a041418fac84fb09f47c38001051644a213ec27d1f7a09fc7d2427d84fa597a161c0530cba0a260fc815c83cb04fc0e7823f1eda42ac07e90b88323079414485de830b06140c842b78c4e0ada15cc181057202da151c2a3057307b40fc8b4f002a2f2a151c3350e4e51ac4a395dd09da0a8c8de42b78f3e04147bf4087a37a021c8e342ab831a0e620f3c7b503ce184a152c23b267507fe31d962e83f7110c0ae41d189461e5c0828395191904f609e880f0199037e0ff81d1015234cc06f8cd1041233b40658d35092a0ea437183fb08f2328c61a839717a5037e15280df069a07440ff818103f60d5c24a41fb81be30d40548d33030203040e881fb038631c41ef8d3c81bf0d340548d33030203040e881ff004a032c35b80831a6a1b3473d8d3d00a6116caae80de854b032c69a423d8302081406041ff82ca07460c080c1040a34120d2c1ed1769062e217848e801710ac0054185831606147b741919efe064484a40cf815219c2021c1210086033c10281ed07c62e8a067c0a9008606049b892a3019e00943c482d90ac203d480b4043819e06040ba80a90342) (ReplayFast.packedGroup 6 0x1164153849308ea067452b8010805b1194090402183024e4200ec08100f6007200cd6630c125062008c01121ee13ac7c080f921c1004600c801121d9006600c84ef004100a601e8de1015d00860168029004100b67f880f721c100a687c873b21c1008629e90f9094e00b427d80cb005e3e04278802901ca412417d91010cfa5c043678020805f00b427d90f90cb6060426c90f1055214c429991012092218402e8089146e034486990e104ca0bac743933d1c3900b629e801909b20ab406f90f10a66412420e81e12c39008613c90d28023139426e8010803303ec7c040119f0243dc07e90e0801f262402980768013046408d8a5a800b17843b04001800200fc002803302be000400280210302032c00480c1096600fc50882650152004400c802d001e01140178031054e1c24924820b1b3e09f452b80bd08b210241b28477057609641094031a692590499c960b04b652940aa80d8805f11d49268045004604fc2e084590362042c2498511031a179a007c181000202a400280cb001200440108019005a03040e6802f001e0ad433a80530321003e00080cb0302002406081cd0f3e02a4002801100420064016800e805f00240e68181000209940548005019600440108019005a03042598d9f008e09743c2837d0f3e003a016c26502f601ac1d683a7275209f46cf80470472115c44a4019815206dc0ba81cb0fb6147480940118002001401081810196002406084b304ca0a04ae48d9f008e3be41b5836307260fbc3cf8011036e072c0e087f703ad00460bd800f83ce0612004c011001e06041328019081a00241189370802309940c0800f0032102c206833f00020014010800909660114a0f8ef906da0a0408e83a728e60e843ca82ef000200140108181062a26d43f3862326e1003e00484b30196001413280a90002060401f80df005a0044886800f1ca24dc414f845d081a07f422f85330f0a085426f812501a612bc099875d05561d62008c02d0196001413280a90002060400880210eba4f4c3ac827d031a0404025840b074e04841cc8257095e042c5f58050802300b425980cb000a099405481330d3204247338505002212bc3af81d9031a1472016c0090966032c0028265015200040c0804f1b3e00b401781330212399c056801100d6590410084af031a0484707851c805f1bd40028758805b1bd40028759000a000409980d3051500860278166801305d40008005007e284413280a90302008c0ac800900321af4205847d00ae077c3ed81ba801305d40db84b30002001401f8a1104ca02a40c080090dea367c13e816708160e6423e87db03bd002600280010302008c132875902660024ae4840b03ea054c02b4009a7a21a6ca9781aa800b0994002818100120994989804303020064206815f09c600d42058021000200fc02a86392ae61fc401883e91f623ea4298851707d2057c00087f1007e13ec01786cd005a34ea02ac7e71f6e368409e404384ca032c0af84e3004200040c0803f004613ec060804303d21e7c9898055060a113497c94d525ee292c0e0832314ae01cc04e40558fe201540398fa11f22099c7da4055820a0cd40398fb10e5600b2021c265015211cc02980552c2e010c0c080c109c600840008059027e0b0c06281cb0321016602980a9000206040118015039a266c110817e80ab09940938043015211cc029818101820084000924905860314a2a81cb02fd010e132815f09c600040108079060a4bdc12784f7015211cc02981810182010c00a820b02fd010e054813f032603fc0fb402180aa010c132866d00b24cb41e284e300aa224c02d815f04a613dc73480010042018401883e880c310fc00180d880b7099433680590d72032c02a8001030208cc11a82990042033419a80c103d20934004889b056d0166132800480ab1b3433680010302099400284e30d720f1499680590346057c065869100aa598ca0c838700b603040f4843f03a2573202dc181005e0302002c02509c6001202cc66d0002060413284e30d720f1499680c10346057c0658691005e598ca0c81e9087e0414115800902ae3d9202ac66d04ca1c9c3968739078a4cb40af8fcb04e245ea021c66d009e0994734815f09c6001429383c5285e598ca0c8fd505aa008419a80cb034e041431f802e8043008413280011f5e224c00081108067057c278402d8e4e14f4278804304ca00b402c86671c7200cc438932304c24bdc33d80551f524fac7ca405584d6456c0348e8080870994988932d1f5e4584336826b08dd00be0af803f000213c401a803107d2057c01192410a4e00fc00084f1006a00c401781230302099400c840d069a102c27d8043005a016411182bf057a09bc3f395d9059218e4230941f03923c740584051851e0872021ccad0cda506477c82e90c121f9c1d18588806b17944e5824e8063057c000826503020064206840b08f6048c19f8903007e13c4018852728320bac1c284fb019a00b402c8e3910e21c8400480a6806300040af9013000200fc054815f04ca060400c840b081a0cfc23d84f10cd250bc1e087db0246240c01194190a26179c0c6826e80330064010c181001100660c0801907d6030200cc001007e057c7dd8fb900323efc2988fa50e660ccc680401984ca00649e8812c80330994ae4945700f1002603980c08003)) (q (ReplayFast.packedGroup 6 0xe0128001049a005400180078152006a001c183004a070446995f3007628dc000834d039606dc065819b102a178c4b18044800300940e581c1049a06dc0c18007000657cc51b80cb096a00bc0cd881511a6178c926896300ea00046084003804a072c003801d0306032cacf810d25c2093405481c1002a06dc001959700b601140ea80498f121e7c0fc82890f6a3cf2022c0a9004a09343c484e509de057c0e0801510b6149c03f804b05124cec048401d804a072c0e08169003a139402440078152001c01284790102493c00380250382005420e8479004e115c24681f90536009422b81cb049a00540e982e10d9a01cc0b582b0804f00941268789002a01740224007804a070400a841d049a060caf9800700ba009c3c4804580de026c1449032804f00940e0818303961274af9847900da203415a80cb1135001e00380250382009c5028002804f0094126801519c6016c15c81f90a9e1b4c592815d1606534c92a8274804b02a41028095050a009c0c1804d01960094106845f048a120c0de4025804e0134012805d00f600943c480450a9648e2026c285004a057c02281e0804f0a140128131009a086c022805703c201a4274802701123f640709088804f118c0de80a1030620e4068806727aa00b2012c07d004a1184142818703e208640138231024a016405d80510196051404c81db00c60234044816e81331e7c02880f30d2d01660c382852546009423081f1030601f410680cb0905009e6cb8039009a078411895e306ee01a46ad40258306009c9b8807d036a1eec01c8183254654fc01296c52e22042c4e984f900b1009e1428219004e009441c81aa80fb0a141028467012a086492481f100ae01f451080cb0f3e0e248e9409580aa2f0200fc023003d01560f68120803f057c02a401b8036007a00cc01b0031024e00d822e8087006c021403f803600fa047c01b0529023600d82ac807b006c01e408b80360412008c0110125022600d814e810f006c11d408580360f72041c01b01b501fe00d829880fb006c214407b803605da03cc0110d9501d600d887c80e700444d9406f8036164a036c0112b7d01ae008932480d300440cf40638036004405c4061803629b202ec01b0e09016e00d8ce080b300442f340578036035202ac01102b10146008805d00be0772025c01b25a1011600d87e680830044020838a807f1e2414340138306004a01ec039040d00d62298420800b001413d4031830223d2017c15f13f5009e04a8a74804b0254b614021800a07fa00dc0110036009c0028025019601dc01081a902ca08a409083fb02b2020c0fc813103121b3459a8b1f1cf62cba010c0cb004e01dc11e801b030207bc68b802f016e00840548ce7048a0844685402f847a06045678027047a07bc68b80cb00ee006c0f68bc119ce09140f88cc3085625f46858011036a2f04673847d2b7e0a740d681690e9a0a32016c113037a00f40a0401b80220604012802d02ca056401180b703f20044012802d02ca05640c4800503520fec0c08023016e009c098801b0ba6090c2ed8a3302ba186405590aa805b00b410283850302018a016c3850302018c017802d0152342a017c38501960e22016c027005a032c4c4402d87ae053414b82c1081e5272013c0110341007e1a68181027e1e24013811503f22d340ae801f16cd009e0fc8b5d004e25f403b955f08c9009e3bd8119069a1e240c0813f03f207145968cf5003f153c8628145217100660b9833107b900460ca8011024205d400c800908ea11940088459031a124a00cc011024207b4017802d030205d43cb846517ce2ed4013845908ea21049268019003e2fa413b8bad05460f0c2fc8142805f00b40ca8011024205d4002822900121e5c0d2402d832a04840ba8958803f12340084019802205d42eb85cb24921164a7b924d171a1be45bd80c7175900460ba8195003e03040ba818680130024090818114ae0a9c0fc814880131e7c0c0817b001243d486f80fd01ee03ac7bf8fef2c3a411a004c18102f61e7c86f815f001213ac7bf400980e2038c077904713263fba002c025002200b40b28477005e008c101800908ae0a0c27082b30f425d0404580a506160d1c094875b04960f3c1b9836300321e7c0024009805a06040b28009002211dc1bc4009805a0594104802f040602a400881eb01be0604018803f006a02fc0908bdb0012045a01fc02d015200440f58181047e023a01ac02d02ca082401a8031015200bcb978789040600440f58181024201cc0b9832920e23c647d94035805a059410480a9005e5cbc101801103d607ea018c02d02ca0824054802f2e5e1e2400881eb030204fc10181fb005a00bc1018025030242ac85c80eb01fa40fc78c8f6c805f00bc008802d08ee05940f580b512320acc3d0822701320324b059367061500be008802d02ca02a40178031049a1b8c3c4402f805a05940128f53005e00b40b2802503023c6406e4031804a06040189364805f00b400881eb02ca02a40c080b708ee00940e58227092a1b8c1bc9013074e0eac09f802e806759543d740319e32404a008c011009a05d40128181005a089c10181bf049a059424a8479016a02dc0c495bf01660de41d48135027e1e24809802f89de4fa41498318805b004402681ee802300840b28495004a06040168139055e) (q (ReplayFast.packedGroup 5 0x9400181cd0002060c02382332a42522431b80150632024c00c808f2a4e08fa00ad2c302d9004e0038025000a0934aaf847500da072c0b481c1036e060c22b8a1d265e12341d3839d001e013c22089631d8601ca007c789004a000c0e6800103060b0c0a281e480130f0c1f58008801b1e240128003039a0004144821680131e240128003039a000411f8013039e065c7b64007a49a0092002c1f900aa000c01281cd1601000e0048003004a493400e4003819600140548055004a115c004800302c600040c1878905a204fc016800d028a1f2c0d9400580aa000c004802502c600040c180a90f120b4409f807108b2001cac98f8f1f662dec19a8004801300940c18015001e00940e58183020e070403280cb249a05f2001c00303060024007c0a9027d00260018001004a060c00a8071257e3edc23a847701ce00247b380a313c9000e0128003002a082400e40038152032c001802507de060cb20940103960022001c183004a1154ae880cb000602a4b2093a92c5a0b7400440038152003c1bb802508aa574406581832c824ea400b8029003e000c01e800927ee00c200bc0250efe000449d82f712fd003e01284552ba2032c0c18053044a02a4b2080292752007c001c055000228ec041805d1fda3d340c790148003032c02a800101522f6c0018025002e014c0078007005600bc0fc8af112fa2bfa017c45515460022015c0250002000c00380a9002e060c6fc802f027e11540158008805f02a40018001004a060c1fd8007027d00ae19f837b041d000e05480550002009400b80530056073400184ef005e0b4401986a9066a470a019c05500022dea017c02b0196000400b802506fa0022015c00103060094332849d006e43ec107801d8196002200bc0cb01520094015879f0eca007400b944f041d005e012802b003a11543cf84750eca00040c187af043e017c1d78df90756005c0dc815b0f2622540b1818a803b557400e402b800200940c180cb001211d4054802b0f5e00cc6fc81b9068a0fd41dc82510cee0ad40a38788805702a401280010196002412f87890072058c034401d8f124f6422d81630055002600480550c25001e02a8841054e296400440038002060c03040018002009423c806d0396093400a81b70306000c01780a9019600740be810d000e00ec0ea811e80770d340244007805e001c000834d0089001e012801500020934003802503960054000834d0306000c040878f049a02a4065801d0f120214043879f0116430a001c001069a00940e581c1049a00540c1849d146e000c01780a902be1e24042803f010e03d47f4402f804a005412680070001) (ReplayFast.packedGroup 4 0x4840038025000607340c18005036e09340e081cb08f201b406580a902fa226c087800b001a00249b683ff004601e43cf8001249e040c35740018196001c0058025000a070400181cd0396060c44d800926da1e7c006824d00ee0004010804314f6107a004c0090017009400281cb000e060c23c806d019605f4086810f25c202a412681b7000607340058145026e057c00d969900d60044a678455004d00360658025000a072c0038003039a060c006800907fe003c0678910801f001c0658183004a00140e58003039a003400483ff001e013c2f187bd085611e4036817d021a02a4126800109e2093c37d87850d0e12341c089a2801b009400281cb000e060c23c806d019605f408781c100060734000800d09e20bec0078199291a0024367843f07fd003e06580070f3e060c012800508f201b40e5817d000607340009699012e03b2006c025000a072c003818308f201b4065817d021e4b840db8003039a0104004c025000a093406580770152001c00181cd00021e7c07687b512a21e5c01a8cee800f02a40128003039a0004002824d0382001c009800f092a051480981f52822003400482a104923b0a007c013004a001412680070f12557c23a806d0396000c0e6800103060fd41d383ab002a0b0c007823f03ca13a418c40158f12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35069 : (runProg 6 (evenMask 217) (s35069,get4 s35069 0) p35069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h80 h88 h100 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R Z6971 u88 88),(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4454,(R Z7762 u64 64),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1456,Z5336,Z1456,Z1456⟩,⟨(R u109 Z2358 109),Z6154,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u100 Z183 100),Z3645,Z7150,(R u100 Z183 100)⟩,⟨Z1003,Z4933,Z1003,Z1003⟩,⟨Z1606,(R (R Z5508 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2578 49),Z6410,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z376 8),Z3873,(R Z7394 u64 64),(R u8 Z376 8)⟩,⟨Z1186,(R (R Z5072 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1936,(R Z5728 u103 103),Z1936,Z1936⟩,⟨Z2782,Z6596,Z2782,Z2782⟩⟩,⟨⟨Z564,Z4202,Z7624,Z564⟩,⟨Z1358,Z5213,Z1358,Z1358⟩,⟨(R u108 Z2176 108),Z5992,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2990,(R Z6778 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7001,(R u65 Z34 65)⟩,⟨Z907,(R (R Z4550 u63 63) u127 127),(R Z7811 u64 64),Z907⟩,⟨(R u29 Z1483 29),Z5371,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),Z6200,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z281,Z3708,Z7224,Z281⟩,⟨(R Z1036 u88 88),Z4966,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5562 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6454 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z488,Z4064,(R Z7509 u88 88),Z488⟩,⟨(R u8 Z1209 8),Z5116,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1970,(R Z5794 u103 103),Z1970,Z1970⟩,⟨(R (R Z2837 u103 103) u127 127),Z6660,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4260,(R Z7644 u88 88),(R u108 Z600 108)⟩,⟨Z1391,(R (R Z5234 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2241,(R Z6028 u64 64),Z2241,Z2241⟩,⟨(R Z3049 u124 124),Z6816,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R Z7056 u88 88),(R u65 Z68 65)⟩,⟨Z958,Z4666,Z958,Z958⟩,⟨(R u93 Z1499 93),Z5408,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),Z6256,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3761,(R Z7286 u64 64),(R u8 Z310 8)⟩,⟨Z1102,(R (R Z5001 u63 63) u127 127),Z1102,Z1102⟩,⟨(R Z1788 u36 36),Z5606,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2713 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z509,(R (R Z4120 u63 63) u127 127),Z7543,Z509⟩,⟨(R u93 Z1286 93),Z5144,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,Z5845,Z2033,Z2033⟩,⟨(R Z2865 u64 64),(R Z6708 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z696,Z4318,(R Z7674 u88 88),Z696⟩,⟨Z1412,(R (R Z5267 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u45 Z2304 45),Z6072,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3158,Z6836,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7103,(R u65 Z117 65)⟩,⟨Z986,Z4907,Z986,Z986⟩,⟨(R u93 Z1533 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),Z6369,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3823,(R (R Z7342 u64 64) u88 88),(R u16 (R u8 Z358 8) 16)⟩,⟨(R Z1142 u88 88),(R (R Z5041 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u100 Z1857 100),(R (R Z5649 u63 63) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2763,Z6546,Z2763,Z2763⟩⟩,⟨⟨Z545,(R Z4160 u103 103),(R Z7573 u88 88),Z545⟩,⟨Z1333,(R (R Z5182 u63 63) u127 127),Z1333,Z1333⟩,⟨(R u109 Z2110 109),Z5956,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2893,Z6742,Z2893,Z2893⟩⟩,⟨⟨(R Z774 u80 80),Z4378,Z7703,(R Z774 u80 80)⟩,⟨(R u60 Z1428 60),Z5305,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2324 109),Z6118,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3306,Z6893,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z6977 u88 88),(R u65 Z21 65)⟩,⟨(R u16 Z796 16),(R (R Z4468 u63 63) u127 127),Z7772,(R u16 Z796 16)⟩,⟨(R Z1463 u124 124),Z5343,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2362 109),Z6164,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R Z7169 u64 64),(R u65 Z221 65)⟩,⟨Z1007,Z4941,Z1007,Z1007⟩,⟨Z1639,(R Z5524 u103 103),Z1639,Z1639⟩,⟨(R u49 Z2589 49),Z6420,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3877,Z7492,(R u65 Z440 65)⟩,⟨Z1193,Z5083,Z1193,Z1193⟩,⟨Z1946,Z5736,Z1946,Z1946⟩,⟨Z2786,Z6610,Z2786,Z2786⟩⟩,⟨⟨Z568,Z4220,Z7630,Z568⟩,⟨Z1369,Z5218,Z1369,Z1369⟩,⟨Z2187,Z6000,Z2187,Z2187⟩,⟨(R Z2995 u124 124),Z6797,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7013,(R u1 Z39 1)⟩,⟨Z922,Z4604,(R Z7817 u64 64),Z922⟩,⟨(R u93 Z1487 93),Z5385,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2466 108),Z6216,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z291,Z3718,(R Z7234 u88 88),Z291⟩,⟨(R Z1040 u88 88),Z4972,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1733 u36 36),Z5572,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u60 Z2646 60),(R Z6462 u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z496,Z4080,Z7516,Z496⟩,⟨(R u8 Z1213 8),Z5125,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1974,(R (R Z5806 u63 63) u127 127),Z1974,Z1974⟩,⟨Z2841,(R Z6672 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u108 Z607 108),Z4278,(R (R Z7651 u64 64) u88 88),(R u108 Z607 108)⟩,⟨Z1395,Z5242,Z1395,Z1395⟩,⟨(R u108 Z2275 108),Z6046,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u60 Z3056 60),(R Z6820 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z88,Z3569,(R Z7067 u64 64),Z88⟩,⟨Z967,Z4702,Z967,Z967⟩,⟨(R u29 Z1505 29),Z5420,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),Z6280,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3767,(R Z7308 u88 88),Z340⟩,⟨Z1114,Z5007,Z1114,Z1114⟩,⟨(R Z1817 u103 103),Z5621,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2726 113),Z6500,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z518,Z4128,Z7554,Z518⟩,⟨(R u93 Z1299 93),Z5159,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2040 8),(R (R Z5852 u63 63) u127 127),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2869,Z6720,Z2869,Z2869⟩⟩,⟨⟨(R Z719 u80 80),Z4336,(R Z7678 u88 88),(R Z719 u80 80)⟩,⟨Z1416,Z5283,Z1416,Z1416⟩,⟨(R u45 Z2312 45),Z6084,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),Z6858,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R Z7109 u88 88),(R u65 Z127 65)⟩,⟨Z991,Z4915,Z991,Z991⟩,⟨(R u29 Z1554 29),Z5475,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),Z6378,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3829,(R Z7352 u64 64),(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1147 u88 88),(R (R Z5053 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5675,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2770,Z6556,Z2770,Z2770⟩⟩,⟨⟨Z550,Z4170,(R (R Z7577 u64 64) u88 88),Z550⟩,⟨Z1343,(R (R Z5189 u63 63) u127 127),Z1343,Z1343⟩,⟨(R u109 Z2128 109),Z5964,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),(R Z6752 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z780 16),Z4406,Z7709,(R u16 Z780 16)⟩,⟨(R u60 Z1432 60),(R (R Z5312 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2329,Z6126,Z2329,Z2329⟩,⟨(R (R Z3313 u124 124) u127 127),Z6914,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R (R Z6981 u64 64) u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4512 u63 63) u127 127),Z7794,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1469 29),(R (R Z5351 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,Z6172,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R Z7176 u88 88),(R u65 Z233 65)⟩,⟨Z1018,Z4948,Z1018,Z1018⟩,⟨(R Z1655 u80 80),Z5537,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3946,(R Z7500 u64 64),Z455⟩,⟨(R Z1198 u88 88),Z5096,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨Z2797,Z6615,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z576 16),Z4236,(R Z7634 u88 88),(R u16 Z576 16)⟩,⟨Z1381,Z5223,Z1381,Z1381⟩,⟨(R Z2212 u44 44),Z6012,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2999,Z6804,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,Z7027,(R u1 Z44 1)⟩,⟨Z930,Z4616,Z7837,Z930⟩,⟨(R u93 Z1491 93),(R Z5392 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2478 108),(R Z6232 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z295 u72 72),Z3735,Z7245,(R Z295 u72 72)⟩,⟨(R u29 Z1057 29),Z4980,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u100 Z1749 100),(R (R Z5580 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u100 Z2666 100),(R Z6474 u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z500,Z4096,Z7525,Z500⟩,⟨(R u8 Z1217 8),Z5132,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1983,(R (R Z5816 u63 63) u127 127),Z1983,Z1983⟩,⟨Z2847,Z6680,Z2847,Z2847⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4298,(R (R Z7659 u64 64) u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1403,Z5253,Z1403,Z1403⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6056 u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6825 u88 88),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7087,(R u1 Z92 1)⟩,⟨Z971,Z4714,Z971,Z971⟩,⟨(R u29 Z1509 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),Z6350,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3795,Z7328,(R (R Z349 u72 72) u103 103)⟩,⟨Z1119,(R Z5021 u103 103),Z1119,Z1119⟩,⟨(R u100 Z1848 100),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2742,Z6520,Z2742,Z2742⟩⟩,⟨⟨Z533,Z4136,Z7562,Z533⟩,⟨Z1315,(R Z5167 u103 103),Z1315,Z1315⟩,⟨(R u8 Z2050 8),(R (R Z5862 u63 63) u127 127),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2877,Z6729,Z2877,Z2877⟩⟩,⟨⟨Z724,Z4352,(R Z7682 u88 88),Z724⟩,⟨(R u60 Z1420 60),(R Z5290 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2316 109),Z6096,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3204,(R Z6862 u64 64),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R Z7115 u88 88),Z141⟩,⟨Z995,(R (R Z4920 u63 63) u127 127),Z995,Z995⟩,⟨(R u29 Z1565 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),Z6386,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3858,(R Z7369 u64 64),(R u8 Z366 8)⟩,⟨Z1158,Z5060,Z1158,Z1158⟩,⟨(R u100 Z1867 100),Z5700,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2774,(R Z6568 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z556,Z4182,Z7591,Z556⟩,⟨Z1347,(R Z5200 u103 103),Z1347,Z1347⟩,⟨Z2154,Z5976,Z2154,Z2154⟩,⟨Z2946,(R Z6763 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4418 u63 63) u127 127),Z7725,(R u16 Z784 16)⟩,⟨Z1441,Z5321,Z1441,Z1441⟩,⟨(R u45 Z2333 45),Z6134,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3318,(R Z6931 u64 64),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,Z6990,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4534,(R Z7807 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1474 29),Z5364,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R Z6188 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3688,(R Z7203 u88 88),(R u8 Z261 8)⟩,⟨Z1025,Z4955,Z1025,Z1025⟩,⟨Z1659,Z5555,Z1659,Z1659⟩,⟨(R u113 Z2613 113),Z6444,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z475,Z4056,(R Z7504 u88 88),Z475⟩,⟨Z1203,Z5109,Z1203,Z1203⟩,⟨Z1966,(R Z5789 u103 103),Z1966,Z1966⟩,⟨Z2820,(R Z6625 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z593,(R (R Z4250 u63 63) u127 127),(R Z7639 u88 88),Z593⟩,⟨Z1385,Z5228,Z1385,Z1385⟩,⟨(R u108 Z2223 108),Z6020,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3041,Z6809,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,Z7034,(R u65 Z64 65)⟩,⟨Z934,(R Z4636 u103 103),(R Z7847 u64 64),Z934⟩,⟨(R u93 Z1495 93),Z5401,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R Z6246 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3756,Z7269,(R Z299 u72 72)⟩,⟨(R u93 Z1082 93),(R (R Z4990 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,Z5593,Z1763,Z1763⟩,⟨(R Z2676 u124 124),(R Z6484 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z504,Z4108,Z7535,Z504⟩,⟨Z1223,Z5139,Z1223,Z1223⟩,⟨Z2001,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2001,Z2001⟩,⟨Z2856,Z6696,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4310 u63 63) u127 127),(R Z7664 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1408,Z5261,Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6064,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6830,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R Z7095 u88 88),(R u1 Z103 1)⟩,⟨Z981,(R (R Z4732 u63 63) u127 127),Z981,Z981⟩,⟨(R u93 Z1529 93),Z5439,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2524 49),Z6358,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3813,(R Z7337 u88 88),(R u8 Z354 8)⟩,⟨Z1131,(R Z5030 u103 103),Z1131,Z1131⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5642 u63 63) u127 127),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2754,Z6534,Z2754,Z2754⟩⟩,⟨⟨Z541,Z4146,(R Z7568 u88 88),Z541⟩,⟨Z1327,Z5174,Z1327,Z1327⟩,⟨Z2070,(R Z5907 u88 88),Z2070,Z2070⟩,⟨(R Z2889 u88 88),Z6735,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z768,(R (R Z4366 u63 63) u127 127),(R (R Z7686 u64 64) u88 88),Z768⟩,⟨Z1424,Z5296,Z1424,Z1424⟩,⟨(R u109 Z2320 109),(R Z6100 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,(R Z6880 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3639,Z7126,(R u100 Z176 100)⟩,⟨Z999,Z4926,Z999,Z999⟩,⟨(R u93 Z1582 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2558 113),(R Z6400 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3863,(R Z7387 u64 64),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1170,Z5067,Z1170,Z1170⟩,⟨(R Z1920 u103 103),(R Z5717 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,Z6582,Z2778,Z2778⟩⟩,⟨⟨Z560,Z4190,Z7607,Z560⟩,⟨Z1354,Z5206,Z1354,Z1354⟩,⟨(R u108 Z2166 108),(R Z5984 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u60 Z2962 60),Z6771,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4440 u103 103),Z7744,(R u16 (R u8 Z788 8) 16)⟩,⟨Z1447,Z5329,Z1447,Z1447⟩,⟨(R u45 Z2337 45),Z6146,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,Z6956,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R Z6973 u88 88),(R u1 Z18 1)⟩,⟨(R u16 Z793 16),Z4462,Z7764,(R u16 Z793 16)⟩,⟨Z1460,Z5338,Z1460,Z1460⟩,⟨(R u109 Z2359 109),Z6155,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u100 Z187 100),Z3647,(R Z7151 u64 64),(R u100 Z187 100)⟩,⟨Z1004,(R (R Z4936 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u16 Z1620 16),Z5516,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2579 49),Z6412,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3874,(R Z7397 u64 64),Z406⟩,⟨Z1187,Z5075,Z1187,Z1187⟩,⟨Z1937,(R Z5730 u103 103),Z1937,Z1937⟩,⟨Z2783,(R Z6600 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z565,Z4206,Z7625,Z565⟩,⟨Z1359,Z5215,Z1359,Z1359⟩,⟨(R u108 Z2177 108),Z5994,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2991,Z6793,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7010,Z35⟩,⟨Z908,(R (R Z4552 u63 63) u127 127),Z7813,Z908⟩,⟨(R u93 Z1484 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6204,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z282,Z3710,(R Z7227 u88 88),Z282⟩,⟨(R Z1037 u88 88),Z4967,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,(R Z6456 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z489,Z4066,(R Z7510 u88 88),Z489⟩,⟨Z1210,Z5118,Z1210,Z1210⟩,⟨Z1971,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1971,Z1971⟩,⟨(R (R Z2838 u103 103) u127 127),Z6664,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4262,(R Z7646 u88 88),(R u108 Z601 108)⟩,⟨Z1392,Z5236,Z1392,Z1392⟩,⟨(R u108 Z2269 108),Z6030,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6817 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,Z7062,(R u65 Z69 65)⟩,⟨Z959,Z4668,Z959,Z959⟩,⟨(R u29 Z1501 29),Z5410,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),Z6260,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z314,Z3762,Z7290,Z314⟩,⟨Z1107,Z5003,Z1107,Z1107⟩,⟨(R Z1789 u36 36),(R (R Z5607 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2714 113),(R (R Z6491 u64 64) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z510,Z4122,Z7544,Z510⟩,⟨(R u93 Z1287 93),Z5146,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2034 8),(R (R Z5846 u63 63) u127 127),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2866 u64 64),(R Z6712 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z714,Z4326,(R Z7675 u88 88),Z714⟩,⟨Z1413,Z5279,Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6078,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3179 u64 64),(R Z6838 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R Z7106 u64 64),(R u65 Z118 65)⟩,⟨Z988,Z4910,Z988,Z988⟩,⟨(R u93 Z1534 93),Z5459,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),Z6370,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3824,Z7345,(R u8 Z359 8)⟩,⟨(R Z1143 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5652 u63 63) u127 127),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2764,Z6548,Z2764,Z2764⟩⟩,⟨⟨Z546,Z4162,(R Z7574 u88 88),Z546⟩,⟨Z1335,Z5185,Z1335,Z1335⟩,⟨(R u109 Z2115 109),Z5958,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),Z6745,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z776,Z4388,Z7706,Z776⟩,⟨(R u60 Z1429 60),(R (R Z5306 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2325 109),Z6120,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3310,Z6899,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R Z6978 u88 88),(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4470,(R Z7775 u64 64),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1464 u124 124),Z5345,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2363 109),(R Z6167 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3674,Z7170,(R u65 Z226 65)⟩,⟨Z1008,Z4945,Z1008,Z1008⟩,⟨Z1645,Z5527,Z1645,Z1645⟩,⟨(R u49 Z2590 49),Z6426,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,Z7493,(R u65 Z441 65)⟩,⟨(R Z1195 u88 88),Z5084,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1948,(R (R Z5737 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2787,Z6612,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z570 16),(R Z4224 u103 103),(R Z7631 u64 64),(R u16 Z570 16)⟩,⟨Z1370,Z5220,Z1370,Z1370⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R Z2996 u124 124),Z6798,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,Z7014,(R u1 Z41 1)⟩,⟨Z923,Z4606,Z7833,Z923⟩,⟨(R u93 Z1488 93),Z5386,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2467 108),Z6220,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z292,Z3719,(R Z7235 u88 88),Z292⟩,⟨(R Z1041 u88 88),Z4977,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1734 u36 36),(R (R Z5576 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2651 u36 36),(R Z6464 u88 88),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z497,Z4088,Z7519,Z497⟩,⟨Z1214,(R (R Z5126 u63 63) u127 127),Z1214,Z1214⟩,⟨Z1975,Z5807,Z1975,Z1975⟩,⟨Z2843,Z6674,Z2843,Z2843⟩⟩,⟨⟨(R u108 Z611 108),Z4280,(R Z7652 u88 88),(R u108 Z611 108)⟩,⟨Z1396,Z5245,Z1396,Z1396⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6050,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u60 Z3061 60),(R Z6821 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,Z7082,(R u1 Z89 1)⟩,⟨Z968,Z4704,Z968,Z968⟩,⟨(R u29 Z1506 29),Z5425,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2516 113),Z6284,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,Z3773,Z7312,Z343⟩,⟨Z1116,Z5008,Z1116,Z1116⟩,⟨(R u100 Z1845 100),Z5623,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2731,Z6504,Z2731,Z2731⟩⟩,⟨⟨Z519,Z4130,(R Z7556 u64 64),Z519⟩,⟨Z1304,Z5160,Z1304,Z1304⟩,⟨Z2044,Z5855,Z2044,Z2044⟩,⟨Z2871,Z6723,Z2871,Z2871⟩⟩,⟨⟨(R Z720 u80 80),(R Z4338 u103 103),(R Z7679 u88 88),(R Z720 u80 80)⟩,⟨(R u60 Z1417 60),(R (R Z5284 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2313 109),Z6086,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,Z6859,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R Z7110 u88 88),(R u65 Z128 65)⟩,⟨Z992,Z4916,Z992,Z992⟩,⟨(R u29 Z1555 29),Z5476,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),Z6380,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3830,Z7358,(R u8 Z363 8)⟩,⟨Z1148,(R (R Z5056 u63 63) u127 127),Z1148,Z1148⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5679 u63 63) u127 127),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2771,Z6560,Z2771,Z2771⟩⟩,⟨⟨Z551,Z4172,Z7582,Z551⟩,⟨Z1344,(R (R Z5192 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2133,Z5966,Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z6756,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z781 16),Z4408,Z7710,(R u16 Z781 16)⟩,⟨(R u60 Z1433 60),Z5313,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2330 45),Z6128,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3314 u127 127),(R Z6916 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,Z6984,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4518,(R Z7796 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1470 29),Z5352,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z6182,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,Z7185,(R u65 Z239 65)⟩,⟨Z1019,(R (R Z4951 u63 63) u127 127),Z1019,Z1019⟩,⟨(R (R Z1656 u80 80) u88 88),Z5538,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z6434,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z4050,(R Z7501 u88 88),Z459⟩,⟨(R Z1199 u88 88),Z5097,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1960,(R (R Z5746 u63 63) u127 127),Z1960,Z1960⟩,⟨Z2803,Z6616,Z2803,Z2803⟩⟩,⟨⟨(R u16 Z577 16),Z4238,(R Z7635 u88 88),(R u16 Z577 16)⟩,⟨Z1382,Z5224,Z1382,Z1382⟩,⟨(R u108 Z2219 108),Z6014,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u60 Z3002 60),(R Z6805 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,Z7028,(R u1 Z45 1)⟩,⟨Z931,(R (R Z4620 u63 63) u127 127),(R Z7841 u64 64),Z931⟩,⟨(R u93 Z1492 93),(R Z5393 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2485 u80 80),Z6238,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z296 u72 72),Z3737,(R Z7247 u64 64),(R Z296 u72 72)⟩,⟨(R u93 Z1070 93),Z4982,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1750 100),(R (R Z5583 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2667,(R Z6476 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z501,Z4102,Z7528,Z501⟩,⟨(R u8 Z1218 8),Z5133,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1984,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1984,Z1984⟩,⟨Z2850,(R Z6686 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4300,(R Z7661 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1404,Z5254,Z1404,Z1404⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6058,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6826 u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,Z7089,(R u1 Z100 1)⟩,⟨Z972,(R (R Z4718 u63 63) u127 127),Z972,Z972⟩,⟨(R u29 Z1510 29),Z5434,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2521 113),Z6352,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3797,(R Z7331 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1121,Z5022,Z1121,Z1121⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5633,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2748,Z6524,Z2748,Z2748⟩⟩,⟨⟨Z534,Z4138,Z7564,Z534⟩,⟨Z1321,(R Z5168 u103 103),Z1321,Z1321⟩,⟨(R Z2051 u36 36),(R (R Z5865 u63 63) u127 127),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2880,(R Z6730 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u16 Z729 16),Z4354,(R Z7683 u88 88),(R u16 Z729 16)⟩,⟨Z1421,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1421,Z1421⟩,⟨(R u109 Z2317 109),(R Z6097 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,(R Z6873 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3633,(R Z7116 u88 88),(R u8 Z158 8)⟩,⟨Z996,Z4921,Z996,Z996⟩,⟨(R u29 Z1567 29),(R (R Z5493 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),Z6388,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3860,Z7373,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1161,Z5061,Z1161,Z1161⟩,⟨(R u45 Z1873 45),(R (R Z5701 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2775,Z6572,Z2775,Z2775⟩⟩,⟨⟨Z557,Z4184,(R Z7596 u64 64),Z557⟩,⟨Z1348,Z5202,Z1348,Z1348⟩,⟨Z2156,Z5978,Z2156,Z2156⟩,⟨(R u60 Z2947 60),Z6766,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4420 u63 63) u127 127),(R Z7732 u64 64),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1442,Z5322,Z1442,Z1442⟩,⟨(R u45 Z2334 45),Z6136,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,(R Z6947 u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3471,Z6993,(R u65 Z30 65)⟩,⟨Z883,Z4536,Z7808,Z883⟩,⟨(R u29 Z1477 29),Z5366,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2397 45),Z6192,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3689,Z7207,(R u8 Z262 8)⟩,⟨Z1029,Z4959,Z1029,Z1029⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6448 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z4058,(R Z7506 u88 88),Z478⟩,⟨(R u8 Z1204 8),Z5110,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1967,(R Z5790 u103 103),Z1967,Z1967⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6628 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z594,(R (R Z4252 u63 63) u127 127),(R Z7640 u88 88),Z594⟩,⟨Z1388,Z5229,Z1388,Z1388⟩,⟨(R u108 Z2224 108),Z6022,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6810,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R Z7036 u64 64),(R u65 Z65 65)⟩,⟨Z936,(R Z4644 u103 103),Z7849,Z936⟩,⟨(R u93 Z1496 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R Z6247 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3758,(R Z7271 u64 64),Z300⟩,⟨(R u93 Z1083 93),Z4991,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,(R (R Z5597 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2681,(R Z6486 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z506,Z4114,Z7540,Z506⟩,⟨Z1254,Z5141,Z1254,Z1254⟩,⟨Z2002,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2002,Z2002⟩,⟨Z2859,(R Z6700 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4312 u63 63) u127 127),(R Z7665 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1409,Z5263,Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z6066,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6831,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7098,(R u1 Z104 1)⟩,⟨Z983,Z4904,Z983,Z983⟩,⟨(R u93 Z1530 93),Z5441,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2525 49),Z6362,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3816,(R Z7339 u88 88),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1138,(R Z5032 u103 103),Z1138,Z1138⟩,⟨(R u100 Z1854 100),Z5645,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2757,Z6536,Z2757,Z2757⟩⟩,⟨⟨Z542,Z4148,(R Z7569 u88 88),Z542⟩,⟨Z1328,Z5176,Z1328,Z1328⟩,⟨(R u100 Z2073 100),Z5935,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2890 u88 88),(R Z6736 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4368 u63 63) u127 127),(R (R Z7687 u64 64) u88 88),(R Z771 u80 80)⟩,⟨Z1425,(R (R Z5297 u63 63) u127 127),Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z6102,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z6881,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3641,Z7146,(R u100 Z177 100)⟩,⟨Z1000,(R Z4929 u103 103),Z1000,Z1000⟩,⟨(R u93 Z1590 93),Z5501,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R Z6402 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3864,Z7390,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1171,Z5068,Z1171,Z1171⟩,⟨Z1924,Z5720,Z1924,Z1924⟩,⟨Z2779,Z6584,Z2779,Z2779⟩⟩,⟨⟨Z561,Z4194,Z7608,Z561⟩,⟨Z1355,(R (R Z5207 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2171,Z5986,Z2171,Z2171⟩,⟨Z2965,Z6775,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z789 16),Z4442,(R Z7747 u64 64),(R u16 Z789 16)⟩,⟨Z1450,(R Z5332 u103 103),Z1450,Z1450⟩,⟨(R u45 Z2339 45),Z6148,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3335,(R Z6959 u88 88),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R Z6974 u88 88),(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4464,Z7766,(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1461 u124 124),Z5340,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2360 109),Z6156,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3649,Z7165,(R Z188 u72 72)⟩,⟨Z1005,Z4939,Z1005,Z1005⟩,⟨(R u16 Z1623 16),(R (R Z5520 u63 63) u127 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R Z7489 u88 88),(R u1 Z408 1)⟩,⟨Z1190,Z5077,Z1190,Z1190⟩,⟨Z1940,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1940,Z1940⟩,⟨Z2784,Z6606,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z566 16),Z4210,Z7628,(R u16 Z566 16)⟩,⟨Z1360,Z5216,Z1360,Z1360⟩,⟨(R u108 Z2178 108),Z5996,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2993 u124 124),(R Z6794 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,Z7011,(R u1 Z37 1)⟩,⟨Z920,(R Z4592 u103 103),(R Z7814 u64 64),Z920⟩,⟨(R u93 Z1485 93),(R Z5382 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z6210,Z2435,Z2435⟩⟩,⟨⟨Z283,Z3715,(R Z7230 u88 88),Z283⟩,⟨(R Z1038 u88 88),Z4968,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5567,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R Z6458 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z491,Z4070,(R (R Z7511 u64 64) u88 88),Z491⟩,⟨(R u8 Z1211 8),Z5120,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1972,Z5800,Z1972,Z1972⟩,⟨(R (R Z2839 u103 103) u127 127),Z6666,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z605,Z4264,(R Z7647 u88 88),Z605⟩,⟨Z1393,Z5240,Z1393,Z1393⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6034,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3051 u127 127),(R Z6818 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,Z7064,(R u65 Z70 65)⟩,⟨Z960,(R (R Z4672 u63 63) u127 127),Z960,Z960⟩,⟨(R u29 Z1502 29),(R (R Z5411 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),Z6270,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z315,Z3763,(R Z7291 u64 64),Z315⟩,⟨Z1108,(R Z5004 u103 103),Z1108,Z1108⟩,⟨(R u100 Z1799 100),(R Z5617 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2719 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z511,Z4124,(R Z7545 u64 64),Z511⟩,⟨(R u93 Z1292 93),(R (R Z5147 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2038,Z5848,Z2038,Z2038⟩,⟨Z2867,Z6713,Z2867,Z2867⟩⟩,⟨⟨Z715,Z4328,(R Z7676 u88 88),Z715⟩,⟨Z1414,Z5280,Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3180 u64 64),Z6850,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R Z7107 u88 88),(R u65 Z125 65)⟩,⟨Z989,Z4912,Z989,Z989⟩,⟨(R u93 Z1535 93),Z5460,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),Z6371,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3826,Z7349,(R u8 Z360 8)⟩,⟨(R Z1144 u88 88),Z5049,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5658,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2768,Z6550,Z2768,Z2768⟩⟩,⟨⟨Z547,Z4164,(R Z7575 u88 88),Z547⟩,⟨Z1336,(R (R Z5186 u63 63) u127 127),Z1336,Z1336⟩,⟨(R u109 Z2121 109),Z5960,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),Z6746,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4392 u103 103),Z7707,(R u16 Z778 16)⟩,⟨Z1430,Z5308,Z1430,Z1430⟩,⟨(R u109 Z2326 109),(R Z6122 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6900 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z6979 u88 88),(R u65 Z23 65)⟩,⟨(R u16 Z800 16),Z4490,Z7789,(R u16 Z800 16)⟩,⟨(R Z1465 u124 124),Z5347,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2364 109),(R Z6168 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R Z7171 u64 64),(R u65 Z227 65)⟩,⟨Z1009,Z4946,Z1009,Z1009⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5531 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,Z7495,(R u65 Z446 65)⟩,⟨(R Z1196 u88 88),(R (R Z5087 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1954,Z5738,Z1954,Z1954⟩,⟨Z2791,Z6613,Z2791,Z2791⟩⟩,⟨⟨(R u16 Z571 16),Z4228,(R Z7632 u64 64),(R u16 Z571 16)⟩,⟨Z1377,(R (R Z5221 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2204,Z6008,Z2204,Z2204⟩,⟨Z2997,Z6800,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R Z7015 u64 64),(R u1 Z42 1)⟩,⟨Z926,Z4608,Z7834,Z926⟩,⟨(R u93 Z1489 93),Z5388,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2472 108),Z6228,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z293,Z3722,(R (R Z7237 u64 64) u88 88),Z293⟩,⟨Z1042,(R (R Z4978 u63 63) u127 127),Z1042,Z1042⟩,⟨(R Z1735 u36 36),Z5577,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2660 100),(R Z6470 u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z498,(R Z4092 u103 103),(R Z7521 u64 64),Z498⟩,⟨(R u8 Z1215 8),Z5129,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1976,(R (R Z5810 u63 63) u127 127),Z1976,Z1976⟩,⟨Z2844,Z6676,Z2844,Z2844⟩⟩,⟨⟨(R Z612 u80 80),Z4288,(R Z7654 u88 88),(R Z612 u80 80)⟩,⟨Z1400,(R (R Z5246 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6052,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u60 Z3067 60),(R Z6823 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R Z7083 u88 88),(R u1 Z90 1)⟩,⟨Z969,(R (R Z4706 u63 63) u127 127),Z969,Z969⟩,⟨(R u29 Z1507 29),Z5426,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2517 113),Z6288,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3793,(R Z7320 u88 88),(R Z347 u72 72)⟩,⟨Z1117,Z5010,Z1117,Z1117⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5624 u63 63) u127 127),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2734,Z6512,Z2734,Z2734⟩⟩,⟨⟨Z522,Z4132,Z7558,Z522⟩,⟨Z1307,Z5163,Z1307,Z1307⟩,⟨(R u8 Z2045 8),(R (R Z5856 u63 63) u127 127),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2872,Z6726,Z2872,Z2872⟩⟩,⟨⟨(R Z721 u80 80),(R Z4340 u103 103),(R Z7680 u88 88),(R Z721 u80 80)⟩,⟨Z1418,(R Z5287 u103 103),Z1418,Z1418⟩,⟨(R u109 Z2314 109),Z6088,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,Z6860,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R Z7112 u88 88),(R u65 Z129 65)⟩,⟨Z993,Z4917,Z993,Z993⟩,⟨(R u29 Z1556 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),Z6382,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3831,(R Z7361 u64 64),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1154,Z5058,Z1154,Z1154⟩,⟨(R u100 Z1863 100),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2772,Z6564,Z2772,Z2772⟩⟩,⟨⟨Z554,Z4174,Z7586,Z554⟩,⟨Z1345,Z5194,Z1345,Z1345⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z6761,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4414,Z7719,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1434,Z5314,Z1434,Z1434⟩,⟨(R u45 Z2331 45),Z6130,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6927,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z6987,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4526,Z7803,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1471 29),Z5358,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2384 45),Z6184,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z244,Z3684,Z7186,Z244⟩,⟨Z1023,Z4952,Z1023,Z1023⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5541 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z471,Z4052,(R Z7502 u88 88),Z471⟩,⟨Z1200,(R (R Z5101 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1962,(R (R Z5749 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2810,Z6620,Z2810,Z2810⟩⟩,⟨⟨Z579,Z4240,(R Z7637 u88 88),Z579⟩,⟨Z1383,Z5226,Z1383,Z1383⟩,⟨(R u108 Z2221 108),Z6016,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u60 Z3003 60),(R Z6806 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,Z7029,(R u65 Z62 65)⟩,⟨Z932,(R Z4624 u103 103),(R Z7842 u64 64),Z932⟩,⟨(R u93 Z1493 93),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),Z6244,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3738,Z7254,(R Z297 u72 72)⟩,⟨(R u93 Z1076 93),(R Z4983 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1751 100),(R (R Z5586 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2670 100),(R Z6478 u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z502,Z4104,Z7531,Z502⟩,⟨(R u8 Z1220 8),Z5136,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1987,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1987,Z1987⟩,⟨Z2852,Z6692,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4306,(R Z7662 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1406,(R (R Z5257 u63 63) u127 127),Z1406,Z1406⟩,⟨(R (R u108 Z2291 108) u124 124),Z6060,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6827 u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,Z7091,(R u1 Z101 1)⟩,⟨Z979,(R (R Z4720 u63 63) u127 127),Z979,Z979⟩,⟨(R u93 Z1527 93),Z5436,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,(R Z6354 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3799,(R Z7332 u88 88),(R (R Z351 u72 72) u103 103)⟩,⟨Z1127,Z5025,Z1127,Z1127⟩,⟨(R u100 Z1850 100),Z5636,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2749,Z6528,Z2749,Z2749⟩⟩,⟨⟨Z536,Z4140,(R Z7565 u64 64),Z536⟩,⟨Z1322,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1322,Z1322⟩,⟨(R u100 Z2067 100),(R (R Z5868 u63 63) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2883,Z6732,Z2883,Z2883⟩⟩,⟨⟨Z750,Z4356,(R (R Z7684 u64 64) u88 88),Z750⟩,⟨(R u60 Z1422 60),Z5292,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2318 109),(R Z6098 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,Z6876,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3635,(R (R Z7117 u64 64) u88 88),(R Z165 u36 36)⟩,⟨Z997,Z4923,Z997,Z997⟩,⟨(R u93 Z1580 93),Z5494,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2556 113),Z6392,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3861,Z7375,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1167,Z5062,Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R (R Z5704 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,Z6578,Z2776,Z2776⟩⟩,⟨⟨Z558,(R (R Z4186 u63 63) u127 127),Z7599,Z558⟩,⟨Z1349,Z5203,Z1349,Z1349⟩,⟨(R Z2157 u44 44),Z5980,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z2958 60),(R Z6767 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4426,Z7742,(R u16 (R u8 Z786 8) 16)⟩,⟨Z1444,Z5323,Z1444,Z1444⟩,⟨(R u45 Z2335 45),Z6138,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,Z6951,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,Z6996,(R u65 Z31 65)⟩,⟨Z894,Z4538,Z7809,Z894⟩,⟨(R u29 Z1480 29),Z5368,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2409 109),Z6194,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3690,Z7212,(R u8 Z263 8)⟩,⟨Z1030,Z4962,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6450 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z483,Z4060,(R Z7507 u88 88),Z483⟩,⟨Z1205,(R (R Z5114 u63 63) u127 127),Z1205,Z1205⟩,⟨Z1968,(R Z5791 u103 103),Z1968,Z1968⟩,⟨(R Z2835 u127 127),Z6654,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4254,(R Z7641 u88 88),(R u108 Z595 108)⟩,⟨Z1389,Z5230,Z1389,Z1389⟩,⟨(R u108 Z2225 108),Z6024,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6812,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,(R Z7041 u88 88),(R u65 Z66 65)⟩,⟨Z941,(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7851 u64 64),Z941⟩,⟨(R u93 Z1497 93),Z5404,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),(R Z6248 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3759,Z7280,(R u8 Z308 8)⟩,⟨Z1091,(R Z4994 u103 103),Z1091,Z1091⟩,⟨(R Z1786 u36 36),Z5601,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2682 49),(R Z6488 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z507,Z4116,Z7541,Z507⟩,⟨(R u29 Z1255 29),Z5142,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2030,Z2030⟩,⟨(R Z2861 u64 64),Z6704,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z671,Z4314,(R (R Z7666 u64 64) u88 88),Z671⟩,⟨Z1410,Z5264,Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z6068,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6833,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,Z7099,(R u65 Z115 65)⟩,⟨Z984,Z4905,Z984,Z984⟩,⟨(R u93 Z1531 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),Z6364,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3817,(R Z7340 u88 88),(R u8 Z356 8)⟩,⟨Z1139,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1139,Z1139⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5646 u63 63) u127 127),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2759,Z6538,Z2759,Z2759⟩⟩,⟨⟨Z543,Z4154,(R Z7570 u88 88),Z543⟩,⟨Z1329,(R (R Z5177 u63 63) u127 127),Z1329,Z1329⟩,⟨(R (R Z2080 u72 72) u103 103),Z5942,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2891 u88 88),Z6737,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z772 u80 80),Z4370,Z7695,(R Z772 u80 80)⟩,⟨(R u60 Z1426 60),Z5298,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3304,(R Z6883 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z181,Z3642,Z7148,Z181⟩,⟨Z1001,Z4930,Z1001,Z1001⟩,⟨(R u93 Z1591 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),(R Z6404 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3866,(R Z7391 u64 64),(R u8 Z372 8)⟩,⟨Z1172,Z5069,Z1172,Z1172⟩,⟨Z1930,(R (R Z5724 u63 63) u127 127),Z1930,Z1930⟩,⟨Z2780,Z6588,Z2780,Z2780⟩⟩,⟨⟨Z562,Z4196,(R Z7611 u64 64),Z562⟩,⟨Z1356,Z5208,Z1356,Z1356⟩,⟨(R u108 Z2174 108),Z5988,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2978,Z6776,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z790 16),Z4444,Z7760,(R u16 Z790 16)⟩,⟨Z1451,Z5334,Z1451,Z1451⟩,⟨(R u109 Z2356 109),Z6150,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,Z6963,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z6976 u88 88),(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z795 8) 16),(R (R Z4466 u63 63) u127 127),Z7771,(R u16 (R u8 Z795 8) 16)⟩,⟨(R Z1462 u124 124),Z5341,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2361 109),Z6160,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z194,Z3651,Z7168,Z194⟩,⟨Z1006,Z4940,Z1006,Z1006⟩,⟨(R Z1628 u64 64),Z5521,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2588 49),Z6418,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3876,Z7490,(R u65 Z434 65)⟩,⟨Z1191,Z5081,Z1191,Z1191⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨Z2785,Z6608,Z2785,Z2785⟩⟩,⟨⟨Z567,Z4212,(R Z7629 u64 64),Z567⟩,⟨Z1368,Z5217,Z1368,Z1368⟩,⟨Z2182,Z5998,Z2182,Z2182⟩,⟨(R Z2994 u124 124),Z6795,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z7012,(R u1 Z38 1)⟩,⟨Z921,Z4596,Z7815,Z921⟩,⟨(R u93 Z1486 93),Z5383,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6212,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z290,Z3716,(R Z7233 u88 88),Z290⟩,⟨Z1039,(R Z4971 u103 103),Z1039,Z1039⟩,⟨Z1712,(R (R Z5571 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u60 Z2633 60),(R Z6460 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z492,Z4078,Z7514,Z492⟩,⟨Z1212,Z5122,Z1212,Z1212⟩,⟨Z1973,(R (R Z5801 u63 63) u127 127),Z1973,Z1973⟩,⟨Z2840,Z6668,Z2840,Z2840⟩⟩,⟨⟨(R u108 Z606 108),Z4270,(R Z7649 u88 88),(R u108 Z606 108)⟩,⟨Z1394,Z5241,Z1394,Z1394⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6036,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u60 Z3054 60),(R Z6819 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,Z7066,(R u65 Z71 65)⟩,⟨Z962,(R (R Z4692 u63 63) u127 127),Z962,Z962⟩,⟨(R u29 Z1504 29),(R (R Z5417 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2514 113),Z6272,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z320,Z3765,(R Z7292 u64 64),Z320⟩,⟨Z1111,Z5005,Z1111,Z1111⟩,⟨(R u100 Z1801 100),Z5620,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2720 113),Z6496,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z4126,Z7553,Z512⟩,⟨(R u93 Z1293 93),Z5158,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2039 8),(R (R Z5849 u63 63) u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2868,(R Z6719 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z718 u80 80),Z4334,(R (R Z7677 u64 64) u88 88),(R Z718 u80 80)⟩,⟨Z1415,Z5281,Z1415,Z1415⟩,⟨(R u45 Z2310 45),Z6082,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3181 u64 64),Z6857,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R Z7108 u88 88),(R u65 Z126 65)⟩,⟨Z990,(R Z4913 u103 103),Z990,Z990⟩,⟨(R u93 Z1536 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2532 49),Z6372,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3827,Z7351,(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1145 u88 88),(R (R Z5050 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u100 Z1860 100),(R (R Z5662 u63 63) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2769,Z6552,Z2769,Z2769⟩⟩,⟨⟨Z548,Z4168,(R Z7576 u88 88),Z548⟩,⟨Z1337,Z5188,Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z5962,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),(R Z6747 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4402,Z7708,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u60 Z1431 60),(R (R Z5309 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2328 109),(R Z6124 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6905 u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R Z6980 u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4510 u63 63) u127 127),Z7792,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),Z5350,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2365 109),Z6170,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R Z7172 u64 64),(R u65 Z232 65)⟩,⟨Z1017,Z4947,Z1017,Z1017⟩,⟨(R Z1654 u88 88),Z5535,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2602 113),Z6430,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,Z7498,(R u65 Z447 65)⟩,⟨(R Z1197 u88 88),Z5093,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1956,(R (R Z5742 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2794,Z6614,Z2794,Z2794⟩⟩,⟨⟨Z573,Z4234,(R Z7633 u88 88),Z573⟩,⟨Z1380,Z5222,Z1380,Z1380⟩,⟨Z2209,Z6010,Z2209,Z2209⟩,⟨(R Z2998 u124 124),Z6803,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,Z7022,(R u1 Z43 1)⟩,⟨Z927,Z4614,Z7835,Z927⟩,⟨(R u93 Z1490 93),(R (R Z5389 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2473 108),(R Z6230 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z294 u72 72),Z3733,Z7240,(R Z294 u72 72)⟩,⟨(R u29 Z1044 29),Z4979,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1736 u36 36),Z5579,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2664 100),(R Z6472 u88 88),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z499,Z4094,Z7523,Z499⟩,⟨Z1216,Z5131,Z1216,Z1216⟩,⟨Z1978,(R (R Z5813 u63 63) u127 127),Z1978,Z1978⟩,⟨Z2846,Z6678,Z2846,Z2846⟩⟩,⟨⟨Z618,Z4294,(R Z7657 u88 88),Z618⟩,⟨Z1402,Z5247,Z1402,Z1402⟩,⟨(R u108 Z2281 108),(R Z6054 u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6824 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,Z7086,(R u1 Z91 1)⟩,⟨Z970,(R (R Z4708 u63 63) u127 127),Z970,Z970⟩,⟨(R u29 Z1508 29),Z5427,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2518 113),(R Z6292 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3794,Z7323,(R (R Z348 u72 72) u103 103)⟩,⟨Z1118,(R (R Z5011 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u100 Z1847 100),(R Z5627 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2737,Z6516,Z2737,Z2737⟩⟩,⟨⟨Z531,Z4134,Z7559,Z531⟩,⟨Z1309,(R (R Z5164 u63 63) u127 127),Z1309,Z1309⟩,⟨(R u8 Z2046 8),(R (R Z5859 u63 63) u127 127),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2874,Z6728,Z2874,Z2874⟩⟩,⟨⟨Z722,Z4344,(R (R Z7681 u64 64) u88 88),Z722⟩,⟨Z1419,(R Z5288 u103 103),Z1419,Z1419⟩,⟨(R u109 Z2315 109),Z6092,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3196,Z6861,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z7114 u88 88),(R u65 Z130 65)⟩,⟨Z994,Z4919,Z994,Z994⟩,⟨(R u29 Z1564 29),(R Z5483 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),Z6384,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3854,Z7366,(R u8 Z365 8)⟩,⟨Z1155,Z5059,Z1155,Z1155⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5692 u63 63) u127 127),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2773,(R Z6566 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z555,Z4176,(R Z7587 u64 64),Z555⟩,⟨Z1346,Z5197,Z1346,Z1346⟩,⟨Z2145,Z5974,Z2145,Z2145⟩,⟨Z2942,Z6762,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z783 16),Z4416,Z7721,(R u16 Z783 16)⟩,⟨Z1440,Z5316,Z1440,Z1440⟩,⟨(R u45 Z2332 45),Z6132,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3316 u124 124),Z6930,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,Z6989,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4528,Z7804,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1473 29),(R (R Z5362 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),(R Z6186 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z247,Z3686,(R Z7187 u64 64),Z247⟩,⟨Z1024,Z4953,Z1024,Z1024⟩,⟨(R (R Z1658 u80 80) u88 88),Z5554,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z6440,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z472,Z4054,(R Z7503 u88 88),Z472⟩,⟨Z1202,Z5104,Z1202,Z1202⟩,⟨Z1963,(R (R Z5752 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2817,Z6624,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z582 16),Z4248,(R Z7638 u88 88),(R u16 Z582 16)⟩,⟨Z1384,(R Z5227 u103 103),Z1384,Z1384⟩,⟨(R u108 Z2222 108),Z6018,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u60 Z3009 60),Z6807,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R Z7030 u64 64),(R u65 Z63 65)⟩,⟨Z933,(R Z4628 u103 103),Z7844,Z933⟩,⟨(R u93 Z1494 93),Z5399,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R Z6245 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z298,Z3739,(R Z7256 u64 64),Z298⟩,⟨(R u93 Z1077 93),Z4986,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,Z5587,Z1756,Z1756⟩,⟨(R u100 Z2673 100),(R Z6480 u88 88),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z503,Z4106,Z7533,Z503⟩,⟨(R u8 Z1221 8),(R (R Z5137 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1996,(R Z5828 u103 103),Z1996,Z1996⟩,⟨Z2853,Z6695,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4308,(R Z7663 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1407,(R Z5260 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6062,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3105,(R (R Z6828 u64 64) u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3585,(R Z7094 u64 64),(R u1 Z102 1)⟩,⟨Z980,(R (R Z4730 u63 63) u127 127),Z980,Z980⟩,⟨(R u93 Z1528 93),Z5438,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),(R Z6356 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3800,(R Z7335 u88 88),(R Z352 u103 103)⟩,⟨Z1128,(R (R Z5028 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5637 u63 63) u127 127),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2750,(R Z6532 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z539,Z4144,(R Z7567 u88 88),Z539⟩,⟨Z1323,Z5173,Z1323,Z1323⟩,⟨(R u100 Z2068 100),(R (R Z5871 u63 63) u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2888 u88 88),Z6734,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z767,Z4362,(R Z7685 u88 88),Z767⟩,⟨(R u60 Z1423 60),Z5293,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2319 109),(R Z6099 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,Z6879,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z175,Z3637,Z7120,Z175⟩,⟨Z998,Z4924,Z998,Z998⟩,⟨(R u93 Z1581 93),Z5495,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),(R Z6398 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3862,(R Z7376 u64 64),(R u8 Z369 8)⟩,⟨Z1169,Z5064,Z1169,Z1169⟩,⟨(R u109 Z1906 109),(R (R Z5707 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,Z6580,Z2777,Z2777⟩⟩,⟨⟨Z559,(R (R Z4188 u63 63) u127 127),Z7606,Z559⟩,⟨Z1353,Z5204,Z1353,Z1353⟩,⟨(R Z2159 u44 44),(R Z5982 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2959 60),Z6770,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z787 16),Z4434,Z7743,(R u16 Z787 16)⟩,⟨Z1445,(R (R Z5326 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u45 Z2336 45),Z6140,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3331,Z6954,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3489,(R Z7000 u64 64),(R u65 Z32 65)⟩,⟨Z906,Z4546,Z7810,Z906⟩,⟨(R u29 Z1481 29),Z5369,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2412 109),Z6196,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z267,Z3691,(R Z7214 u64 64),Z267⟩,⟨Z1031,(R (R Z4965 u63 63) u127 127),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5561 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6452 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z486,Z4062,(R Z7508 u88 88),Z486⟩,⟨(R u8 Z1207 8),Z5115,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1969,(R Z5792 u103 103),Z1969,Z1969⟩,⟨(R Z2836 u103 103),Z6656,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z599,Z4258,(R (R Z7642 u64 64) u88 88),Z599⟩,⟨Z1390,Z5231,Z1390,Z1390⟩,⟨Z2235,(R Z6026 u64 64),Z2235,Z2235⟩,⟨(R (R Z3048 u124 124) u127 127),Z6815,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,Z7050,(R u65 Z67 65)⟩,⟨Z957,Z4656,(R Z7852 u64 64),Z957⟩,⟨(R u93 Z1498 93),(R (R Z5407 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),Z6252,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3760,(R Z7282 u64 64),(R u8 Z309 8)⟩,⟨Z1095,Z4997,Z1095,Z1095⟩,⟨(R Z1787 u36 36),Z5603,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2708 113),(R (R Z6489 u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z508,(R (R Z4118 u63 63) u127 127),Z7542,Z508⟩,⟨(R u93 Z1281 93),Z5143,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,(R (R Z5842 u63 63) u127 127),Z2032,Z2032⟩,⟨(R Z2864 u64 64),(R Z6706 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4316,(R Z7673 u88 88),(R u16 Z682 16)⟩,⟨Z1411,Z5266,Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z6070,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6835,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,Z7101,(R u65 Z116 65)⟩,⟨Z985,Z4906,Z985,Z985⟩,⟨(R u93 Z1532 93),Z5449,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2528 49),Z6368,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3821,(R Z7341 u88 88),(R u8 Z357 8)⟩,⟨Z1140,Z5037,Z1140,Z1140⟩,⟨(R u100 Z1856 100),Z5648,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2762,Z6540,Z2762,Z2762⟩⟩,⟨⟨Z544,Z4156,(R Z7572 u88 88),Z544⟩,⟨Z1330,Z5178,Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z5954,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2892 u88 88),Z6740,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z773 u80 80),Z4374,(R Z7696 u64 64),(R Z773 u80 80)⟩,⟨Z1427,(R (R Z5302 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u109 Z2323 109),Z6116,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3305,(R Z6889 u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3644,Z7149,(R u100 Z182 100)⟩,⟨Z1002,Z4932,Z1002,Z1002⟩,⟨(R u93 Z1593 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),Z6408,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3868,Z7393,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1173,Z5071,Z1173,Z1173⟩,⟨Z1931,(R Z5727 u103 103),Z1931,Z1931⟩,⟨Z2781,Z6592,Z2781,Z2781⟩⟩,⟨⟨Z563,Z4198,(R Z7622 u64 64),Z563⟩,⟨Z1357,Z5211,Z1357,Z1357⟩,⟨(R u108 Z2175 108),Z5990,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2979,Z6777,Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4450,Z7761,(R u16 (R u8 Z791 8) 16)⟩,⟨Z1453,Z5335,Z1453,Z1453⟩,⟨(R u109 Z2357 109),Z6152,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3341,Z6966,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35069 ok35069)
