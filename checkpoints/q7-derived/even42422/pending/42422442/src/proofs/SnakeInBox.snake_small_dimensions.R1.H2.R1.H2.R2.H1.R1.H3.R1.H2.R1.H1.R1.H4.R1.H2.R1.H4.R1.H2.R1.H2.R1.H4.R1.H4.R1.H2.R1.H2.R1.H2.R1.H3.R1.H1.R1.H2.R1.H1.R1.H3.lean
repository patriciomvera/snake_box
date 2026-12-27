import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s11302 : Store4 := (node (node (node (node (node (lf 57349) (lf 12282405043) (lf 15906726059) (lf 118757322850326)) (node (lf 94568470126724) (lf 2056371) (lf 901182) (lf 94568470126724)) (node (lf 100615985488007) (lf 1630345) (lf 95668115193886) (lf 100615985488007)) (node (lf 100067236438150) (lf 1810635) (lf 16846340214) (lf 100067236438150))) (node (node (lf 9463472261) (lf 103916265447589) (lf 7315726385) (lf 135253218738246)) (node (lf 3288440841) (lf 4362592303) (lf 3326245) (lf 3288440841)) (node (lf 48932092846101) (lf 1958087) (lf 1753174) (lf 48932092846101)) (node (lf 3984712917445207425036) (lf 1594336947366314084) (lf 1130534360165761072) (lf 3984712917445207425036))) (node (node (lf 2617434119) (lf 101717107957911) (lf 7986798679) (lf 2617434119)) (node (lf 99516339626131) (lf 35738289143856) (lf 3318163) (lf 99516339626131)) (node (lf 15944663597068) (lf 522465940991524932) (lf 1130500272620437512) (lf 15944663597068)) (node (lf 8707709976289488437388) (lf 15906709733) (lf 1130533262130511942) (lf 8707709976289488437388))) (node (node (lf 10268778631) (lf 106115288703129) (lf 16577667257) (lf 10268778631)) (node (lf 1237015) (lf 15369543813) (lf 1245208) (lf 1237015)) (node (lf 1315106070263537668) (lf 9076798002144061472918) (lf 1130494775867523092) (lf 1315106070263537668)) (node (lf 131403384938639) (lf 7986798631) (lf 101164197019656) (lf 131403384938639)))) (node (node (node (lf 1204357) (lf 1089971177462849682) (lf 130307833233580) (lf 135250937036836)) (node (lf 3154370575) (lf 4362575901) (lf 3293443) (lf 3154370575)) (node (lf 6715326495144419672198) (lf 1613961) (lf 98966650126366) (lf 6715326495144419672198)) (node (lf 1035927981531652230) (lf 1728715) (lf 1130511269750145062) (lf 1035927981531652230))) (node (node (lf 10000375941) (lf 134702322458773) (lf 7986913395) (lf 135255500439656)) (node (lf 1543675923) (lf 516151) (lf 3350935) (lf 1543675923)) (node (lf 101715094462601) (lf 14966907023) (lf 116559775957036) (lf 101715094462601)) (node (lf 130304007577771) (lf 1990887) (lf 1130522266074546232) (lf 130304007577771))) (node (node (lf 10134560903) (lf 9076653869361651925158) (lf 16577880247) (lf 10134560903)) (node (lf 99516339658901) (lf 106115557171377) (lf 3211625) (lf 99516339658901)) (node (lf 121506572181645) (lf 9003002018649834406036) (lf 1130531058946473992) (lf 121506572181645)) (node (lf 34637770711055) (lf 15906676901) (lf 1130534362850115672) (lf 34637770711055))) (node (node (lf 13624254603) (lf 864792845495992472) (lf 16443580601) (lf 13624254603)) (node (lf 84023517438318590189256710) (lf 179226167271430) (lf 7084261378811794538524) (lf 84023517438318590189256710)) (node (lf 125906229436549) (lf 48934106603545) (lf 1130538756333289492) (lf 125906229436549)) (node (lf 8781505959233624260750) (lf 15638257831) (lf 129751768203276) (lf 8781505959233624260750)))) (node (node (node (lf 80273610948740) (lf 31339638464533) (lf 909419) (lf 135251742343216)) (node (lf 11745222795) (lf 12953559221) (lf 3293449) (lf 11745222795)) (node (lf 1253401) (lf 1044953874094915720) (lf 116558836432926) (lf 1253401)) (node (lf 15772000427) (lf 9224371956932425629850) (lf 1130533259983028262) (lf 15772000427))) (node (node (lf 13221666949) (lf 9002839869819446395028) (lf 2007157) (lf 17181818990)) (node (lf 7748434236364146507923) (lf 12953575607) (lf 3293509) (lf 7748434236364146507923)) (node (lf 972878684850667656) (lf 16309199059) (lf 116559910174766) (lf 972878684850667656)) (node (lf 103915728511117) (lf 7852597349) (lf 1130538758749208632) (lf 103915728511117))) (node (node (lf 13355835527) (lf 1515577) (lf 1112522164304265398) (lf 13355835527)) (node (lf 99516339626117) (lf 1153027620231151792) (lf 3195253) (lf 99516339626117)) (node (lf 17044175241230) (lf 65426915254343) (lf 140754333794312) (lf 17044175241230)) (node (lf 97318524510375) (lf 9003074085041038983332) (lf 1130533264412213352) (lf 97318524510375))) (node (node (lf 3020136461) (lf 1564861) (lf 1153056760913527000) (lf 3020136461)) (node (lf 87421443301511) (lf 1761479) (lf 1277980) (lf 87421443301511)) (node (lf 125356406513796) (lf 14564384981) (lf 16845930564) (lf 125356406513796)) (node (lf 4362477613) (lf 16577781927) (lf 17181032462) (lf 4362477613)))) (node (node (node (lf 4630585349) (lf 101716973740197) (lf 16040911023) (lf 17181376568)) (node (lf 11745353871) (lf 12685058205) (lf 3277079) (lf 11745353871)) (node (lf 48929945346057) (lf 1663115) (lf 1474612) (lf 48929945346057)) (node (lf 1417261) (lf 14967038111) (lf 1130512369932877872) (lf 1417261))) (node (node (lf 2617319431) (lf 31339772698647) (lf 16443416757) (lf 2617319431)) (node (lf 46732801155093) (lf 12819292319) (lf 3260743) (lf 46732801155093)) (node (lf 1286299) (lf 64327403610181) (lf 116560447045686) (lf 1286299)) (node (lf 8707709976289488486564) (lf 7315693605) (lf 1130538759554515012) (lf 8707709976289488486564))) (node (node (lf 7305658333200028598407) (lf 101717107974297) (lf 17249001705) (lf 7305658333200028598407)) (node (lf 7822230220957885309074) (lf 6778691653) (lf 7084261376612771282968) (lf 7822230220957885309074)) (node (lf 999886538786652302) (lf 9076798002144061571270) (lf 1130522263255973902) (lf 999886538786652302)) (node (lf 97318524477583) (lf 7047274535) (lf 1130537662727225452) (lf 97318524477583))) (node (node (lf 95118293049477) (lf 1564851) (lf 1153055660596461752) (lf 95118293049477)) (node (lf 118209782161559) (lf 14430036103) (lf 98966515908636) (lf 118209782161559)) (node (lf 1324114369164140550) (lf 14564368537) (lf 16846274670) (lf 1324114369164140550)) (node (lf 106114751783085) (lf 1908967) (lf 134150351650836) (lf 106114751783085))))) (node (node (node (node (lf 1161938600137375748) (lf 12148170899) (lf 1941613) (lf 135249997512726)) (node (lf 1171471) (lf 9224227824150015983770) (lf 2105536) (lf 1171471)) (node (lf 118208171532423) (lf 15638143175) (lf 105563719991326) (lf 118208171532423)) (node (lf 126456052433063) (lf 2056413) (lf 2097307) (lf 126456052433063))) (node (node (lf 10000343173) (lf 101716973625493) (lf 7382859824) (lf 17181491270)) (node (lf 3221340172) (lf 4362592287) (lf 3162407) (lf 3221340172)) (node (lf 48932092846089) (lf 1630351) (lf 95669054717996) (lf 48932092846089)) (node (lf 3984766962290204639244) (lf 1892581) (lf 140754334122032) (lf 3984766962290204639244))) (node (node (lf 4764917767) (lf 105015777091751) (lf 7986667575) (lf 4764917767)) (node (lf 117108525670547) (lf 35738289111088) (lf 3162467) (lf 117108525670547)) (node (lf 32987295203348) (lf 522465940991524884) (lf 1130504670667014152) (lf 32987295203348)) (node (lf 1433647) (lf 16443580645) (lf 1130534361642156102) (lf 1433647))) (node (node (lf 10268778629) (lf 12953526453) (lf 17248985321) (lf 10268778629)) (node (lf 47830836387863) (lf 125358554259588) (lf 7084333434206809341976) (lf 47830836387863)) (node (lf 10773348927599370608644) (lf 9076798001593970114710) (lf 1130511268542185492) (lf 10773348927599370608644)) (node (lf 8781442908838841073806) (lf 6912794663) (lf 118756383326216) (lf 8781442908838841073806)))) (node (node (node (lf 1138823) (lf 1482805) (lf 15906717868) (lf 17181212708)) (node (lf 9961448981879698046982) (lf 4094074925) (lf 3350935) (lf 9961448981879698046982)) (node (lf 7895918115861830975622) (lf 1908953) (lf 100066161770526) (lf 7895918115861830975622)) (node (lf 3154485291) (lf 2056403) (lf 1130512369261789222) (lf 3154485291))) (node (node (lf 11074117765) (lf 6936804533563976614036) (lf 7852679219) (lf 17181769832)) (node (lf 10134659219) (lf 4228243487) (lf 3178821) (lf 10134659219)) (node (lf 828746454143238280) (lf 1071978770662473870) (lf 98967723868206) (lf 828746454143238280)) (node (lf 103915728511141) (lf 133056612319460) (lf 1130531062167699512) (lf 103915728511141))) (node (node (lf 11208302727) (lf 9076653869361651925142) (lf 16577781975) (lf 11208302727)) (node (lf 117108525703317) (lf 141300197695665) (lf 3309929) (lf 117108525703317)) (node (lf 846763051944411276) (lf 9002984002601856041108) (lf 1130534357481406472) (lf 846763051944411276)) (node (lf 61027123585063) (lf 16443547845) (lf 1130537661385048152) (lf 61027123585063))) (node (node (lf 11476787339) (lf 516157) (lf 17248886969) (lf 11476787339)) (node (lf 87421443301523) (lf 179227241013254) (lf 86871887822876) (lf 87421443301523)) (node (lf 98967590576260) (lf 5973385241) (lf 1130511268676403222) (lf 98967590576260)) (node (lf 1450033) (lf 16577847527) (lf 135249326424076) (lf 1450033)))) (node (node (node (lf 872488965) (lf 64325255864357) (lf 909415) (lf 17181311024)) (node (lf 96217938911367) (lf 12953559213) (lf 3326217) (lf 96217938911367)) (node (lf 13745439023113) (lf 1663051) (lf 1409068) (lf 13745439023113)) (node (lf 11745452171) (lf 14832803997) (lf 1130534359494672422) (lf 11745452171))) (node (node (lf 13221798021) (lf 9002857884217955877012) (lf 13724904574675183108148) (lf 135256305746036)) (node (lf 1220629) (lf 12953575599) (lf 3342661) (lf 1220629)) (node (lf 972878684850651272) (lf 16309215443) (lf 100067638165556) (lf 972878684850651272)) (node (lf 130304007577741) (lf 7047258181) (lf 1130522266879852612) (lf 130304007577741))) (node (node (lf 11208417415) (lf 35737953558553) (lf 17249001717) (lf 11208417415)) (node (lf 117108525670533) (lf 1153027620231119024) (lf 3277175) (lf 117108525670533)) (node (lf 34086941048854) (lf 48934106488855) (lf 1130522263121756172) (lf 34086941048854)) (node (lf 97318524510351) (lf 1892455) (lf 1130534363923857512) (lf 97318524510351))) (node (node (lf 237581) (lf 1548467) (lf 1153056760913395896) (lf 237581)) (node (lf 118208171548823) (lf 1630343) (lf 6715389547731715719196) (lf 118208171548823)) (node (lf 1368103) (lf 1777879) (lf 16845946950) (lf 1368103)) (node (lf 4362477613) (lf 15503777959) (lf 101165002326036) (lf 4362477613)))) (node (node (node (lf 2483200005) (lf 99517816152213) (lf 131407344877742) (lf 134153572876356)) (node (lf 783713206178758790) (lf 12684992669) (lf 3178789) (lf 783713206178758790)) (node (lf 48932092846103) (lf 7315431437) (lf 1490998) (lf 48932092846103)) (node (lf 59926403964965) (lf 1826975) (lf 1130522265537675312) (lf 59926403964965))) (node (node (lf 4764803079) (lf 65424767508519) (lf 1103514964915290292) (lf 4764803079)) (node (lf 83418980840614172431630340) (lf 12819226783) (lf 3293511) (lf 83418980840614172431630340)) (node (lf 1302683) (lf 48933972254741) (lf 1130481580922486792) (lf 1302683)) (node (lf 8707655931444491223180) (lf 7852564549) (lf 140754334285892) (lf 8707655931444491223180))) (node (node (lf 1122313) (lf 12416639157) (lf 17249001689) (lf 1122313)) (node (lf 7822230218758660702340) (lf 5704818693) (lf 86871619387416) (lf 7822230218758660702340)) (node (lf 999903581552459926) (lf 8191327264458147414166) (lf 1130531059349127182) (lf 999903581552459926)) (node (lf 131403519221927) (lf 7449927751) (lf 140754334613612) (lf 131403519221927))) (node (node (lf 85771370446980) (lf 1564843) (lf 2056435) (lf 85771370446980)) (node (lf 100615985488019) (lf 1630405) (lf 100066027552796) (lf 100615985488019)) (node (lf 10847144912193109417990) (lf 1777817) (lf 16846323828) (lf 10847144912193109417990)) (node (lf 11879694508) (lf 1908965) (lf 135249863294996) (lf 11879694508))))) (node (node (node (node (lf 1106053) (lf 16308936883) (lf 892973) (lf 17181098006)) (node (lf 2080497675) (lf 4362575925) (lf 3187075) (lf 2080497675)) (node (lf 118209782210711) (lf 1777861) (lf 1294366) (lf 118209782210711)) (node (lf 126455515504774) (lf 1827027) (lf 2097403) (lf 126455515504774))) (node (node (lf 11074084997) (lf 134702591025317) (lf 7382827056) (lf 135254426697816)) (node (lf 3221340168) (lf 532543) (lf 3309863) (lf 3221340168)) (node (lf 84122774184073) (lf 1958031) (lf 98967589650476) (lf 84122774184073)) (node (lf 97318390292645) (lf 1925349) (lf 1130511270958104632) (lf 97318390292645))) (node (node (lf 4765048839) (lf 101717107859607) (lf 13798700558169410289718) (lf 4765048839)) (node (lf 117110136283283) (lf 35738154893360) (lf 3309923) (lf 117110136283283)) (node (lf 32987295203340) (lf 134704470204565) (lf 1130512367248523272) (lf 32987295203340)) (node (lf 26941189316623) (lf 15638241445) (lf 1130531064315183192) (lf 26941189316623))) (node (node (lf 83572078723204) (lf 12416622745) (lf 17248985305) (lf 83572078723204)) (node (lf 47830836371475) (lf 1630279) (lf 95667712540696) (lf 47830836371475)) (node (lf 99517413499013) (lf 1777753) (lf 1130522263658627092) (lf 99517413499013)) (node (lf 8781505959783715651726) (lf 16577798375) (lf 135249057988616) (lf 8781505959783715651726)))) (node (node (node (lf 1204359) (lf 31339638579237) (lf 15906668716) (lf 135251071254566)) (node (lf 96217938911371) (lf 4094074909) (lf 3178761) (lf 96217938911371)) (node (lf 7896026202252887867526) (lf 1777801) (lf 7822284265248361283614) (lf 7896026202252887867526)) (node (lf 11745468587) (lf 1728667) (lf 1130522264866586662) (lf 11745468587))) (node (node (lf 13221601413) (lf 9002857885867424759972) (lf 16309182643) (lf 135255768875116)) (node (lf 12013707411) (lf 516143) (lf 3195205) (lf 12013707411)) (node (lf 972878684850667668) (lf 5839167571) (lf 100067235512366) (lf 972878684850667668)) (node (lf 97318390243469) (lf 1876069) (lf 1130534360702631992) (lf 97318390243469))) (node (node (lf 10134610055) (lf 9076626847213796245654) (lf 16577781943) (lf 10134610055)) (node (lf 99516071190661) (lf 869299194305118384) (lf 3342697) (lf 99516071190661)) (node (lf 990895282651873428) (lf 9003002018649834291348) (lf 1130537656016338952) (lf 990895282651873428)) (node (lf 61026049777679) (lf 16443547813) (lf 1130538760896692312) (lf 61026049777679))) (node (node (lf 7453250302387237781643) (lf 499755) (lf 17248755897) (lf 7453250302387237781643)) (node (lf 100615582834835) (lf 1468229559387742214) (lf 98966515908636) (lf 100615582834835)) (node (lf 125356406571173) (lf 1549287205854937112) (lf 1130522263792844822) (lf 125356406571173)) (node (lf 4362477615) (lf 16040911047) (lf 17181016076) (lf 4362477615)))) (node (node (node (lf 1409359877) (lf 64325255864341) (lf 909359) (lf 118759604551736)) (node (lf 10671480967) (lf 12953559197) (lf 3326223) (lf 10671480967)) (node (lf 48929945346069) (lf 614411) (lf 1425454) (lf 48929945346069)) (node (lf 15772016811) (lf 14832795804) (lf 140754334040102) (lf 15772016811))) (node (node (lf 1006706695) (lf 9002857885867424645268) (lf 16443662517) (lf 17181868148)) (node (lf 29139004497941) (lf 12953575583) (lf 3162439) (lf 29139004497941)) (node (lf 237595) (lf 14430134419) (lf 105565196386356) (lf 237595)) (node (lf 130303739076749) (lf 7047258149) (lf 1130534361507938372) (lf 130303739076749))) (node (node (lf 13355901063) (lf 35737953542169) (lf 16577896665) (lf 13355901063)) (node (lf 117110136348821) (lf 1153027620096901296) (lf 3187075) (lf 117110136348821)) (node (lf 34086941048846) (lf 65426915254295) (lf 1130531059214909452) (lf 34086941048846)) (node (lf 131403519221931) (lf 7449944167) (lf 140754334580840) (lf 131403519221931))) (node (node (lf 368653) (lf 1548459) (lf 1108019664322756792) (lf 368653)) (node (lf 100615582834823) (lf 14430036103) (lf 94568469331996) (lf 100615582834823)) (node (lf 1324087980348203014) (lf 14564384921) (lf 16846225512) (lf 1324087980348203014)) (node (lf 401453) (lf 1908841) (lf 107762072190996) (lf 401453)))) (node (node (node (lf 4630683653) (lf 134702322573477) (lf 7449976937) (lf 135253084520516)) (node (lf 1006739465) (lf 1564735) (lf 3195173) (lf 1006739465)) (node (lf 31337759285257) (lf 4966613004) (lf 1572928) (lf 31337759285257)) (node (lf 59926672416805) (lf 843877) (lf 1130531061630828592) (lf 59926672416805))) (node (node (lf 2617368583) (lf 65424767508503) (lf 2023543) (lf 2617368583)) (node (lf 86321931657363) (lf 1581121) (lf 3342663) (lf 86321931657363)) (node (lf 1269907) (lf 64327403610133) (lf 1130485978969063432) (lf 1269907)) (node (lf 8707709976289488486540) (lf 7852564517) (lf 1130522267014070342) (lf 8707709976289488486540))) (node (node (lf 1677795335) (lf 12953526455) (lf 17249001657) (lf 1677795335)) (node (lf 7822230220957683957892) (lf 1459221260487139332) (lf 95667712540696) (lf 7822230220957683957892)) (node (lf 999903581552459918) (lf 9076798002144061571222) (lf 1130534357884059662) (lf 999903581552459918)) (node (lf 105015240155279) (lf 7449927719) (lf 140754334629998) (lf 105015240155279))) (node (node (lf 94567463469188) (lf 2056383) (lf 2056427) (lf 94567463469188)) (node (lf 118208171532435) (lf 1777863) (lf 105563585773596) (lf 118208171532435)) (node (lf 100617059360903) (lf 1827037) (lf 16509747227) (lf 100617059360903)) (node (lf 12886352046) (lf 7449976939) (lf 17181081620) (lf 12886352046))))) (node (node (node (node (lf 1138821) (lf 12282388627) (lf 15906717924) (lf 118758262374436)) (node (lf 2080497671) (lf 4362575917) (lf 3285391) (lf 2080497671)) (node (lf 118209782145159) (lf 1908933) (lf 94568603549726) (lf 118209782145159)) (node (lf 126456052375686) (lf 1827019) (lf 1130504672680280102) (lf 126456052375686))) (node (node (lf 13221568645) (lf 103915996881045) (lf 7248609328) (lf 17181638744)) (node (lf 3221323784) (lf 4228309023) (lf 3326247) (lf 3221323784)) (node (lf 101715094462613) (lf 13624729743) (lf 100067101294636) (lf 101715094462613)) (node (lf 97318390292621) (lf 1925351) (lf 1130512370469748792) (lf 97318390292621))) (node (node (lf 9597689991) (lf 135801968320663) (lf 16577880279) (lf 9597689991)) (node (lf 86321931657349) (lf 141300197744817) (lf 3178857) (lf 86321931657349)) (node (lf 103914386137229) (lf 9003002018649834406084) (lf 1130522262853320712) (lf 103914386137229)) (node (lf 61026184060967) (lf 16443613413) (lf 1130533263338471512) (lf 61026184060967))) (node (node (lf 9597722763) (lf 12953526425) (lf 16443580633) (lf 9597722763)) (node (lf 47832447049751) (lf 179227241136199) (lf 98966247473176) (lf 47832447049751)) (node (lf 125906229502117) (lf 5973401685) (lf 1130537656821645332) (lf 125906229502117)) (node (lf 8781505959783715618958) (lf 15638257863) (lf 17180983304) (lf 8781505959783715618958)))) (node (node (node (lf 1204363) (lf 33538930286629) (lf 1957999) (lf 17181229094)) (node (lf 10671480971) (lf 4094009373) (lf 3211529) (lf 10671480971)) (node (lf 7896026205551422750854) (lf 1908873) (lf 105563719991326) (lf 7896026205551422750854)) (node (lf 11611234443) (lf 2056395) (lf 1130531060959739942) (lf 11611234443))) (node (node (lf 11074183301) (lf 9002857885867424759956) (lf 9224480056519836713138) (lf 135255903092846)) (node (lf 12013723795) (lf 516127) (lf 3260741) (lf 12013723795)) (node (lf 7969822186296669536392) (lf 14430150867) (lf 7822284274044454305838) (lf 7969822186296669536392)) (node (lf 130304007577765) (lf 7315726437) (lf 1130537659237564472) (lf 130304007577765))) (node (node (lf 11208351879) (lf 9076653869361651826838) (lf 16577650871) (lf 11208351879)) (node (lf 117110136316053) (lf 1153027620231151800) (lf 3285391) (lf 117110136316053)) (node (lf 990895282651873420) (lf 1761367) (lf 1130538755527983112) (lf 990895282651873420)) (node (lf 2287612463763440320526) (lf 15369543845) (lf 140754334449752) (lf 2287612463763440320526))) (node (node (lf 1155085) (lf 279256165601591322) (lf 15638143161) (lf 1155085)) (node (lf 118207768879251) (lf 1468229559387742214) (lf 116558702215196) (lf 118207768879251)) (node (lf 125355869642884) (lf 14564384981) (lf 1130537656955863062) (lf 125355869642884)) (node (lf 401455) (lf 16040911015) (lf 135249460641806) (lf 401455)))) (node (node (node (lf 2483101701) (lf 64324987297813) (lf 16040943791) (lf 135252279214136)) (node (lf 11745222791) (lf 12685058221) (lf 3277077) (lf 11745222791)) (node (lf 31337759301641) (lf 1925323) (lf 116560312827956) (lf 31337759301641)) (node (lf 1053937981860438154) (lf 1827031) (lf 1130511270421233712) (lf 1053937981860438154))) (node (node (lf 1543577607) (lf 1499191) (lf 16443547829) (lf 17181884534)) (node (lf 46731190542357) (lf 12819292335) (lf 3211591) (lf 46731190542357)) (node (lf 253979) (lf 1744981) (lf 105565330604086) (lf 253979)) (node (lf 6936768500368374268044) (lf 7315693637) (lf 1130537660042870852) (lf 6936768500368374268044))) (node (node (lf 13356032135) (lf 106115288719541) (lf 16577896633) (lf 13356032135)) (node (lf 6641530511650192507012) (lf 1613893) (lf 3219847) (lf 6641530511650192507012)) (node (lf 855771350710796430) (lf 135804116164759) (lf 140754333827084) (lf 855771350710796430)) (node (lf 105015240155303) (lf 7047274567) (lf 1130534364192292972) (lf 105015240155303))) (node (node (lf 95118293049483) (lf 2056381) (lf 1153056760108089528) (lf 95118293049483)) (node (lf 118207768879239) (lf 15503909063) (lf 95667980976156) (lf 118207768879239)) (node (lf 1324114368627269638) (lf 14564384921) (lf 16846258284) (lf 1324114368627269638)) (node (lf 532529) (lf 197919140266084) (lf 118757188632596) (lf 532529)))) (node (node (node (lf 4630814725) (lf 134702322573461) (lf 7449944113) (lf 17181474884)) (node (lf 3288457225) (lf 4362592311) (lf 3309861) (lf 3288457225)) (node (lf 48929945329673) (lf 7248363532) (lf 1736788) (lf 48929945329673)) (node (lf 59926403915789) (lf 942181) (lf 1130533260654116912) (lf 59926403915789))) (node (node (lf 4764852231) (lf 101717107957927) (lf 7986896983) (lf 4764852231)) (node (lf 99516071190675) (lf 35738289143864) (lf 3277145) (lf 99516071190675)) (node (lf 1269899) (lf 64327135043605) (lf 1130494775062216712) (lf 1269899)) (node (lf 8707709974640019669132) (lf 6778560549) (lf 1130531063107223622) (lf 8707709974640019669132))) (node (node (lf 1188963496369373188) (lf 12416639129) (lf 16577798329) (lf 1188963496369373188)) (node (lf 7822230220957885309060) (lf 14295801989) (lf 98966247473176) (lf 7822230220957885309060)) (node (lf 1315106069726666756) (lf 9076770979996205891734) (lf 1130485979774369812) (lf 1315106069726666756)) (node (lf 131404458762415) (lf 7986798663) (lf 81372987424776) (lf 131404458762415))) (node (node (lf 94568470126730) (lf 1466539) (lf 966718) (lf 94568470126730)) (node (lf 118209782145171) (lf 1908935) (lf 116558702215196) (lf 118209782145171)) (node (lf 127005875364007) (lf 1810643) (lf 16510050422) (lf 127005875364007)) (node (lf 12886352044) (lf 16040960235) (lf 108861718052886) (lf 12886352044))))))
set_option maxRecDepth 524288 in
private def p11302 : Prog := (q (q (ReplayFast.packedGroup 6 0x1142624155808a055224fc33f042e1a5a248c01f077e057a0dac1b5023a124424f44c587c613120dac3bf0d4505be015816e82db06bc0b6416f879206d40b744ad895a1a32354c11906a61aa2368c34f05df00ec17746cf80761b36091805e8d9700e411146c981fa040c008410585720e64082815a8d8f0e64079815883470e64079815a8343068c13681a08d8b020c1954693872e1a4c19546c386de191c147c43d0ce901c614780710289079e1cb82f90655078e0f3827b03c51af614c86bc81630cd405846c1855e120235fc31900d91af6064814a8d770914029815c8c9f020c32746b9854a11fa20ac41509010b4614981f905a11ade197835a8d6b033c117405580aa0572359c2b104ba0b3a09ac0b502691ac606a82c285a30acc16846af888611fa356c1b70322101a0b5c02f02d51aae070843d049505b61e2816c8d5300e41f1805f03ca0bba31dc04d0c75199e1f18176815b02b410441e1809e0782266c01902460d8633383608803005434684ad08010cfe19f84cc8953013c25446a7802a19da352c02b02dd08860178220894f0efc2534229873218e20b8c02f079a08a40b84679879e0ca601982e2864f006402f424387aa0fda11fc3270651088e1ee867884430f1410cc22302e1074610983bd02c106ae1ee8176834b06ac11f83a302e205bc10c81a503a20a0c1218180835706ac110816a8d47007410881608d43010c175469f84020adc125469d86fa0d7234dc0ef01611a661e2816e8d2f12cc09f81608d2b192c24d44b1824a01921f4c3bf02be12c416e418587d20f140c3818502e212d40b74691879e05c20dec293059a09ec0de4689879e05ba343c1ad02dd121e32b8353090e12e2340c0490252019233ec02502d5129e00f82dd02c20cdc25341c787c601140e384c483c307841f781888953078425446618572092a32bc0430d111936100822a868b0d141714241856a0b420e9c2410219010602081d28c97020426a42eb87ae0bac1d9867c8c8313541d98081098e19ca31fc3b107ed13361dd82dc892b125426644d3840602c2025c1db00950e6e1cd8158807b00f434344cf87b205da262c68109a9042e055810a8983076c254c3ef0309042e085810d05720f861cd8638838b0f641f0415587b61a420a1c039038904d609a8142826f04dc0aa4145826a05120a0c1350281054e09b815282a304dc0a8449589521252249c4a90925000e26080028977130425d4489899e134a1d0c4c50741000e2448002832f00fc0cb44d5808a198209ec2b30c8102c609e80b0885f11ec217414b8272052a0acc13b02b1055e09d8156848f014c123449d80a6195a0d4c04f0351015e02b864a84eb0f5c33e82e6838303ac008417987b213540bc41bb837609d40e042ed87ae0bb424e8672896b0adc31f44a78416036a251c4a9094d0bb625184b502f20bb411b834f021912161eb84848c8b007403f864508010f861f084d589aa0fda123c2470c991a4e1c4836283070fc40c1423f830e061411f81d088030ecc33b41d387b2074a035c40100d51a460cb81cd0d01198e1eb86628d1f0f5c175468d802a047c02f468b81220042344c35305d91a1e1ec81c480d301a41c84685876219ca333c4ad00bd0ca619483908ca70f04321434d889e09321a5c34b06fe0d3211cc44f06bd07661c4838706b1074e11c817883530764329419787b60baa035c1d3035201ac0cb465b80760baa1f0c3e10ccd122e093848a832b065414144ad8cb612b2341c01906c1195e1f48656838b07140bb468189761a040bb41b187be0d4417641a78362069c14146818982129233fc3af07ed19f61fb867b8102131a33cc1c702ed0d861dd833905b90d7e1af838506c119de19d82dc893319cc01d84cb0923017c127c4c1092109361268279049d09ce0048005021108d62678498846308d413982308ceb0abc23f4647872e0bc41ac45f380ae191a206c40d0be6047c30a440d823a048c2fb440b8156035a1d2c40d074a102a339c3d707ed19c604780108cdf0e8c1d2841a8cdb0f6402283f7090b1214263466b80ce026a334c06700f9037e15980de81330aec04c414f8272053a26bc06700f5134625b84d709a1063e0c780108ccf08ec0bc466585660b32331c48d090b121425a82ea8cc30f8c175465f808a0bb232ec2010505012e1f7804b0309196e26b848e89ab18f426341e5896a1354246408189aa12d203fc3b307ed001e03f80070101056e09d815a81bf06340fc81e481b3036400480de8cb3009416ac3cd044a05c2169c2d504e20b4a320c1f90c81195e12281868cab00bc0d783c902dd194e1f481848003000432944bf887211d2250c2010491127626a84c6890f121c25f836c891702ac08641d789ae127209fc48b094101b609f806c83a3075c0e882828ca70ecc1fb864505b9194626784be8c9f103c0f2464d87e2061a0aec0ab0211030e06980c30021032e1c980ca81330e6c09d809902b9192e1f98188892f133c24b464989ae12b2323c3f3030d12c625884c1093d191625684d70991190e1ff84088c830a4c166414d84c2053231fc201031a0a5c141463d89aa128a261c48509860e8231dc0ab002118e609d815c858b0cbc1a4414d85220b32065c13901960532161c139029909ae162826b05850a7e09b82a302a5094e129829f0585) (q (ReplayFast.packedGroup 6 0x106022804102f20f8c2b68237069e043211dc1db0e160ec41eb83f7098e020418d823b061a154211dc30d0e16012c22d85b90d36153a0edc04b03b608ec2bd431b87ae196a11dc04b0475092601d8015023a017a11dc4550b01076e2e685cb08a6173a0e2c04b0b02118402585cd08ba173a025c31b08f610f41e2827d0502012c186846d038a174c2d581db0b1e092411d851a83b7076c2a441c580960c6c232847b07be11140e283250b6a12a41fb84c70102106a192c57909520fba0e2c31b00961194222846d08f6108419285ad038a164a192c32507df0fbc17544218b1207142d2404b88f60f1417285c50b661724188804b0c821632025c47d0096166c21086fd0b8d071602281c483b712a40ed855b013e167220dc68f07df00ec01f8559061a14ea0edc47d03b60fba18dc47b078a17542ee85bb0432176c18d84210b450c6e10c85db08fa0c6c1d1841b0386076c262859486371a1c18d8556843311f437e402f805e086223dc2e5078a1c2c23d85770b760c3434d85508aef10f418884710cb211da23dc47b074611f420385770e1610742e345778e16120c2368709083a15da385c3c50ae91c2613b827d0e1111ee23e847b0e160eaa386c4090aed1c2e1e283c90aee10742ba43c5878a11f423d83f907551c2620482cc82f7128c0bd43e7878a0f9a1f9c47d08f60fca383c35105cd19fe23e867f0e0e107c20385d68e0f11f4203859e890b121434242238b1e00e42ce85d30446129425d82fb09aa16fa1f3c47d08f60f9a176c0130932044409182ed013a01342ac43af875e1262382c04d05d919ce01c8484881311f40d784088bb3112c1ac459186e60d621f6c47d08f60f3c1d543cd88fa11ec1e683ab07a60fb403f841f0b690f6620f85d6879b0f241e685d907b210842c845d9884218fc2ec444587660ec42db419d833a057a1dec3b30ce5052e14a814a82c70d441ef84448037006c1de81628e0706b43444699835a1a6232fc34f07c70f8c32f46c588b2117c30c400f8522003c167464f856a193a158c2b104ba0b320f9c1f30d891ad610082590d691b3e00b86ce8de30a5437842ed808a0bb206fc2af01bd1b7607c82388407099436e40bf817e080a37ac2a301c50e161cb835a849b0e1412643f387e60eaa33dc67b0cb5003e13c827104590026007800900f91b6e152848089af1bd426b466585221992162c13b05891b3636b82c283730a5c0b286db037208aa34dc03b05d5080e19a820283730a5c0dc40d185320344016814a8a070a6436986d7045d080e101869a87c30a5c3664389819a02fc04b437581e60dd41ad432b8a0607b42804137854604da126c389065503d607a817d049906d600c81b4801b00341f0470180f2031c0a5409b804a0192006c00f001a026a37fc3cb08751b5621c86b48c9f0e6436a4333856e193a145c44706660d62078c09701e200420c5c18b051609ba37dc3970df51bf61e48406885b10b419a820884970e8c20d4207840e092a1f3c3e70755193e345827f0c9d10c621884728c9f0abc32746618046035a228c2a70cc10f961f284508d2300cc34846fb85e20caa37cc00b000a01f237bc2af02a50bbe15782ee8dcf0abc09b46a58532032435286bc886f10f417886e683c7103c04181e282d303440b4823088130f242044435840210dc21a817e832b11f40ca4417882e10641d546f5805200ac11846c5850e0b0206ac43907260352352c6a30d4a08aa345c2af0d151a8e11583cd045d0b1610086a281ab035416243e1809a0422162c37105890e6e15a808307c104ae099812b06ee043a10ec31f01460c4c36240f181e20e6a0dcc27f043a06e2379c2e30cf200b40db46f1856a0b3a1f7c3ef08351bbe0398140870f0e1c376c07700d91bae21c82e28dd3025c1cd442f8666111c21a842e8dcf0ddc1af46e582b6013431c46e3852e034403c814a8dc3019401080230295008601080648dbf025c0ab421b84360a0a0c1c29702ca034411540578306015c0c0805306bd12d61008167096a11ec10084b5056e11f40bf46dd8872033c1184289851205122f9c5f306bd1aae17a835e8d1719d435581528c9f1b0432781368ce311f40c8828282cf0a5c0b384370459070607881c0812f02543384093812e1a2a046c09301191b6e0b280cd04610aae04482ab026d1b661ca83908daf030406880108dab1b240ad43e986e60fa2046c08d002110be102842e8da7080c00841e9832607a234cc02b0d311b3614181910755030e1c980c28d7707f430946a385720a0a343c02b0d0d19de14c86a28cc3039c0a94449819e0d2a0bfc3ab089205fc124444d843606fa224c449089a0eaa20ac2010cc10fa6178835e8177006c05d42ad80721b320e9c2ad082904d61468134803f007c1f4401d803a19da057c0af03a51abe15486ae8ccf0114333433f803a0cfa358c1270d751a8e1c986b081970a54065434587960d12344c0330d110d76157835c86d30ad40d1435d8cea054c21e80e106b9030e161814f00ce030a177c153047a11fa071c0e302a5037e240840f01be020c09b414580e6051216ec019076612641eb83b30ce6006426484c70c92020416e836905dd1a5e00b83b5093102ee19e82170175133e01c84ce894f19240eb84a6868b00c41a2410d809202ac092810c893f0efc00f849e898b) (ReplayFast.packedGroup 6 0xac247848d03ae0204248816103a20834107803b0646012e26a8620807718cc1e181990c7a0054306857d0bde00dc321862d03360c843108667039209ba01bc60d0c5e07340d5402b802a1834009861d00320ab431283030c420054306869505210056009861d002a17ec18785e50056182401d8611035217bc01a8037036a185a01bc02b0c12012c18785e5002a17ec24e803708de11a430184af0c4a18cc0548497017500ee0158609061e1794009861d002a17ec04f85ef0646188401d81b5093e00bc30b402b861e17942bf80530c22028404f85eb0bde00ac027818480a70c3c2f281a90d320b02025c30f0bca00542fd811d0226185c24e8602802b0054009861d061e179418582ff0c4a188403f803b093a185c266863308c618da00ac015021a004c30e849d0c0600dc257865108de11a4312863302320ce41b640378026187423784690c4a1a0c319402f88d218ca00ac01505fe188200ac30f0bca00ec30b80130c3a0c2c31282e9096e12f432484930d061b3c31981710c11004e16e8013060e18a2009c015006e183417d862107ae0d1431983050c4a004c30486970d0a048c08c84c70c2e180c0408053048a1b442454013802a0c1431280370c1a0bec31083d7079e004c017867900a6185c19b804b0c0500de01c801505f618841a284850c65004e009861105f600541e7802f0c2e00dc05085ea806f18841eb80370c060c14312804b066e19e201bc01500ce027c2f7401380261304317401385f618841eb8015006215fc18286250026185c0d28609032e17ac12486030232195c0f280368493005401880ab0d6209140c0808d0491065e1828625002a0d1431986850d2e131c13b8081032e17ba009c01502461a5c30483cf0d0e19542f5862d00260eba160c5eb049302742f74015860a0b042fd83090bca0c1c314803b002a185c3318248802b0c1c31485fb0c4a0c242f2811f002a0bac304803305aa18cc1d8849885d7047c34b42e589aa183216ec3090bc90b0617d8620857f11a430b42a18542185a154c64b0c410a9e1918620802f005c31082a706021792153c0170c42027c19185ee854311bc312429f864218ba148c1d108ce18ca00bc291002e043618785e4802f005c14883070c3a0efc325849b021a057c316819907490a4631483b50cd90a361eb83bd0c8a131c2fd80810082195c3014277823e04642fd80670c05085e00c83608373096c0dc418580020612020c0230081006e10b801a83730adc21a40cd819a06e2138c2990d99095e12d84b4834b00040d2420384ca1b520f9c2a303e5067610186890339095615282c0828b0a340a2415585e20552125c2f10499091e227864683c71b9c0f186c080f702742f3400b80ee01e400840058016001403d422f84020964117424385e20e1211dc367065a0d0a048c18d00ee024435f422984ca04b2030c06300c20042033c067005218ea0bfc63904e2053a0a0c3a704b608041d483a302fd017e25686a6806f005c01b805e816f02dc0a040c583ee0b0205ac0b50189088e12c869e84330804345421583ee09aa0edc28503b5055614f81550d71076e12a82be839b183431781cd0bdd071e1548480838b0a84160417b82f612f20d8c0b70ddd067621c8379089100f601e85f682df0a440b7417987320dd20b7c20104ae08ba0aac0e1087a0d7a092c6270c3e0cec2fe411b856a08a208bc2610cc904361dc819c819f0df416140b9854e054a05ac0b9016a13ba062c51709da02dc26f407f80fe17fc1aa862080ff0d4c1a88602807b00f42fa83390bf100f619e833b0c3500961ff824b080d00060008691004a0f3c01986ea804b000403f8025079e00bc1c1838b06920ca2012c0010cf201fc00083ed0d22082c19b8309060e0bec01285430b5616a42d785a7076200ec01e85b107e2161c3398684804b000417d8307061209dc3488281045e0314067833700fe0fb41e9810d07d60fc401287030aea045c2a685470a8a152c29f83b10096055429e87050a75045e1f884e10246045c2e585bd0b1a154c2b683b105d9009600083ed021a0fc41f58307061200941118548804b000418483ed021a0fc41f582fb07a60f3c012867f098e18f408d858b0b861b2c2cc411b80020fb41e9867a804b00942a2410d80020c1c34884bf00ff0c14000403d885206c42688432804b150429f81c70a9500060128001007a0f142df403d87ce15d4012c0250079010602484b0807b00042b983210af1009620e8001004a08642e0402587ce00942e8816f081215542ce80a106021522012c3210e1a00942da841f0b2d0096012803d07b20f241f983cc807b0ecc12185a0804b009410c859e804b131c31e841f0bae0f241f98593007a0c8c2ae400180821c2c1eb800102e215c403f8645098e020432b855f004a15a412384d50ac100961eb870680031c2c1eb804106ca0f141728445000216dc1fb84c70102195c2b58025067a158c0868310804b16dc1b2838b07060d1c13b82810622009408685630d02046c2d240018e16010416e83d700020ce419d854d0ace043403f856f098e020432b40018e160f5c00082ea823708bc10a8516821b0124092809a8097046c2434041809607140ed870b047616cc2d485cd07620f5c31f84c9098e192431e8081067e0c6c2b285470082163412386a10ad9))) (q (q (ReplayFast.packedGroup 6 0x5e40218025049a023c1c4805280870bc400280bf04ca03cc0bc81fd019a1b7c04b829d049a103c240403f8a1a13a40d884d8803b18d4342862a803700d400e82890035007604c80350512006200dc37302aa13aa00cc1d309ed00560f681c480270ea41d1844b087611c2002c005065e0cdc01a834f06e2120c17886470486113c00986270c46005c25c865106da04441398015081617f200bc2e909aa0b9c01f860f07b617c40f08630802b12e4328836d024202ba009c32f06e2191c227824305e2005419b834f02f203f408186270132188c0c4860f09aa12e4328836d015e048409185fd0cc2179a002c00506ee001417886dd09060bc4002803503320d3c009824307d20cd408886270c46181402182e9096e12e4328836d002e18d422b8131025a018c06e4017802e0ce42fe861f00620372009c3970906001401a85830b0a004c1ab86d901de0bc41cb828b062e0c6402780d100c202ac17083108027001424180f305e2188c31380f701de0e5c1458111069e191c00983df05ce12e425e865109460db4311801307be038400c801b049a024c031801d07f60c1c21d8125024e11ca00ec4710dfe0c4200dc1c3082e10641fd818708ee18ac3078129099e179a00cc18103fa183c309832b017205440448018800b0dcc00240178c92075c19f801b0c3e19e43054005806a001417880d9072e0d3c227828b01d6004c11b84830c4e188c1ef82e7096e12e43248489003a058a002c03505e2120c31180d90bfa189c1a780050c0a02a408a804305d212e411a80ad01d1001601a839505e2120c31185830b0a0e5c145834f000a012c084833506b20e4418b804f01a20eb413a862a800b00140268049002d01ee03d85f08097026402580b0803b0e7c214801d0c6a1bfc30f40eb890617f2046c0eb07c1007e1af80f105ea023400f40f186fe1a72075c27f0899036e15281da81af000410d40d3812e0cd411f838481a30fe41fd83aa819f0e2c2c8406b87560dcc145404b809601aa061c0f9044502ae07b80aa806b00d4056c6c1081e19d421e86f701c21b9c04180ac817b03841f440ad85e21a4a034c377006f1b9c04182af072e1204207824b06b900d605e8037006a030c33b80ad00d1030e26d84830a220dac05d40bd806e00d428740bb86e6189a01ac0350906026405881f70d7502c624181d301320dcc271852f06d6189a057c2690c3101ae273852b03da094c299404b850a0a9412a81ed03b6139201dc3990076012c374806b04f61b940c74037806e1412056c2850a1102ae0778010813b1b8c04e40a188be0c4204ec0c9017e1af403b801101ee0ddc114403585360e4c1b8801f006a0b0a046c07704e101ae03586c8809700ec0254037813a068c13c86c701e6023c07880370161022e0458413092a0fda01cc25b0d3d00a615d818d053602740148039011a07041c38638805303ac05e8028813f0adc10c409d85361c02040c267027901fe0fc81168007000c1d0407d819204b2035c3190dd900ae0f8802a80d307dc12a406783f2098c3324051887205ba027c44b088e0eaa01ac14701a6013c03380c300a200d202fc3cb05c6034421d405380c204ca027c399065e0e4c09c81590c7205fc364827d00d1012e371809680770cd407e80c109a500e615d808d02ad00de05e80f0806b0e6435b402f8c2a08f4300402b850e095200fc29b029d0066022817b09a9005e2f8807b0bd900561978371072e0bdc2ec4013803e1794009861d002a18a41d98019091a093c04084cb0636005a00cc01f0bca005431480130c3a006417e832305e20bcc31285ef006a100419385fb0222046408586028033004c30e801f0bca005400c86288053033c0ad401f802a18a4009861d061a0c04312828d0c41006634d8620802f0fdc31080150c520f5414f4015821a00ac30b80130c3a00543068037002e17ec08f8039042e00ba00bc03b006e00ac30b80150c1a004c30e82210c1211a43198017067218b400f83c10332190a00bc0170c22004c30e83bf06ca00e400c857f0b0218cc19c8683042e007c25584b3022204640cc819f0c7a04fc30185eb02c202ac014820b01ae036c0fd81470292070c0ef81d5068e05d41418331046e02b201dc62f007618b41fe80130c3a0edc00a860d07ba00dc0158617007200642be804b04421824027863306721a0c00f84ab096618f4261813f02ee10ac0b081cb0315013e01582be8097005430680370026187401d862d076e17ec01c805e807718bc01b802b0c2e005430680390026187401d8609044217ec02f868d07761234319863d044a1b2c0b6861080770054306862f07ba00dc01586170072004c30e80190afe160400b83bf0c22017c2fd803b0bd602742f7832300d618843548603024e012c0cc869502bd012e02681fb03fe070c0ee82c902ee0a0c25280af0976197a01dc1b3005207fc0fd8669056607a403e4037854200ae00a860d0026187400c802b094a093c25d82ad0c4a0c0c025402b802a1834009861d003200ac25584b309260ab43128303055100ae00a860d0072004c30e804f0076188401b85ef0056182418186250d0618cc0b885fb00be0e741db81430c5a18440d78652809f0a9c01dc0150c1a004c30e8019007612f424982ad0616189201dc01505c900ae00a860d0072004c30e8019077e) (ReplayFast.packedGroup 6 0xd4011809904ca02b4290800b03fe1144199853680170994064814b0df20024005810f06f6004a011c03d007200c401a826500460abc23f86f7087a038411184f301ce14841bb802e804700e401a8265004a148404f8022804b00e401e8031006a09941bb803b004a149a01ec03903e601c401a8265007a148427e84510566086427d403d806200e401a826506ee00ec038802509f500c601c8031007a14841b38528807b00d401d8527017219d40708436806301c401e803900e200d401d803109f500f6290836709fd00e601c809900e213aa01dc44f018500e604c8506806f0cb41a04035800e1382018c675017210f405e402d832a06e2011c0710d5e149a010c6af0a71007e14b826506f210e410186b508f211cc10283e4803703b41034019851e00b2005c2010d49001e00f80070032006c00580158056144a005c5210d72110c28d85210dea002c09c82570a29002e35c843d054a00540f6826d04d60944282820103060a6415c8415094203ec0808173031e073c1628083071e002a00dc007051213c200cc00701b61462003c51d000e006400d8099004201d40fa839b014500860e985228037007c290801b0a09006600c801d8132005a00cc01f0a421abc00d80190a1607e414a82b08033007c290801b0039001e01a8019000e00841d2803109e90086357807300461bbc03880b70166149c0288528803300d43578019004213ec03380368043074c2964019852600640fc82b08033006403986ef016e02cc010805103a614c2010c1d3004100de0a28532806b007c29040338d5e14da00dc2af01c5003622782b702720a6412d800d040210bc01c8037032a0eac07f81b90d4605a4008822d0326006a018c075080a17a200fc01f01321384056801f038600c403a840503ea0684053831f0146108c21383b500ba0c540454031800a141a016c6f703c603842f94027856e1972011c13500e2149200fc02300ea07d4202839705e2007c211402383a60014291402189ca04d4295401f881e0872005c18f0015006e11380d68027098403e400f800a1482006c2b70281000e16d82d900050016002800d05a20dcc00f8005001a0a4c120801f000a0ad40068293059e00141cc82b502b6046c007832f0026010434080270696115c32340138732056c07e832f05e2025c32382df0141003e002811b010607ac007805b0149003e002826304ba0e6415a815b01fa046c0068293073204ec17880970516082433880d100260c4417083aa801b0dcc002800d0566019c0c68293027a097422e8647071a00fa006c01f001e00141b480310086020c1498095001a016c010809b00ca06dc0dd8027004609fc00d83c704660d2c052803b03de02d401e8530801b023c178836902760a4c01a800d070a0fa41bf838b08b2034c1888033005900d6178829308ba11ac32383110c9e0cbc33c802c8063010c018805b03d6020c0524031800a011400f8005001e0bc41cb828b058e0b2c0f58043052604ec082815b01fa025c01883f508c611640688647032200d426b8165037e100c2134031862200c401d840d0bbe178409085e2808b0da400f402d805a0b8400d4043800a046c00f400d859a0ac415a800c8077074c26e402585de185200fc01d0556145200dc6ad0375003e00780050086098c00d82d2803b074c280401b801e0014021826301aa019c14986e3059a00ec13c827b02ce1bcc00d837305e200743358045008e1164188401d86e60014021800f05260ac413182cd04f209ec00d82f100ee059c06a86f30dc600ec04e80250dc2012400f8243087a0934207801c804b0bc41b986e300760c4423184590a0607640f3840f0095006e14982630dc600ec158809d072e019c0de814f004a0dfc1c086fb001a0c8c00d401d8cea0072025c6c100390116335804d0d55003e1b9804b000a010c13180d5085e019c149834f009e01e40d6809d0d660b3c305800f05e2015c13c805f0c46183c115861f008a0ba406084a7096d013e002804304c6012c37880670526027435985ed029e052c1bf8243001a010403d404b86e6001402186e300760274163826302720a4c0258077035a013c0a486d705f2014c083823880a706cc0d6806f000a0b1c0f5826300ce0a4c02b805308a61164116828100aa020c051405585f2015402c806380b6029a02ac44b05f20e5c1ab839106260c5c03583d105ae0c72029c00500ce0be41cb81eb04c6033c0ec835f034e003410f86fb08ea103c1fa8424809f0e5c161822b04620dfc369845305f20d62025c0050526053c1bf8247000a0a4c0a7838307020dfc0a586e3007602741cb842f00ce04e4025844b009e0be400d800d0df60094337808c809f0274371803b000a0a4c0a7814b06fe0574121404b86fe03c402a83588087010c00282d1002d010e09c80050526005c0c681f9056604f4158845d08da00fe01a8646806f05f4083834c806b0e2c2168282803b071c285400b8022002c036401b86c6116c1ad401783a61452002c035065e006c00286c30a1d00161cc8483000a00d4197834f020a0dbc17883590c46005c25c84bb0ca2132c313833708720db400e830f0d8a048c2f34035806e00d404c801b007e026400d80690a1d00fe056803e806f120c01b8365017500de00d8043006e143a021c005003602c413280bf05e2)) (q (ReplayFast.packedGroup 4 0x240c6803500fe0a5c24185830b0a009a000c005002e000400580710a4a037c003400b800200141448534800f02642844001800a000427c4005828a000e2788001800e13840018005002e002c014800f00020a9423f84430a1500060068017001600a40c6829b0a1204e4000400d80260012000c0c904b219340008026800b005c0058029002a143a001c00f0d5e002c0028019057a003400986750db604dc21e8441087e104404380850dee08540728251090614cc00f8021000600441bd84308033003c0058017001a037c019400d855e005c00582b708fe10f437b80e104be024400d800d06f60184063812e802b0204005400f801e002a009c2a5050a0312008c367006d001e08880068017004c00880150196002400584f4802701c400a8011019613c2008c51f0026004400a837b04ce002400c80ad0a4100661b386150032084c108823a8033181c0b5867d0265005600a851c80270074282401180121462006c25f01ea0adc00d8010801705142924009802e00d40ce80990016002401585068013026400580350046004c13280c90a1e052c159814d00de1be400481eb00c604aa005c00b03e6008c01a800b0026003429082a302a6039c293401381920a6409c8201056e00b4117400d80160af401a802306ee00340ff80188017) (ReplayFast.packedGroup 0 0x2002401a801700fe0014001800f051200ca002c0170002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11302 : (runProg 5 (evenMask 217) (s11302,get4 s11302 0) p11302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h80 h84 h100 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u100 Z2057 100) 103) 104)
  have u112 := (R u104 (R u103 (R u100 Z2061 100) 103) 104)
  have u120 := (R u104 (R u103 (R u100 Z2062 100) 103) 104)
  have u72 := (R u104 (R u103 (R u100 Z2063 100) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have u8 := (R (R (R (R (R Z4797 u20 20) u62 62) u72 72) u84 84) u126 126)
  have u38 := (R (R (R (R (R Z5388 u20 20) u62 62) u84 84) u102 102) u126 126)
  have u48 := (R (R (R (R (R Z5410 u20 20) u62 62) u84 84) u112 112) u126 126)
  have u56 := (R (R (R (R (R Z5413 u20 20) u62 62) u84 84) u120 120) u126 126)
  have u63 := (R (R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126) u127 127)
  have u46 := (R u48 (R u45 (R u38 Z2331 38) 45) 48)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u176 := (R (R u48 (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) 48) u64 64)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u136 := (R Z3395 u211 211)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3618 u214 214)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have good : Claims4 f s11302 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u93 Z1281 93),(R u113 Z2714 113),(R (R Z7300 u16 16) u80 80)⟩,⟨(R (R Z299 u72 72) u102 102),(R u93 Z1495 93),(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),(R (R Z299 u72 72) u102 102)⟩,⟨Z555,(R u104 (R u100 Z1851 100) 104),(R (R Z5194 u20 20) u84 84),Z555⟩,⟨(R (R Z983 u81 81) u84 84),(R u109 Z2315 109),(R (R Z6344 u16 16) u80 80),(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z62 65),Z1344,(R u56 Z2853 56),(R (R Z7459 u16 16) u80 80)⟩,⟨(R u8 Z365 8),(R u29 Z1555 29),Z3496,(R u8 Z365 8)⟩,⟨Z581,(R u104 (R u103 Z2009 103) 104),(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),Z581⟩,⟨(R Z1118 u150 150),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6480,(R Z1118 u150 150)⟩⟩,⟨⟨(R u1 Z102 1),Z1389,(R u63 Z3016 63),(R u1 Z102 1)⟩,⟨Z491,(R (R (R Z1630 u16 16) u64 64) u160 160),Z3756,Z491⟩,⟨(R (R (R Z693 u16 16) u46 46) u142 142),(R (R Z2157 u46 46) u170 170),Z5984,(R (R (R Z693 u16 16) u46 46) u142 142)⟩,⟨Z1147,(R u113 Z2549 113),Z6584,Z1147⟩⟩,⟨⟨(R u100 Z176 100),Z1451,(R u124 Z3088 124),(R u100 Z176 100)⟩,⟨Z512,(R u100 Z1754 100),(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),Z512⟩,⟨(R (R Z907 u17 17) u20 20),Z2240,Z6184,(R (R Z907 u17 17) u20 20)⟩,⟨Z1193,(R u49 Z2590 49),(R (R Z6782 u16 16) u80 80),Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1304 u81 81),(R (R Z2782 u120 120) u126 126),(R (R Z7409 u16 16) u80 80)⟩,⟨(R u8 Z308 8),(R u29 Z1503 29),Z3325,(R u8 Z308 8)⟩,⟨Z559,(R u104 (R u100 Z1857 100) 104),(R (R Z5245 u62 62) u126 126),Z559⟩,⟨(R Z988 u81 81),(R u109 Z2322 109),Z6412,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z66 65),Z1353,(R u49 Z2895 49),(R (R Z7477 u16 16) u80 80)⟩,⟨(R u1 Z408 1),(R u63 (R u29 Z1566 29) 63),Z3613,(R u1 Z408 1)⟩,⟨Z599,(R u103 Z2021 103),(R (R Z5492 u62 62) u126 126),Z599⟩,⟨Z1125,(R u113 Z2512 113),Z6508,Z1125⟩⟩,⟨⟨(R u65 Z116 65),Z1408,(R u124 Z3029 124),(R u65 Z116 65)⟩,⟨Z497,Z1643,Z3794,Z497⟩,⟨Z715,Z2185,Z6008,Z715⟩,⟨Z1165,(R u113 Z2555 113),Z6640,Z1165⟩⟩,⟨⟨(R u65 Z227 65),(R Z1460 u84 84),(R u124 Z3093 124),(R u65 Z227 65)⟩,⟨Z534,(R (R (R Z1787 u33 33) u36 36) u39 39),Z5062,Z534⟩,⟨Z929,Z2246,Z6228,Z929⟩,⟨Z1200,(R u113 Z2605 113),(R (R Z6941 u16 16) u80 80),Z1200⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1321,(R u63 (R u56 Z2789 56) 63),(R (R Z7432 u16 16) u80 80)⟩,⟨(R u103 Z342 103),(R u93 Z1527 93),Z3357,(R u103 Z342 103)⟩,⟨Z565,(R u100 Z1868 100),(R (R Z5296 u62 62) u126 126),Z565⟩,⟨(R u93 Z1077 93),(R u109 Z2328 109),Z6432,(R u93 Z1077 93)⟩⟩,⟨⟨(R u65 Z70 65),Z1357,Z2946,(R (R (R Z7485 u16 16) u64 64) u80 80)⟩,⟨Z455,(R u93 Z1580 93),Z3639,Z455⟩,⟨(R Z616 u80 80),(R u109 Z2115 109),(R (R Z5570 u62 62) u126 126),(R Z616 u80 80)⟩,⟨Z1135,(R u49 Z2524 49),Z6528,Z1135⟩⟩,⟨⟨(R u65 Z127 65),Z1413,(R Z3051 u127 127),(R u65 Z127 65)⟩,⟨Z502,(R Z1656 u80 80),Z3843,Z502⟩,⟨(R (R (R Z746 u16 16) u47 47) u143 143),Z2197,(R Z6028 u64 64),(R (R (R Z746 u16 16) u47 47) u143 143)⟩,⟨Z1175,Z2574,Z6656,Z1175⟩⟩,⟨⟨(R u8 Z261 8),(R u93 Z1484 93),(R u124 Z3099 124),(R u8 Z261 8)⟩,⟨Z543,(R u103 (R u100 Z1796 100) 103),(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),Z543⟩,⟨(R (R Z933 u81 81) u84 84),(R u124 Z2271 124),(R (R Z6312 u16 16) u80 80),(R (R Z933 u81 81) u84 84)⟩,⟨(R u8 Z1215 8),(R u113 Z2616 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u8 Z1215 8)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1335,(R u103 Z2832 103),(R (R (R Z7443 u16 16) u64 64) u80 80)⟩,⟨(R u103 Z346 103),(R u93 Z1532 93),Z3427,(R u103 Z346 103)⟩,⟨Z574,(R u109 (R u103 Z1912 103) 109),(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),Z574⟩,⟨Z1095,(R u109 Z2421 109),Z6460,Z1095⟩⟩,⟨⟨(R u1 Z91 1),Z1368,(R u124 Z2988 124),(R u1 Z91 1)⟩,⟨Z475,(R u93 Z1591 93),Z3647,Z475⟩,⟨(R u109 (R u93 Z654 93) 109),Z2150,(R (R Z5691 u62 62) u126 126),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1143,(R u49 Z2529 49),Z6564,Z1143⟩⟩,⟨⟨Z139,Z1442,(R u124 Z3083 124),Z139⟩,⟨Z508,(R u38 Z1729 38),Z4926,Z508⟩,⟨(R Z772 u80 80),Z2236,Z6144,(R Z772 u80 80)⟩,⟨Z1180,(R u49 Z2579 49),Z6680,Z1180⟩⟩,⟨⟨Z290,(R u93 Z1489 93),(R u124 Z3104 124),Z290⟩,⟨Z548,(R u103 Z1809 103),(R (R Z5125 u62 62) u126 126),Z548⟩,⟨(R (R Z960 u17 17) u20 20),(R u124 Z2284 124),(R (R Z6336 u16 16) u80 80),(R (R Z960 u17 17) u20 20)⟩,⟨Z1229,(R u124 (R u100 Z2662 100) 124),(R (R Z7199 u16 16) u80 80),Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u93 Z1286 93),Z2734,(R (R Z7305 u16 16) u80 80)⟩,⟨Z300,(R u93 Z1499 93),(R (R (R (R Z3314 u112 112) u120 120) u126 126) u127 127),Z300⟩,⟨Z556,(R u100 Z1852 100),(R (R Z5197 u20 20) u84 84),Z556⟩,⟨(R (R Z984 u81 81) u84 84),(R u109 Z2316 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z984 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z63 65),Z1347,(R (R (R u56 (R Z2864 u40 40) 56) u64 64) u184 184),(R (R (R Z7460 u16 16) u64 64) u80 80)⟩,⟨(R (R (R (R u8 Z377 8) u16 16) u40 40) u136 136),(R u29 Z1556 29),Z3498,(R (R (R (R u8 Z377 8) u16 16) u40 40) u136 136)⟩,⟨Z585,(R u104 (R u103 Z2010 103) 104),(R (R Z5429 u62 62) u126 126),Z585⟩,⟨(R Z1121 u150 150),(R u113 Z2506 113),(R Z6492 u64 64),(R Z1121 u150 150)⟩⟩,⟨⟨(R u1 Z103 1),Z1391,(R u63 Z3018 63),(R u1 Z103 1)⟩,⟨Z492,(R (R (R Z1631 u16 16) u64 64) u160 160),Z3765,Z492⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),(R (R Z2159 u46 46) u170 170),Z5988,(R (R (R Z694 u16 16) u46 46) u142 142)⟩,⟨Z1148,(R u113 Z2550 113),Z6588,Z1148⟩⟩,⟨⟨(R u100 Z182 100),(R u124 Z1452 124),(R u124 Z3089 124),(R u100 Z182 100)⟩,⟨Z519,(R (R Z1763 u97 97) u102 102),Z4968,Z519⟩,⟨(R Z908 u17 17),Z2241,Z6196,(R Z908 u17 17)⟩,⟨Z1197,(R u49 Z2591 49),(R (R Z6786 u16 16) u80 80),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1307,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z7410 u16 16) u64 64) u80 80)⟩,⟨(R Z326 u39 39),(R u29 Z1505 29),Z3328,(R Z326 u39 39)⟩,⟨Z560,(R u104 (R u100 Z1861 100) 104),(R (R Z5256 u62 62) u126 126),Z560⟩,⟨(R u29 Z1044 29),(R u109 Z2323 109),Z6416,(R u29 Z1044 29)⟩⟩,⟨⟨(R u65 Z67 65),Z1354,(R u49 Z2902 49),(R (R (R Z7478 u16 16) u64 64) u80 80)⟩,⟨(R u65 Z434 65),(R u29 Z1567 29),Z3632,(R u65 Z434 65)⟩,⟨(R Z612 u80 80),(R u103 Z2029 103),(R (R Z5519 u62 62) u126 126),(R Z612 u80 80)⟩,⟨Z1132,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6512,Z1132⟩⟩,⟨⟨(R u65 Z117 65),Z1409,(R u124 Z3033 124),(R u65 Z117 65)⟩,⟨Z498,Z1650,Z3799,Z498⟩,⟨(R Z718 u80 80),Z2186,Z6016,(R Z718 u80 80)⟩,⟨Z1166,(R u113 Z2556 113),Z6644,Z1166⟩⟩,⟨⟨(R u65 Z232 65),(R u29 Z1468 29),(R u124 Z3096 124),(R u65 Z232 65)⟩,⟨Z539,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R Z5071 u62 62) u126 126),Z539⟩,⟨(R (R Z930 u81 81) u84 84),(R u48 Z2255 48),Z6256,(R (R Z930 u81 81) u84 84)⟩,⟨Z1201,(R u113 Z2612 113),(R (R Z6944 u16 16) u80 80),Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1322,(R u63 (R u56 Z2792 56) 63),(R (R (R Z7433 u16 16) u64 64) u80 80)⟩,⟨Z343,(R u93 Z1528 93),Z3359,Z343⟩,⟨Z567,Z1871,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),Z567⟩,⟨(R u93 Z1082 93),(R u109 Z2362 109),Z6436,(R u93 Z1082 93)⟩⟩,⟨⟨(R u65 Z71 65),Z1358,(R Z2970 u60 60),(R (R Z7486 u16 16) u80 80)⟩,⟨Z459,(R u93 Z1581 93),Z3641,Z459⟩,⟨(R Z617 u80 80),(R u109 Z2121 109),(R (R Z5596 u62 62) u126 126),(R Z617 u80 80)⟩,⟨Z1137,(R u49 Z2525 49),Z6544,Z1137⟩⟩,⟨⟨(R u65 Z128 65),Z1419,(R u124 Z3079 124),(R u65 Z128 65)⟩,⟨Z503,(R Z1657 u80 80),Z3855,Z503⟩,⟨(R (R (R Z747 u16 16) u47 47) u143 143),Z2198,Z6076,(R (R (R Z747 u16 16) u47 47) u143 143)⟩,⟨Z1177,Z2575,Z6660,Z1177⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),(R u93 Z1485 93),(R u124 Z3101 124),(R u38 (R u8 Z262 8) 38)⟩,⟨Z545,(R u103 (R u100 Z1798 100) 103),Z5090,Z545⟩,⟨Z936,(R u124 (R u100 Z2276 100) 124),(R (R Z6316 u16 16) u80 80),Z936⟩,⟨(R u56 Z1216 56),(R u113 Z2617 113),(R (R Z7191 u16 16) u80 80),(R u56 Z1216 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1341,(R (R Z2835 u120 120) u127 127),(R (R Z7450 u16 16) u80 80)⟩,⟨(R Z347 u72 72),(R u93 Z1534 93),Z3488,(R Z347 u72 72)⟩,⟨Z575,(R u38 Z1943 38),(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),Z575⟩,⟨Z1102,(R u109 (R u103 Z2423 103) 109),Z6468,Z1102⟩⟩,⟨⟨(R u1 Z92 1),Z1369,(R Z2997 u126 126),(R u1 Z92 1)⟩,⟨Z483,(R u93 Z1593 93),Z3649,Z483⟩,⟨(R u109 (R u93 Z660 93) 109),Z2151,Z5960,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1144,(R u49 Z2530 49),(R Z6568 u64 64),Z1144⟩⟩,⟨⟨Z141,(R u124 Z1443 124),(R u124 Z3084 124),Z141⟩,⟨Z509,(R u38 Z1730 38),(R (R Z4935 u62 62) u126 126),Z509⟩,⟨(R Z773 u80 80),Z2237,Z6148,(R Z773 u80 80)⟩,⟨Z1181,(R u49 Z2587 49),(R Z6688 u64 64),Z1181⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R u93 Z1490 93),(R u109 (R u93 Z3150 93) 109),(R (R Z295 u72 72) u102 102)⟩,⟨Z550,(R u104 (R u100 Z1845 100) 104),(R (R Z5136 u62 62) u126 126),Z550⟩,⟨(R Z962 u17 17),(R u124 (R u100 Z2288 100) 124),(R (R Z6340 u16 16) u80 80),(R Z962 u17 17)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R u124 (R u100 Z2668 100) 124),(R (R Z7200 u16 16) u80 80),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u93 Z1287 93),(R u56 (R u38 Z2750 38) 56),(R (R (R Z7306 u16 16) u64 64) u80 80)⟩,⟨(R u8 Z302 8),(R u29 Z1501 29),Z3318,(R u8 Z302 8)⟩,⟨Z557,(R u104 (R u100 Z1855 100) 104),(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),Z557⟩,⟨(R (R Z985 u81 81) u84 84),(R u109 Z2318 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z985 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z64 65),Z1348,(R (R (R u56 (R Z2865 u40 40) 56) u64 64) u184 184),(R (R Z7472 u16 16) u80 80)⟩,⟨(R (R (R (R u8 Z378 8) u16 16) u40 40) u136 136),(R u63 (R u29 Z1557 29) 63),Z3505,(R (R (R (R u8 Z378 8) u16 16) u40 40) u136 136)⟩,⟨Z593,(R u104 (R u103 Z2013 103) 104),(R (R Z5441 u62 62) u126 126),Z593⟩,⟨Z1122,(R u113 Z2507 113),Z6496,Z1122⟩⟩,⟨⟨(R u1 Z104 1),Z1394,(R Z3023 u60 60),(R u1 Z104 1)⟩,⟨Z495,(R (R (R Z1632 u16 16) u64 64) u160 160),Z3773,Z495⟩,⟨(R (R (R Z695 u16 16) u46 46) u142 142),Z2182,Z5996,(R (R (R Z695 u16 16) u46 46) u142 142)⟩,⟨Z1154,(R u113 Z2552 113),Z6632,Z1154⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R u124 Z1455 124),(R u124 Z3090 124),(R (R Z188 u72 72) u84 84)⟩,⟨Z525,Z1765,(R (R Z4977 u62 62) u126 126),Z525⟩,⟨Z926,Z2242,Z6208,Z926⟩,⟨Z1198,(R u113 Z2603 113),(R (R Z6791 u16 16) u80 80),Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1309,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7421 u16 16) u80 80)⟩,⟨Z340,(R u29 Z1506 29),Z3351,Z340⟩,⟨Z562,(R u104 (R u100 Z1862 100) 104),Z5261,Z562⟩,⟨(R u93 Z1070 93),(R u109 Z2324 109),Z6424,(R u93 Z1070 93)⟩⟩,⟨⟨(R u65 Z68 65),Z1355,(R u113 Z2939 113),(R (R Z7481 u16 16) u80 80)⟩,⟨(R u65 Z440 65),(R u63 (R u29 Z1568 29) 63),Z3633,(R u65 Z440 65)⟩,⟨(R Z614 u80 80),(R u45 Z2084 45),(R (R Z5530 u62 62) u126 126),(R Z614 u80 80)⟩,⟨Z1133,Z2522,Z6520,Z1133⟩⟩,⟨⟨(R u65 Z125 65),Z1410,(R u124 Z3034 124),(R u65 Z125 65)⟩,⟨Z499,(R Z1653 u80 80),Z3800,Z499⟩,⟨(R Z720 u80 80),Z2188,Z6020,(R Z720 u80 80)⟩,⟨Z1167,(R u113 Z2557 113),Z6648,Z1167⟩⟩,⟨⟨Z244,(R u29 Z1470 29),(R u124 Z3097 124),Z244⟩,⟨Z541,(R (R Z1789 u33 33) u36 36),(R (R Z5075 u20 20) u84 84),Z541⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z2266 u36 36) u60 60),Z6268,(R (R Z931 u81 81) u84 84)⟩,⟨(R u8 Z1209 8),(R u113 Z2613 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u8 Z1209 8)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1323,(R u63 (R u56 Z2796 56) 63),(R (R Z7437 u16 16) u80 80)⟩,⟨(R u103 Z344 103),(R u93 Z1529 93),Z3390,(R u103 Z344 103)⟩,⟨Z569,(R u45 (R u38 Z1880 38) 45),(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),Z569⟩,⟨(R u93 Z1083 93),(R (R (R Z2381 u102 102) u112 112) u126 126),(R Z6448 u64 64),(R u93 Z1083 93)⟩⟩,⟨⟨(R u1 Z89 1),Z1359,(R u124 Z2976 124),(R (R (R Z7487 u16 16) u64 64) u80 80)⟩,⟨Z471,(R u93 Z1582 93),Z3642,Z471⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2122 109),(R (R Z5606 u62 62) u126 126),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1140,(R u49 Z2526 49),Z6556,Z1140⟩⟩,⟨⟨(R u65 Z129 65),Z1425,(R u124 Z3081 124),(R u65 Z129 65)⟩,⟨Z504,(R Z1658 u80 80),Z3866,Z504⟩,⟨(R (R (R Z748 u16 16) u47 47) u143 143),Z2199,Z6080,(R (R (R Z748 u16 16) u47 47) u143 143)⟩,⟨Z1178,(R u49 Z2576 49),(R Z6672 u64 64),Z1178⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),(R u93 Z1486 93),(R u124 Z3102 124),(R u38 (R u8 Z263 8) 38)⟩,⟨Z546,(R u100 Z1800 100),(R (R Z5100 u62 62) u126 126),Z546⟩,⟨(R (R Z957 u17 17) u20 20),(R u100 Z2277 100),(R (R Z6328 u16 16) u80 80),(R (R Z957 u17 17) u20 20)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z2628,(R (R Z7192 u16 16) u80 80),(R u56 (R u8 Z1217 8) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1342,(R u56 Z2841 56),(R (R Z7451 u16 16) u80 80)⟩,⟨(R u8 Z354 8),Z1553,Z3489,(R u8 Z354 8)⟩,⟨Z579,(R (R (R (R u38 Z1946 38) u40 40) u46 46) u166 166),(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),Z579⟩,⟨Z1108,(R u49 Z2490 49),Z6472,Z1108⟩⟩,⟨⟨(R u1 Z100 1),Z1370,Z2999,(R u1 Z100 1)⟩,⟨Z486,Z1606,Z3651,Z486⟩,⟨(R u109 (R u93 Z663 93) 109),Z2152,Z5968,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1145,(R u49 Z2531 49),Z6576,Z1145⟩⟩,⟨⟨(R u8 Z146 8),(R u124 Z1446 124),(R u124 Z3085 124),(R u8 Z146 8)⟩,⟨Z510,(R (R Z1736 u33 33) u36 36),(R (R Z4938 u20 20) u84 84),Z510⟩,⟨(R Z774 u80 80),Z2238,Z6156,(R Z774 u80 80)⟩,⟨Z1182,(R u49 Z2588 49),(R Z6700 u64 64),Z1182⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R u93 Z1492 93),(R u109 (R u93 Z3151 93) 109),(R (R Z296 u72 72) u102 102)⟩,⟨Z551,(R u104 (R u100 Z1849 100) 104),(R (R Z5146 u62 62) u126 126),Z551⟩,⟨Z979,(R u109 Z2313 109),(R (R Z6341 u16 16) u80 80),Z979⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R u49 Z2682 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u93 Z1292 93),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7404 u16 16) u80 80)⟩,⟨(R u8 Z305 8),(R u29 Z1502 29),Z3324,(R u8 Z305 8)⟩,⟨Z558,(R u104 (R u100 Z1856 100) 104),(R (R Z5220 u62 62) u126 126),Z558⟩,⟨(R (R Z986 u81 81) u84 84),(R u109 Z2319 109),Z6408,(R (R Z986 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z65 65),Z1350,(R (R (R u56 (R Z2866 u40 40) 56) u64 64) u184 184),(R (R (R Z7473 u16 16) u64 64) u80 80)⟩,⟨(R (R (R (R u8 Z379 8) u16 16) u40 40) u136 136),(R u29 Z1565 29),Z3506,(R (R (R (R u8 Z379 8) u16 16) u40 40) u136 136)⟩,⟨Z594,(R u103 Z2016 103),(R (R Z5452 u62 62) u126 126),Z594⟩,⟨Z1124,(R u113 Z2511 113),Z6500,Z1124⟩⟩,⟨⟨(R u65 Z115 65),Z1406,(R u124 Z3028 124),(R u65 Z115 65)⟩,⟨Z496,Z1641,Z3793,Z496⟩,⟨Z714,Z2183,Z6004,Z714⟩,⟨Z1155,(R u113 Z2553 113),Z6636,Z1155⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z1458 124),(R u124 Z3092 124),(R u65 Z221 65)⟩,⟨Z531,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R Z4989 u62 62) u126 126),Z531⟩,⟨Z927,(R u48 Z2243 48),Z6224,Z927⟩,⟨Z1199,(R u113 Z2604 113),(R (R (R Z6792 u16 16) u64 64) u80 80),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1318,Z2787,(R (R (R Z7422 u16 16) u64 64) u80 80)⟩,⟨(R u103 Z341 103),(R u29 Z1508 29),Z3352,(R u103 Z341 103)⟩,⟨Z564,(R u104 (R u100 Z1863 100) 104),(R (R Z5266 u62 62) u126 126),Z564⟩,⟨(R u93 Z1076 93),(R u109 Z2325 109),Z6428,(R u93 Z1076 93)⟩⟩,⟨⟨(R u65 Z69 65),Z1356,Z2942,(R (R Z7484 u16 16) u80 80)⟩,⟨(R u65 Z446 65),(R u63 (R u29 Z1569 29) 63),Z3637,(R u65 Z446 65)⟩,⟨Z615,(R u109 Z2110 109),Z5535,Z615⟩,⟨Z1134,(R u49 Z2523 49),Z6524,Z1134⟩⟩,⟨⟨(R u65 Z126 65),Z1411,(R u124 Z3035 124),(R u65 Z126 65)⟩,⟨Z501,(R Z1655 u80 80),Z3823,Z501⟩,⟨(R Z721 u80 80),Z2189,Z6024,(R Z721 u80 80)⟩,⟨(R Z1169 u151 151),(R u113 Z2558 113),(R Z6652 u64 64),(R Z1169 u151 151)⟩⟩,⟨⟨Z247,(R (R (R u29 Z1483 29) u61 61) u157 157),(R u124 Z3098 124),Z247⟩,⟨Z542,(R (R Z1791 u33 33) u39 39),(R (R Z5081 u20 20) u84 84),Z542⟩,⟨(R (R Z932 u81 81) u84 84),(R u100 Z2270 100),Z6284,(R (R Z932 u81 81) u84 84)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R u113 Z2614 113),(R (R Z7080 u16 16) u80 80),(R u56 (R u8 Z1211 8) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1327,(R u103 Z2829 103),(R (R Z7442 u16 16) u80 80)⟩,⟨(R u103 Z345 103),(R u93 Z1531 93),Z3417,(R u103 Z345 103)⟩,⟨Z573,(R u109 (R u103 Z1911 103) 109),(R (R Z5345 u20 20) u84 84),Z573⟩,⟨(R Z1091 u81 81),(R u109 (R u103 Z2419 103) 109),Z6456,(R Z1091 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),Z1360,(R u124 Z2987 124),(R (R (R Z7488 u16 16) u64 64) u80 80)⟩,⟨Z472,(R u93 Z1590 93),Z3644,Z472⟩,⟨(R u45 (R u29 Z634 29) 45),Z2136,(R (R Z5661 u62 62) u126 126),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1142,(R u49 Z2528 49),Z6560,Z1142⟩⟩,⟨⟨(R u65 Z130 65),Z1440,(R u124 Z3082 124),(R u65 Z130 65)⟩,⟨Z506,Z1712,Z3868,Z506⟩,⟨(R Z771 u80 80),Z2231,(R Z6100 u64 64),(R Z771 u80 80)⟩,⟨Z1179,(R u49 Z2578 49),Z6676,Z1179⟩⟩,⟨⟨Z281,(R u93 Z1488 93),(R u124 Z3103 124),Z281⟩,⟨Z547,(R u103 Z1808 103),(R (R Z5113 u62 62) u126 126),Z547⟩,⟨(R (R Z959 u17 17) u20 20),(R u124 Z2278 124),(R (R Z6332 u16 16) u80 80),(R (R Z959 u17 17) u20 20)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R Z7195 u16 16) u80 80),(R u56 (R u8 Z1221 8) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1343,(R u56 Z2847 56),(R (R (R Z7452 u16 16) u64 64) u80 80)⟩,⟨(R u8 Z359 8),(R u29 Z1554 29),Z3495,(R u8 Z359 8)⟩,⟨Z580,(R (R (R (R u38 Z1948 38) u40 40) u46 46) u166 166),(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),Z580⟩,⟨Z1114,(R u49 Z2492 49),Z6476,Z1114⟩⟩,⟨⟨(R u1 Z101 1),Z1388,(R u63 Z3011 63),(R u1 Z101 1)⟩,⟨Z488,(R (R (R Z1629 u16 16) u64 64) u160 160),Z3729,Z488⟩,⟨(R u109 (R u93 Z664 93) 109),Z2156,Z5980,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1146,(R u49 Z2532 49),Z6580,Z1146⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R u124 Z1449 124),(R u124 Z3087 124),(R (R Z165 u20 20) u36 36)⟩,⟨Z511,(R u100 Z1753 100),(R (R Z4939 u20 20) u84 84),Z511⟩,⟨(R (R Z906 u17 17) u20 20),Z2239,Z6172,(R (R Z906 u17 17) u20 20)⟩,⟨Z1183,(R u49 Z2589 49),(R (R Z6749 u16 16) u80 80),Z1183⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R u93 Z1493 93),(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R (R Z297 u72 72) u102 102)⟩,⟨Z554,(R u104 (R u100 Z1850 100) 104),(R (R Z5176 u62 62) u126 126),Z554⟩,⟨Z980,(R u109 Z2314 109),(R (R Z6342 u16 16) u80 80),Z980⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R u113 Z2708 113),(R (R Z7298 u16 16) u80 80),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11302 ok11302)
