import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s28131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 85766202163216) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 112155421147200) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 8560027921910960783380) (lf 16443547845) (lf 16443547845))) (node (node (lf 40134925950981) (lf 3285391) (lf 40134925950981) (lf 40134925950981)) (node (lf 16174669997) (lf 95668115193886) (lf 16174669997) (lf 16174669997)) (node (lf 5302231057) (lf 1130493675953225742) (lf 5302231057) (lf 5302231057)) (node (lf 139104396091565) (lf 8707755005684329529380) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1140973581) (lf 548928) (lf 1140973581) (lf 1140973581)) (node (lf 135801968320663) (lf 14227767360) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 1130534361507938372) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 8560262136579375169606) (lf 7852433461) (lf 7852433461))) (node (node (lf 10537312397) (lf 918829992434565166) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 95662746484776) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 9002983960264349253640) (lf 14832804045) (lf 14832804045)) (lf 14093884496544902398014))) (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 139646432772112) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 9298239987019668127816) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 8781388851895389683734) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 524328) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644405983100600336) (lf 1130533258775068692) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 69826438324271) (lf 8560118003799113007142) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46731190509587) (lf 15033720928) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825639465) (lf 117661435084876) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 1099005862830047336) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 9076870070726705397868) (lf 8523800663) (lf 8523800663))) (node (node (lf 105014031999119) (lf 1144014371850010678) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223028280) (lf 1080973869248479272) (lf 175926223028280) (lf 175926223028280)) (node (lf 8523603999) (lf 8560027917512914272268) (lf 8523603999) (lf 8523603999)) (lf 17047617760))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 116553870213136) (lf 11611185293) (lf 11611185293)) (node (lf 15772246155) (lf 1130481580922486792) (lf 15772246155) (lf 15772246155)) (node (lf 131957033582820) (lf 8560262110191096102934) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112711552835723) (lf 107212987154448) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996881045) (lf 138550008840236) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 1044925283906158628) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144045712696983726) (lf 8560172056890246201400) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47830836371475) (lf 89620667285532) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 131955757547606) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 6051171642093026263048) (lf 778333) (lf 778333)) (lf 1112522164304265398)) (node (node (lf 1466531) (lf 1144026466477916236) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 900814488709169196) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 9076473702282449567758) (lf 1892581) (lf 1892581)) (lf 3326217))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 11142328842320922066958) (lf 86871887822876) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 990904631520952460) (lf 1130534357481406472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930667) (lf 7305739405685070168100) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 43432789794827) (lf 10603749406) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407855654) (lf 123157382692916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 1130537658029604902) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 8781713129760258621496) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851410) (lf 112163272884264) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074909) (lf 900806791724859422) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 9002758780282980319240) (lf 1663131) (lf 1663131)) (lf 2056315)) (node (node (lf 30239724199943) (lf 327696) (lf 30239724199943) (lf 30239724199943)) (node (lf 118210990497927) (lf 1135006070465888308) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 8560117990604973473806) (lf 7852597349) (lf 7852597349)) (lf 3359007)))) (node (node (node (node (lf 155659) (lf 3506479) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 819741997224149008) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028805) (lf 918844280381472840) (lf 7047028805) (lf 7047028805)) (node (lf 7449944167) (lf 8707745989688981749780) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1966254) (lf 109961766567966) (lf 1966254) (lf 1966254)) (node (lf 7584096335) (lf 1130531059349127182) (lf 7584096335) (lf 7584096335)) (node (lf 130307497500845) (lf 8560262117887677497380) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 13691543628) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 16912449600) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 1130533262130511942) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 9076861042636729712710) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14832345229) (lf 1144009973803499566) (lf 14832345229) (lf 14832345229)) (node (lf 8523341871) (lf 900819985864507432) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 9076842994153359736840) (lf 14832738461) (lf 14832738461)) (lf 17114783935))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 819750793317302288) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 1135019264605536332) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 8560036930209727168534) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 15033172008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 1130494776001740822) (lf 5839167571) (lf 5839167571)) (node (lf 110620845065368920025317422) (lf 8707745999584586399782) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670547) (lf 16107462768) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416630964) (lf 139651667968076) (lf 12416630964) (lf 12416630964)) (node (lf 5973401673) (lf 1130537662727225452) (lf 5973401673) (lf 5973401673)) (lf 69826975260727)) (node (node (lf 15033680028) (lf 116559171977280) (lf 15033680028) (lf 15033680028)) (node (lf 614467) (lf 954875276826345512) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 7969822179145682452492) (lf 17114587351) (lf 17114587351)) (lf 3195139))) (node (node (node (lf 10000375941) (lf 3375445) (lf 10000375941) (lf 10000375941)) (node (lf 15906218125) (lf 954873077803057168) (lf 15906218125) (lf 15906218125)) (node (lf 5167996941) (lf 1130493675550572552) (lf 5167996941) (lf 5167996941)) (node (lf 131957033566408) (lf 9076861016248450646038) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 112711552966797) (lf 10939383824) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759972) (lf 112161863598126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 1130534359360454692) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194665) (lf 8560181064089500958776) (lf 7584194665) (lf 7584194665))) (node (node (lf 10256777031044682629126) (lf 1134992876326379548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466523) (lf 138553498501216) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 8559964864919107715080) (lf 1827037) (lf 1827037)) (lf 7986913369)) (node (node (lf 88255274378863047984037892) (lf 123156241842254) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 9371846803936382615596) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 7305649321597894688782) (lf 1876131) (lf 1876131)) (lf 3162383))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (node (lf 11745452175) (lf 100066027552796) (lf 11745452175) (lf 11745452175)) (node (lf 1062970472097415308) (lf 738675560435449868) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792429645) (lf 8781478931584518651940) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 81605370651179753903570950) (lf 11544059948) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 1130522266074546232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662547) (lf 9076870042139403075640) (lf 16443662547) (lf 16443662547))) (node (node (lf 237595) (lf 131954482479144) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 9297969747952281223198) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 8707691939896383438856) (lf 6510321741) (lf 6510321741)) (lf 2089211)) (node (node (lf 88859811120682653817520134) (lf 12214255632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963880284776317062) (lf 9298059832039456702516) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 9076689875064563744782) (lf 7315693637) (lf 7315693637)) (lf 3260709)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 100059182333968) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 9371864833728054919240) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 9076861015148939018260) (lf 7449927751) (lf 7449927751))) (node (node (lf 9195012228) (lf 3449251) (lf 9195012228) (lf 9195012228)) (node (lf 12282405043) (lf 117658348077086) (lf 12282405043) (lf 12282405043)) (node (lf 7584096333) (lf 1130537656418992142) (lf 7584096333) (lf 7584096333)) (node (lf 9298240007368015970476) (lf 8781695104366632828964) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10134659219) (lf 639043) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 116561655005256) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 1044953871208480856) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980628) (lf 9003056061838852423768) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10551816850382935736334) (lf 963869287243235380) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325175) (lf 116553870213160) (lf 17114325175) (lf 17114325175)) (node (lf 6510338127) (lf 6789041407241773760524) (lf 6510338127) (lf 6510338127)) (lf 17114833137))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 98961281417232) (lf 59926403915789) (lf 59926403915789)) (node (lf 972888033719779464) (lf 1008922871206674510) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1908841) (lf 9002839852772854530070) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3473791) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517816152213) (lf 98967589650476) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1130494776941264932) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 8707836071577133973542) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136348821) (lf 16913031292) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 16107044942) (lf 516147) (lf 516147)) (node (lf 12691792317210438565960) (lf 1130538762238869612) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 135805995245751)) (node (node (lf 1335331) (lf 138549404860480) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 1135019264605519912) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 7969876222341210996748) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 954875276826345488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7315496973) (lf 1130504670667014152) (lf 7315496973) (lf 7315496973)) (node (lf 16040960235) (lf 7305658340891777351716) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707914) (lf 131954482479120) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424645268) (lf 131953073193006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 1130504672680280102) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194345) (lf 9076689898154307928120) (lf 16175194345) (lf 16175194345))) (node (node (lf 118208171532435) (lf 1134996726899245086) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 139654889193596) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 7969732104954111623176) (lf 1810587) (lf 1810587)) (lf 7986683961)) (node (node (lf 125906229502117) (lf 1008922875703066708) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 1135001672419491884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 8781388847497343172622) (lf 1892515) (lf 1892515)) (lf 3195157))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 10469621788) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1130511268005314572) (lf 7449731143) (lf 7449731143)) (node (lf 132507057873101) (lf 7969876235535350530084) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96217938911367) (lf 11677491246) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505339063) (lf 117659958689846) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 1071957876786708536) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 9076689904751377694788) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269907) (lf 819749701120606252) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 7896125284738862252062) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 7305793433487435923464) (lf 6241820701) (lf 6241820701)) (lf 14020088513050675347516)) (node (node (lf 127005338427527) (lf 638992) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 1008906378532094006) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 8707908115977032499214) (lf 6778560549) (lf 6778560549)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 3154468875) (lf 5234819088) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745161) (lf 1144024264971239496) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 7305649325995941199894) (lf 6912794663) (lf 6912794663))) (node (node (lf 13422895238) (lf 3219847) (lf 13422895238) (lf 13422895238)) (node (lf 16308953267) (lf 139648580960286) (lf 16308953267) (lf 16308953267)) (node (lf 6510157841) (lf 1130494775867523092) (lf 6510157841) (lf 6510157841)) (node (lf 69826572574799) (lf 9003083054849314373668) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 138551887888456) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 1130537661385048152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041811574325428) (lf 9076897081329353392216) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12819095703) (lf 963870386754863158) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702584) (lf 109956397858856) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604055) (lf 6789140486433576091660) (lf 8523604055) (lf 8523604055)) (lf 139654890127584))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 11611234445) (lf 100060793061392) (lf 11611234445) (lf 11611234445)) (node (lf 1044953874296242312) (lf 9298167936022699835476) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 108807456308923179341512744) (lf 8707745990788493377558) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000833945388945089052676) (lf 1335312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447573) (lf 11543363628) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929188018558074372242) (lf 891802890870751259) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 9003056034351061729318) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087519248530) (lf 774708756574732316) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564861) (lf 123159530176596) (lf 1564861) (lf 1564861)) (node (lf 123709622493385) (lf 6789032397843495747592) (lf 123709622493385) (lf 123709622493385)) (lf 135805189939383)) (node (node (lf 417827) (lf 112155421147171) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 139646433083432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 6051198666989325418510) (lf 843877) (lf 843877)) (lf 3178761))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (node (lf 34637770711055) (lf 131948912164880) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629957) (lf 1130522262853320712) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 8781397866791225835556) (lf 16040943787) (lf 16040943787))) (node (node (lf 25839664226315) (lf 10940022812) (lf 25839664226315) (lf 25839664226315)) (node (lf 65424767508519) (lf 12080119860) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 1044926383417786406) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175177961) (lf 8707908139066776682552) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782210711) (lf 10939269160) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 1134992876326158364) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 6789149491433807593480) (lf 1728715) (lf 1728715)) (lf 7047159865)) (node (node (lf 1026919682161262724) (lf 1144037461594194016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 1135002771931119662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 7969741115451901263886) (lf 1990819) (lf 1990819)) (lf 3391773))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 138548935098396) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104501263) (lf 1130534357749841932) (lf 52232104501263) (lf 52232104501263)) (node (lf 130307900154029) (lf 9002893903664964468772) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95668115988618) (lf 12215148598) (lf 95668115988618) (lf 95668115988618)) (node (lf 100617327796375) (lf 139650191573046) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 1130512371275055172) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 9076770969544670511172) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 51129237020685) (lf 954857689941966892) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592311) (lf 900814488306286632) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 7969885227341442498568) (lf 15101305045) (lf 15101305045)) (lf 9335178535360133824700)) (node (node (lf 1035923583015338118) (lf 16107044880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 1135007169977630774) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 6789140490831622602772) (lf 15638241445) (lf 15638241445)) (lf 3326247))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 954848888546885648) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964745) (lf 123151745400896) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 8781388850795878055956) (lf 16443547813) (lf 16443547813))) (node (node (lf 40134926016521) (lf 3309935) (lf 40134926016521) (lf 40134926016521)) (node (lf 1425580) (lf 98966650126366) (lf 1425580) (lf 1425580)) (node (lf 6510207049) (lf 1130494775464869902) (lf 6510207049) (lf 6510207049)) (node (lf 132507057627309) (lf 8781541981979301953572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140973577) (lf 1597504) (lf 1140973577) (lf 1140973577)) (node (lf 7010591510958326464662) (lf 14362001472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 1130537660042870852) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329169461) (lf 8781623065464292442182) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12684861589) (lf 1008901984982138926) (lf 12684861589) (lf 12684861589)) (node (lf 4228309023) (lf 900818886352863272) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 8707908112678497615880) (lf 16980353237) (lf 16980353237)) (lf 14093884496544365527102))) (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 900814488306286608) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 9372026963314640552008) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 9002749780780306956310) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 13422362664) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716463577138528272) (lf 1130534358286712852) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 69826438291535) (lf 8707691956389057855526) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801187861) (lf 15033172035) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 123158993305676) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348821) (lf 1130537662458789992) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800631) (lf 9076897092324469669996) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140077751713934) (lf 109962102112320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223011896) (lf 1135017065582231592) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101321431) (lf 8707601870102859120652) (lf 15101321431) (lf 15101321431)) (lf 16913400032))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 15906218149) (lf 138546787123216) (lf 15906218149) (lf 15906218149)) (node (lf 1053954476615417994) (lf 1130484879457419272) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110461640) (lf 9002983967960930648086) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049477) (lf 2684641296) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702859460773) (lf 139649520484396) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972254741) (lf 1130531060825522212) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 9002893914660080746552) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371463) (lf 85767142006812) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564843) (lf 138552827412566) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 6124958618387998687240) (lf 761883) (lf 761883)) (lf 1144050110474928310)) (node (node (lf 1351717) (lf 116561319460942) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 8265042159511796252716) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 6125057700878335901710) (lf 1925349) (lf 1925349)) (lf 3178765))) (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 10469310492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062962225558880396) (lf 1130537656016338952) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792478797) (lf 7969822192339821985828) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43433863536651) (lf 13087522846) (lf 43433863536651) (lf 43433863536651)) (node (lf 93696104730989123407855638) (lf 131953475846196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1130538757541249062) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896947) (lf 9003074058645175894072) (lf 7986896947) (lf 7986896947))) (node (node (lf 963870385950048390) (lf 13086867496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107765) (lf 7379472335485979164702) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 7305739390291907379208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1024123)) (node (node (lf 88858040197222780681601030) (lf 11543085072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007083520135) (lf 900818886755680308) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047258181) (lf 8781478919489890746382) (lf 7047258181) (lf 7047258181)) (lf 3490079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 86865713807376) (lf 31338833158153) (lf 31338833158153)) (node (lf 4899512329) (lf 8265060189303468556360) (lf 4899512329) (lf 4899512329)) (node (lf 7047274567) (lf 8707836061681529323540) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205152082650513412) (lf 3375481) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1966252) (lf 112160789856286) (lf 1966252) (lf 1966252)) (node (lf 6510206993) (lf 1130533258372415502) (lf 6510206993) (lf 6510206993)) (node (lf 139104127393965) (lf 8707836070477622345764) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 13690830915) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 17046683712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 1130534361642156102) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 9076897071433748742214) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 121506572181645) (lf 918833290969448500) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341855) (lf 1008906378532012072) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 9003074032256896827400) (lf 16980353181) (lf 16980353181)) (lf 17114718431))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 963865983540641808) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 1144026463994495052) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 7305739397988488773654) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 16107044904) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718232147) (lf 1130531059885998102) (lf 7718232147) (lf 7718232147)) (node (lf 110621361578709332299202606) (lf 7969885243834116915238) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117110136283283) (lf 16107044931) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515702) (lf 14227767374) (lf 1515702) (lf 1515702)) (node (lf 6510288981) (lf 1108015258624950299) (lf 6510288981) (lf 6510288981)) (lf 69826975031351)) (node (node (lf 15033680028) (lf 123156241842240) (lf 15033680028) (lf 15033680028)) (node (lf 680003) (lf 963882476215304232) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 8781478918390379118604) (lf 14967038111) (lf 14967038111)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1080973869248479248) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315497029) (lf 747682759421771784) (lf 7315497029) (lf 7315497029)) (node (lf 7449976939) (lf 9076897045045469675542) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 13086867472) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759956) (lf 11677581358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 1130537657895387172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 8707755016679445807160) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256777044238822162438) (lf 89620801503262) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056371) (lf 139653010145376) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 8707538817509052563464) (lf 1810643) (lf 1810643)) (lf 7986913337)) (node (node (lf 88255274414891845003001860) (lf 131954482479182) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 954857684640317484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 7969732108252646506510) (lf 1925351) (lf 1925351)) (lf 3211535))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 16040452267) (lf 10469507100) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 1130493675819008012) (lf 5302214727) (lf 5302214727)) (node (lf 68726792233005) (lf 9002839860469435924516) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81605370723237347941498886) (lf 11543273516) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135802102669491) (lf 112162400469046) (lf 135802102669491) (lf 135802102669491)) (node (lf 9002984002601856041108) (lf 1044936279022436408) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662515) (lf 9076897063737167347768) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 138549404860456) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 900806792127774750) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 8781478916191355863048) (lf 8389402717) (lf 8389402717)) (lf 2056435)) (node (node (lf 88859811120685952352403462) (lf 524304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 8265096207105371308084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 8560262105793049591822) (lf 7315693605) (lf 7315693605)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378424328) (lf 4295294992) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7047159881) (lf 954873077803106376) (lf 7047159881) (lf 7047159881)) (node (lf 7449927719) (lf 6125057705276382412822) (lf 7449927719) (lf 7449927719))) (node (node (lf 109960357789828) (lf 3506553) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 123155906297886) (lf 12148170899) (lf 12148170899)) (node (lf 6510190609) (lf 1130538755930636302) (lf 6510190609) (lf 6510190609)) (node (lf 9298226494919463764140) (lf 9003056033251550101540) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013707411) (lf 1597518) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 117661166649416) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 1130531064315183192) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 9076843038133824847960) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960982613777399830) (lf 1008905283517022260) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 123151745286184) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 6051198665889813790732) (lf 8523620447) (lf 8523620447)) (lf 17114833121))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 954862082686615568) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044945627757707400) (lf 1144030862041055310) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584161865) (lf 9076626829067826954262) (lf 7584161865) (lf 7584161865))) (node (node (lf 42334217707533) (lf 3506559) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 11543248940) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 1130504672546062372) (lf 16309215443) (lf 16309215443)) (node (lf 140203773485231) (lf 8781623047872106397734) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283269) (lf 17046986878) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 16912449614) (lf 516139) (lf 516139)) (node (lf 123709622509781) (lf 1130537662861443182) (lf 123709622509781) (lf 123709622509781)) (lf 140204310323415)) (node (node (lf 303139) (lf 139648916504640) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 1144026463994478632) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 8707836057283482812428) (lf 1843423) (lf 1843423)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1135019264605519888) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1130511267736879112) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 7969741127546529169444) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828892453707908) (lf 138549404860432) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 1130511269750145062) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175194345) (lf 8560262128882793775160) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782145171) (lf 1134993975838007326) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 85766202261532) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 8560027915313891016712) (lf 1827027) (lf 1827027)) (lf 7852597337)) (node (node (lf 810742502000967812) (lf 1008923975214694486) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 8264961095818015064110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 9002749776382260445198) (lf 1990891) (lf 1990891)) (lf 3277077))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 12819226767) (lf 117658213859356) (lf 12819226767) (lf 12819226767)) (node (lf 5302181903) (lf 1130512367516958732) (lf 5302181903) (lf 5302181903)) (node (lf 132507057873069) (lf 8560172045895129923620) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783713206178758790) (lf 12080930868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 1130534360702631992) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 8560262135479863541828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 94568939257900) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 963857187447881758) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 7969876220142187741192) (lf 8389369933) (lf 8389369933)) (lf 14020088513050675216444)) (node (node (lf 127005875298439) (lf 14227767312) (lf 127005875298439) (lf 127005875298439)) (node (lf 4899528773) (lf 9371846809433940754486) (lf 4899528773) (lf 4899528773)) (node (lf 15906709733) (lf 9076861011850404134926) (lf 15906709733) (lf 15906709733)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 116553870016528) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125765) (lf 8265096218100487585864) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 7969732112650693017622) (lf 16040927463) (lf 16040927463))) (node (node (lf 13422895236) (lf 3375485) (lf 13422895236) (lf 13422895236)) (node (lf 16308920467) (lf 11677319208) (lf 16308920467) (lf 16308920467)) (node (lf 7583899665) (lf 1130504671472320532) (lf 7583899665) (lf 7583899665)) (node (lf 69826572574767) (lf 9076870031144286797860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161436819) (lf 14362001443) (lf 14161436819) (lf 14161436819)) (node (lf 3825655849) (lf 139651399532616) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 1130538760896692312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 8781713156148537688168) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 1008906383028650038) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047702584) (lf 954873077803057192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054815) (lf 7231862344203410636812) (lf 6376054815) (lf 6376054815)) (lf 17047716080))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 1144014369366392848) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9298239993616737894484) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 9076680872263355498518) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017446539126980612) (lf 548880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 117659287601196) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 891802896575283236) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 9076843010646034153510) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087049461892) (lf 783715955829489692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 131955623329876) (lf 1548467) (lf 1548467)) (node (lf 123159866687700) (lf 7969624018563054534664) (lf 123159866687700) (lf 123159866687700)) (lf 1144050111280365782)) (node (node (lf 1351843) (lf 112163272900684) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 1008923970718318632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 6051207674188580175886) (lf 876645) (lf 876645)) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 138546787237904) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 1044920334828765192) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 9002758795676143108132) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603766799) (lf 10469531676) (lf 25840603766799) (lf 25840603766799)) (node (lf 30239992635415) (lf 109963242962996) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 1130531060959739942) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974509) (lf 8781695115361749106744) (lf 1974509) (lf 1974509))) (node (node (lf 118209782145159) (lf 109964249595944) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 9298059818845317169180) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 7969741112153366380552) (lf 2056403) (lf 2056403)) (lf 1693418338862825560)) (node (node (lf 1368103) (lf 1144052854756982908) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8264961099116549947444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 8560036925811680657422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473693))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 139648446742556) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 1130537656284774412) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823949) (lf 9076680879959936892964) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95668115988614) (lf 12214362166) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968418983) (lf 13422362688) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 1130522266879852612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566565) (lf 8707908145663846449220) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478020865789331144716) (lf 963864889196724268) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 1008900880973791272) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 8560181037701221892104) (lf 15101305037) (lf 15101305037)) (lf 2089087)) (node (node (lf 1035927981061849222) (lf 16912449552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286983) (lf 1144014369366589494) (lf 5973286983) (lf 5973286983)) (node (lf 16443613413) (lf 7231862348601457147924) (lf 16443613413) (lf 16443613413)) (lf 3522857))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 1134992876326060048) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 1135023662652096576) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 9076536755975767752724) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740061023700435124228) (lf 3482023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16107552940) (lf 100066161770526) (lf 16107552940) (lf 16107552940)) (node (lf 7583948873) (lf 1130511268139532302) (lf 7583948873) (lf 7583948873)) (node (lf 139104127590605) (lf 9002902910864219226148) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140957193) (lf 13422362691) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 15033172032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 1130538759554515012) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576213) (lf 9002983994349209714758) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14832345237) (lf 1080959579020197934) (lf 14832345237) (lf 14832345237)) (node (lf 8523341879) (lf 918833285130780712) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 8781695088973470040072) (lf 14832803997) (lf 14832803997)) (lf 115457101795695841518534718))) (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 1135001672419213328) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 963882476215320652) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 9076536757075279380502) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 13690830888) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473472877395984) (lf 1130537656821645332) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 69826438094895) (lf 8781478932684030279718) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10182981059645083369476) (lf 15033983072) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416630964) (lf 131955086458956) (lf 12416630964) (lf 12416630964)) (node (lf 5973401685) (lf 1130538761970434152) (lf 5973401685) (lf 5973401685)) (lf 7986667575)) (node (node (lf 15100797085) (lf 112161125400640) (lf 15100797085) (lf 15100797085)) (node (lf 565315) (lf 1144024264971190312) (lf 565315) (lf 565315)) (node (lf 17114603743) (lf 8781388846397831544844) (lf 17114603743) (lf 17114603743)) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 12684992653) (lf 918844280247222288) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 1130485978969063432) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 8707908120375079010326) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093893) (lf 95668450738192) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322458773) (lf 11677466670) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 1130533259848810532) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211053) (lf 9076680890955053170744) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832447049751) (lf 1008895937198424092) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 139652339056726) (lf 2056383) (lf 2056383)) (node (lf 778267) (lf 6789041405042750504968) (lf 778267) (lf 778267)) (lf 9372058511608756486326)) (node (node (lf 29140078370853) (lf 117658683621454) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 8855337969871575646252) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 6789140487533087719438) (lf 1990885) (lf 1990885)) (lf 3195149))) (node (node (node (lf 2617434119) (lf 3195235) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 94568469331996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097464460) (lf 1130538755527983112) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 8560118002699601379364) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863667727) (lf 1335336) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104703966975552176150) (lf 139650057355316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 1130511270958104632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111830139851395719213236274) (lf 9076861034940148318264) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 963870386419851398) (lf 116561319460904) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094009373) (lf 7895981169550786134046) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 7969822176946659196936) (lf 1810525) (lf 1810525)) (lf 1040507)) (node (node (lf 88859811120685952419553314) (lf 11677319184) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 127008023044231) (lf 7822320306140008218676) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 9002839848374808018958) (lf 7047258149) (lf 7047258149)) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 1134993975837704208) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 8855355999663247949896) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 9002983966861419020308) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152083120300038) (lf 3408249) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1466419) (lf 10603839518) (lf 1466419) (lf 1466419)) (node (lf 7583948817) (lf 1071941932995690510) (lf 7583948817) (lf 7583948817)) (node (lf 9298240007368016167116) (lf 8781623046772594769956) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3422724115) (lf 13691805772) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 112163608428616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 1130537660177088582) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 8707908156658962727000) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414155484147122316) (lf 107214463942708) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 1144014369366392872) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 9076861008551869251592) (lf 1826911) (lf 1826911)) (lf 17114718399))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 1135002771930857488) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906121) (lf 8265096220299510841420) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 7969822184643240591382) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 16912449576) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 1130533258909286422) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 8560181054193896308774) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626117) (lf 16912769148) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515700) (lf 14362001486) (lf 1515700) (lf 1515700)) (node (lf 5973385289) (lf 1108015261108060268) (lf 5973385289) (lf 5973385289)) (lf 140204310421719)) (node (node (lf 1835166) (lf 131952334995520) (lf 1835166) (lf 1835166)) (node (lf 1614019) (lf 1008918473160097832) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 9002839847275296391180) (lf 17114587295) (lf 17114587295)) (lf 3260675))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 1135017065582231568) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167947789) (lf 1130494775062216712) (lf 5167947789) (lf 5167947789)) (node (lf 7449960491) (lf 6789149506826970382372) (lf 7449960491) (lf 7449960491))) (node (node (lf 918820095354028164) (lf 117658683621392) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002839869819446395028) (lf 117659421818926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 1130538757407031332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194349) (lf 8781541992974418231352) (lf 16175194349) (lf 16175194349))) (node (node (lf 10256777044239291965446) (lf 107212987547678) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1400987) (lf 138554572243056) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 6125057697579801018376) (lf 1810635) (lf 1810635)) (lf 7986815065)) (node (node (lf 88255274414894044026257412) (lf 138551552344142) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 1008900880974069804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 8560027918612425900046) (lf 1990887) (lf 1990887)) (lf 3244303))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 12819226791) (lf 109961632350236) (lf 12819226791) (lf 12819226791)) (node (lf 5302214671) (lf 1130494775330652172) (lf 5302214671) (lf 5302214671)) (node (lf 110016824881924623630630988) (lf 9076626836764408348708) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81605370723245044590043142) (lf 11677319203) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015777091751) (lf 12214452278) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1130531062167699512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 7969885260326791331908) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 138551552344104) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 8855337962174994251806) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 9002839845076273135624) (lf 6510321693) (lf 6510321693)) (lf 2056427)) (node (node (lf 100617059360903) (lf 13422362640) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 8781623034677966864398) (lf 7852564549) (lf 7852564549)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 109955994943504) (lf 1400875) (lf 1400875)) (node (lf 5973286921) (lf 1080973869248528456) (lf 5973286921) (lf 5973286921)) (node (lf 7986798663) (lf 6789140491931134230550) (lf 7986798663) (lf 7986798663))) (node (node (lf 109960357789828) (lf 3539321) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308936883) (lf 131951999451166) (lf 16308936883) (lf 16308936883)) (node (lf 7583932433) (lf 738675560972320788) (lf 7583932433) (lf 7583932433)) (node (lf 9298240007367613317292) (lf 9076843009546522525732) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161191059) (lf 14228414548) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 123158724870216) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 1130533263338471512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513849524) (lf 9003074076237361938520) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10551960982613777399822) (lf 1144013272338382900) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 138546787123240) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 6051207673089068548108) (lf 6510338079) (lf 6510338079)) (lf 17114734817))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 1135006070465789968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262138234951729288) (lf 1080981565829988430) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584161833) (lf 7305793441184017317910) (lf 7584161833) (lf 7584161833))) (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 109962706092076) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 882795697320525860) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 9002983976757023670310) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810733704834072708) (lf 17046683715) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 417835) (lf 17046683726) (lf 417835) (lf 417835)) (node (lf 119311441764553) (lf 1130538762373087342) (lf 119311441764553) (lf 119311441764553)) (lf 140204310323383)) (node (node (lf 319523) (lf 918844280247222307) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 116553870327848) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 8707908114877520871436) (lf 1843421) (lf 1843421)) (lf 3514795))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 1144026463994478608) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 1130512367248523272) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8560036937906308562980) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 138551552344080) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 139649654702126) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 1130512369261789222) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974511) (lf 9002983986652628320312) (lf 1974511) (lf 1974511))) (node (node (lf 100615985488007) (lf 1144003926154002462) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 900805692213231644) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 8707601867903835865096) (lf 1827019) (lf 1827019)) (lf 7852597305)) (node (node (lf 1026919682631049378) (lf 1135024764781297750) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 1008901980485582894) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 9076536752677232869390) (lf 1925283) (lf 1925283)) (lf 3162391))) (node (node (node (lf 11208351879) (lf 3359083) (lf 11208351879) (lf 11208351879)) (node (lf 16040583343) (lf 123155772080156) (lf 16040583343) (lf 16040583343)) (node (lf 6375989263) (lf 1130531059214909452) (lf 6375989263) (lf 6375989263)) (node (lf 139104127639757) (lf 8707745998485074772004) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 86871016292486) (lf 12080144436) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669479) (lf 131953610063926) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 1130537659237564472) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 8707836088069808390212) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 918828892922937388) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 9298113863140357341214) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 8560172030501967134728) (lf 6241755165) (lf 6241755165)) (lf 14020088513050138345532)) (node (node (lf 819750800901554310) (lf 14362001424) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 8265060179407863906358) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 6051207677487115059220) (lf 16443580645) (lf 16443580645)) (lf 3260711)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 123151745089552) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 8855392028460266979400) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 8560027923010472411158) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 12080021544) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7584096273) (lf 1130511268542185492) (lf 7584096273) (lf 7584096273)) (node (lf 62129856700463) (lf 7305739406784581795878) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 13690847308) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061472918) (lf 1130533264412213352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800691) (lf 9076861061328427384936) (lf 8523800691) (lf 8523800691))) (node (node (lf 12819095695) (lf 1080963977066709046) (lf 12819095695) (lf 12819095695)) (node (lf 1441187619047702584) (lf 963880277192015912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604047) (lf 7305649320498383061004) (lf 8523604047) (lf 8523604047)) (lf 17047716064))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 112155286831120) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 137997836312584) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 8560181045397803286550) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049483) (lf 85766403489808) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025317) (lf 123156845821996) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 891802894427799588) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144046262788374702) (lf 9076861025044543668262) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 954862087519248516) (lf 89620667170844) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548459) (lf 139652204838996) (lf 1548459) (lf 1548459)) (node (lf 123159866687688) (lf 8559919828922833928200) (lf 123159866687688) (lf 123159866687688)) (lf 1144050111280365750)) (node (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1144037459110920232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 7305586271203111387150) (lf 827459) (lf 827459)) (lf 3260681))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 1135023662652096528) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 1130531058946473992) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 9076545771971115532324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789811215) (lf 13087506460) (lf 43432789811215) (lf 43432789811215)) (node (lf 65425170161703) (lf 112162266251316) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704738771093) (lf 1130533259983028262) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974505) (lf 9003056044246666379320) (lf 1974505) (lf 1974505))) (node (node (lf 819742003734659206) (lf 112155286634531) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389140541) (lf 1144000075715428380) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 8560036922513145774088) (lf 1728667) (lf 1728667)) (lf 1693418338862694456)) (node (node (lf 30239724216359) (lf 10469212176) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 954862082686713908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 7305739393590442262542) (lf 1876069) (lf 1876069)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 10603528222) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510207053) (lf 1130538755796418572) (lf 6510207053) (lf 6510207053)) (node (lf 132507057823917) (lf 7969885242734605287460) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 783713206178758790) (lf 524323) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 13690830912) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 1130531062973005892) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 9003074065242245660740) (lf 8389566549) (lf 8389566549))) (node (node (lf 10478164998020038606868) (lf 1008900885470511148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 1135001672419213352) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 8560262102494514708488) (lf 16980386013) (lf 16980386013)) (lf 69826975227967)) (node (node (lf 8486322024707295297670) (lf 17046683664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028807) (lf 9371954895824997842998) (lf 7047028807) (lf 7047028807)) (node (lf 15906676933) (lf 7305649324896429572116) (lf 15906676933) (lf 15906676933)) (lf 3375405))))) (node (node (node (node (node (lf 548871) (lf 3457327) (lf 548871) (lf 548871)) (node (lf 57728185999399) (lf 783713199668314128) (lf 57728185999399) (lf 57728185999399)) (node (lf 5973286981) (lf 1144037459110920256) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 9002839851673342902292) (lf 1892455) (lf 1892455))) (node (node (lf 9740205138888510980100) (lf 3359091) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16107552940) (lf 10603724830) (lf 16107552940) (lf 16107552940)) (node (lf 5302198289) (lf 1130512367651176462) (lf 5302198289) (lf 5302198289)) (node (lf 139104127590573) (lf 9076689887159191650340) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1224988445433233416) (lf 13423370312) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 16107044928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 1130531063107223622) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 9076843028238220197958) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12684861581) (lf 1135002774548742190) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 1008905279020367912) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 9003056017858387312648) (lf 16980353229) (lf 16980353229)) (lf 17114783983))) (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 810743593928343568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 1080976068271784012) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 6789149499130388987926) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 639016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 1130538756333289492) (lf 1728595) (lf 1728595)) (node (lf 110621361578709332567834670) (lf 9002839861568947552294) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 99516339626131) (lf 16107044899) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416630964) (lf 138552156323916) (lf 12416630964) (lf 12416630964)) (node (lf 6510288983) (lf 1130534364192292972) (lf 6510288983) (lf 6510288983)) (lf 69826975260759)) (node (node (lf 1294492) (lf 10939383872) (lf 1294492) (lf 1294492)) (node (lf 581699) (lf 112155421147176) (lf 581699) (lf 581699)) (node (lf 15101321375) (lf 9002749775282748817420) (lf 15101321375) (lf 15101321375)) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 15906349229) (lf 109956397858832) (lf 15906349229) (lf 15906349229)) (node (lf 5167996997) (lf 738675560167014408) (lf 5167996997) (lf 5167996997)) (node (lf 131957033582792) (lf 9076843001849941131286) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112711552835717) (lf 10939269136) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 109962840309806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327672045589) (lf 1071946881670430756) (lf 64327672045589) (lf 64327672045589)) (node (lf 7584211049) (lf 7969885253729721565240) (lf 7584211049) (lf 7584211049))) (node (node (lf 10256632915856606773254) (lf 1080949679992627228) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466539) (lf 131956428636256) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 8559928836122088685576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 7986913385)) (node (node (lf 88253503491431971867082756) (lf 117660831105102) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 9298059827641410191404) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 7231862345302922264590) (lf 1876163) (lf 1876163)) (lf 3244301))) (node (node (node (lf 4764917767) (lf 3228003) (lf 4764917767) (lf 4764917767)) (node (lf 11745452199) (lf 95667980976156) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 1130484879725854732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 8707691955289546227748) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81604190059559036492267526) (lf 11543085091) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104730989123407757334) (lf 12214337590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 1130512370469748792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896691) (lf 9003083065844430651448) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551422750854) (lf 131948912074792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 7822230222052832739358) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 8560117987306438590472) (lf 6510321749) (lf 6510321749)) (lf 2072827)) (node (node (lf 88859811084653856798556166) (lf 12080021520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575462789314) (lf 8855337974269622157364) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852630117) (lf 7969885230639977381902) (lf 7852630117) (lf 7852630117)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 95660598951952) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 9298077857433082495048) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 8707908119275567382548) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205152083120300036) (lf 3424633) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3691421747) (lf 116558836432926) (lf 3691421747) (lf 3691421747)) (node (lf 6510190665) (lf 1130534357884059662) (lf 6510190665) (lf 6510190665)) (node (lf 9298240007368016167084) (lf 8707908128071660404772) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5570207763) (lf 1335374) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 13422411848) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1130538759688732742) (lf 118211661586583) (lf 118211661586583)) (node (lf 134705544077493) (lf 8781695132953935151192) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1302559) (lf 954862087988478004) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 109955995140136) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 6051171644292049518604) (lf 6510338135) (lf 6510338135)) (lf 9408965512754617893054))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 33538124849165) (lf 98960341893136) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044953874296258756) (lf 9371909871923351961676) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870068535266164902) (lf 8560117995003019984918) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3441023) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025331) (lf 17046683688) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 747687708499165220) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 8560262118987189125158) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 16912449603) (lf 117108525670533) (lf 117108525670533)) (node (lf 516157) (lf 15033172046) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 1108015258960576620) (lf 6510288969) (lf 6510288969)) (lf 140204310421687)) (node (node (lf 1835164) (lf 131948912074816) (lf 1835164) (lf 1835164)) (node (lf 1630403) (lf 1080976068271767592) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 9076626823570268815372) (lf 1843297) (lf 1843297)) (lf 3293443))) (node (node (node (lf 11074183301) (lf 3277145) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 112155421147152) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241755149) (lf 828747552714588168) (lf 6241755149) (lf 6241755149)) (node (lf 109412288176133265261412394) (lf 7231871364596804927524) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 918828891447050372) (lf 117660831105040) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 123156980039726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530437) (lf 828753601303609382) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194349) (lf 9002902921859335503928) (lf 16175194349) (lf 16175194349))) (node (node (lf 100615985488019) (lf 1008895937332641822) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 139654083887216) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 6789140484234552836104) (lf 2056413) (lf 2056413)) (lf 7986815033)) (node (node (lf 99517413499013) (lf 139648916504654) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 1080958476085739564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 8707601871202370748430) (lf 1892547) (lf 1892547)) (lf 3457297))) (node (node (node (lf 11208302727) (lf 3228009) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 112160655638556) (lf 11745419407) (lf 11745419407)) (node (lf 6375989319) (lf 1130504670935449612) (lf 6375989319) (lf 6375989319)) (node (lf 110016382146554406048989228) (lf 7305793448880598712356) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911371) (lf 11678277678) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015777091735) (lf 116560447045686) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 1130533261190987832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880243) (lf 8560181070686570725444) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 810742501865848876) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 9298059819944828796958) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 9076626821371245559816) (lf 8389369941) (lf 8389369941)) (lf 2072701)) (node (node (lf 127005875364007) (lf 13690830864) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 900819985864589366) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 9076770939857856561166) (lf 7852564517) (lf 7852564517)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 112155286634512) (lf 3154485291) (lf 3154485291)) (node (lf 7047028745) (lf 1135017065582280776) (lf 7047028745) (lf 7047028745)) (node (lf 7986798631) (lf 7231862349700968775702) (lf 7986798631) (lf 7986798631))) (node (node (lf 109960357789828) (lf 3187075) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282388627) (lf 138549069316126) (lf 12282388627) (lf 12282388627)) (node (lf 7584096329) (lf 1130493676355878932) (lf 7584096329) (lf 7584096329)) (node (lf 1957999) (lf 9076861023945032040484) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 131954818023496) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191327264458147414166) (lf 1098997064119549979) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1103514964915290292) (lf 9076861052532334362712) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671546511) (lf 107214598160438) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 918844280247222312) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 6125057699778824273932) (lf 6376054863) (lf 6376054863)) (lf 16980517089))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 11611234469) (lf 918834384642424848) (lf 11611234469) (lf 11611234469)) (node (lf 1044953874296258696) (lf 1144052852273938510) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047028777) (lf 7969876227838769135638) (lf 7047028777) (lf 7047028777))) (node (node (lf 80999653353768227677749252) (lf 1335363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447589) (lf 112161729380396) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 1130511269615927332) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788374758) (lf 8707908129171172032550) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954848892909928580) (lf 17047249022) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558540946620442) (lf 117661971955796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509769) (lf 1130538762775740532) (lf 123709622509769) (lf 123709622509769)) (lf 140204310192311)) (node (node (lf 352291) (lf 109956397858851) (lf 352291) (lf 352291)) (node (lf 97926681115943860034904130) (lf 117653516173352) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843417) (lf 9076861010750892507148) (lf 1843417) (lf 1843417)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 117653516173328) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 972862740790706184) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 8707610890496253411364) (lf 16040943819) (lf 16040943819))) (node (node (lf 17043571204107) (lf 139648916504592) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339772698647) (lf 100067638165556) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 1130522264866586662) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175177961) (lf 9076770962947600744504) (lf 16175177961) (lf 16175177961))) (node (node (lf 118208171532423) (lf 94568939094056) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 954848888546983964) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 9002749773083725561864) (lf 2056415) (lf 2056415)) (lf 7852466233)) (node (node (lf 1026915284114751620) (lf 1135030262339436640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848834) (lf 918829986730311726) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990851) (lf 6789149494732342476814) (lf 1990851) (lf 1990851)) (lf 3277079))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 131951865233436) (lf 16040452239) (lf 16040452239)) (node (lf 7449731087) (lf 1130533258238197772) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639725) (lf 8781532974780047196196) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95667109314694) (lf 13087703092) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669463) (lf 138550679928886) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 1130538758749208632) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566579) (lf 9002983993249698086980) (lf 8389566579) (lf 8389566579))) (node (node (lf 33537050976269) (lf 94568939372588) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 94562295316520) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 8707745983091911983112) (lf 8389369885) (lf 8389369885)) (lf 16980549869)) (node (node (lf 1035927981531652258) (lf 15033171984) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 1008906378532208694) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 6125057704176870785044) (lf 15638241477) (lf 15638241477)) (lf 3309863)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 138546786926608) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 8855401035659521736776) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 8707601875600417259542) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 12214255656) (lf 1482805) (lf 1482805)) (node (lf 12396716473472877428808) (lf 1130531059751780372) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 69826438324303) (lf 7969822193439333613606) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 116561923440716) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1130534363923857512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 9076897090125446414440) (lf 7986896951) (lf 7986896951))) (node (node (lf 14966579343) (lf 1135007172595253302) (lf 14966579343) (lf 14966579343)) (node (lf 175926223028284) (lf 1008916274136809512) (lf 175926223028284) (lf 175926223028284)) (node (lf 6375989279) (lf 7969732107153134878732) (lf 6375989279) (lf 6375989279)) (lf 139654890127584))) (node (node (node (lf 4630814725) (lf 3260743) (lf 4630814725) (lf 4630814725)) (node (lf 12684992677) (lf 5235015696) (lf 12684992677) (lf 12684992677)) (node (lf 13758980235) (lf 1130480481410842632) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 9002902903167637831702) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093899) (lf 89620801110032) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025301) (lf 131952938975276) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158293) (lf 1130512369127571492) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144046262788341934) (lf 7969876246530466807864) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1237015) (lf 918823944650850332) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 123159664394326) (lf 2056381) (lf 2056381)) (node (lf 123159866671304) (lf 8707493781512778776584) (lf 123159866671304) (lf 123159866671304)) (lf 1144050111280234678)) (node (node (lf 1400995) (lf 1080976073842098252) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 1008900880973955116) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 7969669057857863204878) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567594852390) (lf 1135030259721961488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097464516) (lf 1130533257969762312) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 7231952429390097743908) (lf 1941613) (lf 1941613))) (node (node (lf 43433863553039) (lf 10940039198) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 12080234548) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 1130534359494672422) (lf 134705007206597) (lf 134705007206597)) (node (lf 1990771) (lf 9076843020541638803512) (lf 1990771) (lf 1990771))) (node (node (lf 963857191810515078) (lf 112161125400616) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074925) (lf 9372080982320913285148) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 8707610875103090622472) (lf 2056395) (lf 2056395)) (lf 1693417238545760312)) (node (node (lf 56628003282983) (lf 10603446288) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023060679) (lf 1008905279020466228) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 7969822180245194080270) (lf 7315726437) (lf 7315726437)) (lf 3522845))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 94568603549726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583948877) (lf 738675560569667598) (lf 7583948877) (lf 7583948877)) (node (lf 139104396091597) (lf 8560181053094384680996) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9346855575561) (lf 1335360) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 639040) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 1130533261996294212) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389566517) (lf 9076861041537218084932) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478164998020038606860) (lf 1144008874291871788) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523358271) (lf 900815587817930792) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 8707836055084459556872) (lf 15101304989) (lf 15101304989)) (lf 14093884496544902529118)) (node (node (lf 31338833174565) (lf 85764591550480) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899528713) (lf 109956397858880) (lf 4899528713) (lf 4899528713)) (node (lf 15906676901) (lf 7969732111551181389844) (lf 15906676901) (lf 15906676901)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p28131 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41ae1f88098a0d30b4c19550678a0e14f2832c00d003a180426c83d0a0c716dc29d5061848a08e41a9453d8b6e14f282fc2f7065541767bf883aa0b7137482cc2bf0275415e42b87f6a0ab155422f5053871e16dc0d6455384a61b0c14445058a0a14042b1451d9fe221aa260c3a50bda13041de451b8a36154c28e505180fa3e7a827c4ad0a31413637386010bb5412e26183bc9e7b0eb479e50198092060480c503d85be40f2824c3a707ba052481d883e8c2b185427c83dca08f21c43dfc08b0617215c3df430986120d0418550458bea191281ec1b520791f3644487cca08714241f65041802200340ae503f836a08140f38a35011540f6306806503d10f9e1d783e6a07722043eb5039885a0262168c07707d50b36168833b05993df603e8f7c82cb01040488017019d05860b2801902c140de18e8718a06b06ec02581d2a0670df42ca813c8e330c8c56c4715822204d234ac7190b8a1c52348c6950b861a42451c57b08d102ce3b1857301663f7c3358235114620064428800980b1bfc3808c04a06340c45988481164940c624a848d163940be26a8562a05b0284065502b8dce1c4a814c6e70c021c4a813c38d06054096088815e9e77098c3b28f3a90e7207443941c9836600dc11881c8a047044409d502182620b2a80fc0a101e5407605080ce8e871da43b3879c8e7f1cfc2e6874283fb18ac0fe489181ee087c050825090370cdc415881a902322444084af98e4a1c8457c501b8e7a1cec1808516a03302840665017895e1bca80ac0a101e9404e0df821f005122a602e88a885b30b640f450118036176a807c61907b70e9c1ed4eeb9dd61d543a98ed69dd73bac3ac8f18a01b0e9c03483dca0170a441a950098e961d24769500780a204da802c1bd0c4e176a51ac6bf0f7128ce8028a350dfa28ca802c6ff0e022972801c8990f75400635f886a908b3fc442248a9874e0f6c04488399072225c3dc4849915222ac4244fff882e0ff462a44cb89963ff6450884b9122212a7fdc5db0ed61bb42b14ff98c3619027fbcaa909122a9a7fac37b0735223e45087b38eba1ecc4474ff386ba1dc21ddc3a507750f5e1d383d69fe3225c41c4fef8aa215842304fed85b22e227f5c1b303911dc63b187709fd301b404946e98ed61ba27f3c3a50bc610241dd46e98dd2158a069c111026d0346068800f01a504f609e85b09fcb16041df84609fc705ac1c380e503293efe1bd8fbe9fc31c2438285da9fbf0d9c3358774827b0e7c09cc85d10be209a004c139002204f2002c009000a113405c409b8376011430182bd03b1026604d800d01311eae02883cc8f53002c3d587a89fbb195c22143ef80f60fba7edcf2d10b10fbe1d785130c520fba7ecc3950f1d3f5e2fb83ca9fab17940e44fd3837a3f4a07dcf850c5a0ebc07d815907dd3f4e17981fa9fa306f431681f89f9f137429d44df837a07ea269c4d309be158a7e6c5af03553f2e0de862103f13f2636e85f50c813f1e14c83529f8b16042324fc385220c127e0c05102753efe1ae839e9f7b0d64795478f8ed21e3a7ddc3ad0376014c0144fb9895a158a161c2b305860d4a3e8c8990fa121f644b887c991b323c64685629f6f181402983ce906b215c41a41f5837a07d23f3c8990fcd3ed60cb80f89f671b9c3a04fb1853e0c9a7d7c61f1f4d3eb608983529f4b013c162813a8fdb065c7d247b18f621fb2055c17301553eae136826706a5213e440884e9f5302a407a43e9875e0fa27d3c3af07d53e7e1d78f9e9f4b03d400f815c9f47194435b4fa18ed207f4313862b0f1d3e7e31683ea9f3b18ac0fd4f9b837a07f27ccc11702b93e5e088815c9f2b2a1c0d28a6a9f2705d40d74f91825e04a40144f8f8ba61c4a7c6c58109cd3e2e3148f89875e0fba7c3c3af0c5a0fba7c2c1bd0c5a07f25b8c1a516e11f1e44487c68fa722043e94879911221e27c1c6e70e213e062bd84609eff22644174f7d8c5a07ea3ffc89f0ffd3dee44e885a909b217c4264813909a217c4094f79906a215c3f54f778b0e119a7bac82f113221b27b9c6ff06c61dca324c6230d6d191e32385c10c913dc62e085c30d6d3dbe1d188a49edb04cc1e484ee9e9b0d947a64f6b9e5a226a3bfc7650b3a1a643bf4f5d86c23d727b4c30d1ecf0d1c13f4f65837e07041a94f2b8eca1a647954f63887e158a7b0c76706e61a2c3bc4f3f8ec63cfa7afc00f01e93d763b185770dfe1dca7adc8210fb3227c3ec4f599e860e6a7abc35d06b22f1a406c89f10193d561d883b30ac53d4e06381cf04a13d4608f86f509d13d3e33382349e9b15dc33387749e970a447a44b5b86ba0d6c5ad4f49843a0dac1a94f4782d215dc0be4f458ec60c7c37f839b0ee23d0e44e88209e830c7c56d4f3f8aee1dca79ec60107a11afe44b87ee8d7b1af42e586be90c7037479840f981f2005c07d4829916a0e6c3dbc7b71051202e3db880a8f4f1e9c43185be9e77201c3c148b184c6201e4588885100d200e45588029e7304440144f37895a13a244ec89f11393cc63b28f309e6b05ac1be839f032a3cce40f87e191561f82798c59f02d61a641c58783032a3cbe45987e390be1f8a796c8ab11513cae1bf859d0f063ca61cf87dd915222ac40f47b586b605a41cf80af104e05fc1d1c7b50fb90e861d1832f07413c9e0b5859506fa064a792c43d08bd) (q (ReplayFast.packedGroup 6 0x44f689e80e8a2a3365c2268e4ea29f3dd4859514da166178c01e886d22633dfc1de512f8a4e2c4a859c5e30c7141c6807904da0ae41da824c6e721d140fe2268fe6a03700d4261844d077140263a887591d293f7e1e784ec9fab3e746ea4fa188e611c46e84f7384e23db631381f880171f4c0054f4f8c5a0fb27a6c62b203522ae0339048913f016c81f47ef840a1fba44cc049225d225e30890709113184485940b386ce02ca3f6c0730fd9221e0de8fa0910b0d9c7a7487580ea025a434c06b0121219e1d6904c8c2b0e9c30a485f8e8e402242ec1b31fa9215e3b18fde832316047b6417d82d205f20b5c16b032106560b58194839b06cc0e641c78366071a0e5c1b3039505fe0b4817e82f705a40bd43b7874a0eda1dcc3a50771064e0b5819283d706d40f541e3836a078a1eec3a707b9079e0da81e683cb06d40f247858eca1e123c0c7650f0121563b18f4c90a71d8c7b947738ec61dca1ecc3a707b11dd63b187748f071d943c1482b881a44c23fdc82b0ff51f7e41587de8f5b217c3d6481d90be21723e0c81d0f811ebe42b87ae9083215c42047cf910a1f3a19bc89f066d1b9645586e48c9f22ac32748179156205a407c8ab101d211e44488468f8b22643e247a5912e1e92372c8870dc9193e43a864e8b7f21a42df485190ce16fa2a3c8550a8d205e42885468f5b214c2a34337902e0cda005c7ad00151e963d2800a8f5f1ebc005514b8c3201a48a4c47307b5451e31283e6a193018c864514580da42e283bc06920ed0b461d782d0a02f1dac80b41c98bd60722807c069201d3f761d88fdc9fc7167c7f147ab875a1eaa7ebc3ad1fad3f4e03c8fd2823b05c408e46f38ed61bca113c1bf044d07e60de81f883ef06f40fb44438762110a0c6c16d031907660dd81d883ab06ec0ea41d78376075a1e6c3ad07990f4e1d683d28cbb1db432e43ed875e0fb214ec1c1053912e61d984b883a706ec0e941a382de068a3bcc7670ef13cfe1b48f3e879f0eb41e743cb875a0f2a7cec0791f39436631490d8a0eb01e483a50a580ea42927c2c07d1f093ede1d68fb69ec3161c7b0514380c601a46e15141868e0d0c182513f895a145289ec7c9105916ee2dd86a8a0b312ec82c513b80de06f413781f8a27301c40485137a1a244d614f82d3064920662a383371032214a825c40d209544ce0388fa6a26300f4825512f830244b609a801f019544ae3128fa69f3f01c47cf5129a0ba0f6a893c091008e10ba850c5fd21414496196912385123d2414551218512447e1458f4b871a3d2a40cc85f103144760cb80f2a23701bc84347f9903a1fe288cc7870e7d42d610390b4a22f0e4c0d65115887e1192889c043222301b4048510f808e0242886c06b22170244884c00f01ed43a631190e8a20f1b541445001a00218e2882c06d02c60044048510380de0242880c06f012d43fe83081649f3b06f41808f9c9ebf3d7c048451d8a3a18e287ec4391f4d43ee0de82f50c5607da0fdc1bd03f607e41748faaa10f06f4843453d8a1214f287cc07d1f4d412e1d285e3209543de019808aa1eb063c0d650f39eb60e62871c3a721c543c6124828aa1df06040d7502f89c240ba876c4c9077b0e941de41e9836a07a285ac1b50c1a42d2875c36f06a541c60da90c904b641c2874c7870e75439e07f808883fb01e40de830103f941fe2fd907e9efb06f47be50e5805e022a871c4f507b93df61798f7ca0c7137483150e180ee3e2286fc6e7211f180484750878c56421a86ec6510f0e1ada329c6530ac5436e1df853aa13701f47c348738f8221cc31c45118a22426a821c07b208513462688562a1b30ebc03d851307d9435e2c084e890ef226443b50d5831e057a3e4c8970f9121fe444887e910317dc4405073832e057a440c4db20e520564558815066d1f5e3eb88810f79434e30f9088a1a3042c261803d0249433e1b582ce85d706d416982eb03d643361298282a1971b9c39d50c98c2211ec1ed50c78ba61aea0a6c0db02994316021809287d70ebc30f842507d513be0de8f7c89d713ac2a584ee87a30eb41e850c38b861aea860c6dd0bea42fe30e8640a17b15642aa8514a177010c04850b98082024285bc04101251f5644b87d4a16b0b5c0f450a1875a013485050b388f61aa2858c2bf065908e611c8181034e0cb4195838f05730ae41568352811f06d404750af8c9619ba066c18101990bae17582f120c1052e085814aa15b1b7414550ab88424242854c6d30511429e0c081a6a087187c1d78421208542961378fcaa147173c2e88028a0af415c420482f905e22643dd808aa14311741e7509f80b2022a84ec45b08ae158a844c5f72111426e2868562a133094c07b50978eee1e6a17fc2fb05fe0d4a84ac2530511219644c88650b7d424e30f841d0bee1912848c6dd0c8d423e27182bf0e2d423605080f6847301240c080a30472032a845c181026d185e2f9864085b306d402d808f8c2e0b62046c08d0002023a844c41d0c7d421e17a81faa10b1b2c30d86baa1070b4c0b15073875a41ca840c5f30c421b5c320507f8dce1ddc388507d844a0d4a801d003105d41ee0da861705be07a2839c05120e541e636e8640a0ef06d430c81e8a0eb18847e95073884e0f423f7c1b505ae07a43f788970f720232838c84120ae079a837c1810092034a836c2711f95) (ReplayFast.packedGroup 6 0x39c0808e7a81cf4444023914500da45fc86a84a31b4a112c3678da281a702641f8914b10861fe441f903b107a21fc30c806308e60f54290842f008e44440698cc31982387427a814d1cca0cac52b82d30202052c6d082391c01034e30c80630e9a1d4c069832b065a0b4c14881eb04a6096c141836b01b213d40a580e7057e441c74c40e79c060b3c8248e0481b3388471240d38ea61d642398f691c2a39ac27a90491cd2096c3638889186a192c36d8e66800b02641f880051caa3944038841f1cb1001604c80d3000a036473f84231d1103668c883b500c20fc406c82f1084632ec65f8e191c36398483486ab1bfa08e46ce8101227a467407346ab8c1a0e9403081b5021600f489e8d9d1d023f9c41686bf0f4a038c0f542f19cfa01c48cb40d9a3220ed41f886ab084632ec65f8e191c36398483480d91bfa08e41788d9c81b318341d28061036a042c01e913d1b3a3a047f3882d10621afc3d2884703d207ac31a80d90945386e3068061040e42d43aa918520c63a12355ce1b1cfa01c485c8d9f05e304047114005a28a00140808d9f08463672069c061036a02641f882f11cfe01c420f8e91217202447398da101a600ac021809f089a38748cc8e0085e31d343a982f10d56455c74390491d091aae0388e9a85e302643a685210d560cac19682911cf232ec65f842f1d0e0bc44f88b2d020214946ce8b2b077e43fa73cc32b05a618343a9874d00c20fc4038841f217202440218e79232a20b441887c90d7e1f1c42381eb235e094c12d8e7ba20e369273cc32b065a0a4465b8cb51cf639e46cd862905e21b9c08089f50e76448c293879513ed1aae3ac85210d5639840219138a10739548d98e528d573da403087590ea618347308df91cd6107c31486e72092397c8b5873b1cd220ac31a877b04b61aaa82dc44b1fcd1ebe8ad84a2800b001472884231ca500168c883a5076a01b41f881b500c246d42118e7f1b3a45cc04f803921aa44f484187af0212081c00281631cc2010c17b905b1d0e1d1c74251b580c206d47448d9f1cfa465c86a5191a36a108c8c851b59cfa107c7384e9b88ee3a447c4874d0c523a6a355c82d10fa1aaa74dc6251d3546ce3ac8e4ca0b300e422684c1077241646e948458c3201b48a291111b1e00440158043089a058c6dc82d309860ee441686bf1fe207ac807825321523e82250d00f108a12820bcc06d228a44446cb8011005604040af818f02f146c60c08137019612ec12483b70bd23a2a8d7c1011f9946b68ac8a56a35737d401e84c30772111422581650492387a8d4c4c11f9a369c6d291a78bea46963698ff8a037365480d8df4a347130c1dc5151813210ac2168e7108e645fc8a88e16a2ff01b48a291111b36004404f917f02bd44de27a814a828f042c261803d00c206d48cc83b901ae20b441987d50fa644dc0a351a187220d4a8aec44b0bd20edc1dd84bb007a422c7004fcd813e00e422680e9017212840c781751f99454e361828a81cf027c81f8039089a20b441887c90f8e039c05d825304520a0a711c0611c46467489e4e81888a112c0b282491d0144f61d28061036a454a711c09f227a40fa3d7c061036a063c072815f02c2042416987af0fee07aa710ce212092388a0a6c2d713ea05340f5515189ea295a72cce591c9e42e46cb91510202027c81f803922ba20c42d787c71f2602e28aece4f1b2e45448ae519f8c4a3e228cec14113e9465e23b8f890c4a3a328cac82b2329034e0698da0a1ab0e9404f903f0072435441640d3889a00e404f8101074a465c86a84bb09861f0c70080b9008605d40695197874a040404f844d21aa465a8cdc2491ccd46661d2810b09861e948cbc82d077143563e487a501d2042486a5195a07e364a8c9cdc90ea613d46e990491f422cb28c8c4291cdd463e29389f4a31b0604004518b8b5e43ba8c4c74f1baa41c47d08755230f41246e951858fe21fdc35f8f7f108221ac8a58e6f1bfa178c859803d0e9e1b241de8e870eaa3a0425d907f1d0945ae732860d1cc6397c6fc916b105618a441687530d7e39ac0f486e705a61d028c1c57b08bd396623b8f890c4a39628c0c4450896033c1248e8aa10706d48c09083074a39ba841c09f00c245cc8c08e6f0072420a8c0c061013e0404239914b20e220f416987cd02c245fe0c780e89d2311dc7c486251d21420e81f882d0d7e1e940f481092105454e04f803922a544a67328d992252397a8bec12b023940fe01c903e8c2b18546ea517b8bda0ef282bc1e920ae0f728bcc4db07a145de19c830ca2eb17dc1e751738c1a186473f51718bee17d470b8e23007a13028b7ce1b09e638928b6c2d720e145ae7b48e62a2d30a4c08e51678da218fa865c61d2195459614b811ca2a7454c81f505d8072182c81f905d07b9458e2c0916189ce15642305129807240fc3059128a2bf01bc7b9515d807240fc250915b908e20c28accd9509ea367a8abc47708e63a0a8aac4e31e79402603883e89ed34024736874d1cc932f62d681a2997310fc0554819997632fc2b147cb871a3da2236c44d077505e603184731b2e393c8a8809f01d21f2c3e68f7f107a0eec2dc83da800b11cc23684751cfe32e465e8d9d1cde37f4728809f074a40fc0da8061105a20c43d287c90f8e043c086800501ce05e40bb825504b220628a9c7a51059))) (q (q (ReplayFast.packedGroup 6 0x21a263fc277211931ae0208db705e21b1c7908277220d295e77f8a571be602440208db708c60404634c44d142d30d685c8db694af080c74b88ab808a0242422c3f108363bfc36390b28db3183410481e688d3016c10490e488c7118c2a684688d9700f48d146ab8c3201a435f909903cd09ee13d86271f35135e13d8f6c89a300a40a780f285e3453c81f40d789ae1342002c00500de035c1788f871b9116ee14f800885e3035c002806f01320fc404880110056011c02080431b8e363c6dc844d1ee637447d0861105e237342168dcb09860ee44168ff107ae05e42798fd51b750bc6308903f105a3fc41ed80671b763e740b18dd505e61d3c6e2417980ce438a06bc00500de02641f880d7085a1094310842b03f2094c85c82f1020242ec0488d9d1b36367c0bc8d93005611cc30890c9098620ec41e8f7f10fe0ee41de84950b750bc600280d700de27c483682f08c2b13d470a40d781ae018c239800500de02641f886150852440c85c802b13e204046cd8da10c160f6c41d8f7f1fce111422590310db6368a30ac00501ae0f5404c814d885e039e023910281af001403780d722be0bc206bc099029a108c29080e7232200141f8806f1ee642e47418d9d0d8e040406b44a58532405a1ecc2250bb50bc67c39156829b00140378099029a449a175c2f302c108e627183d282f301bc7b990b91b490536002806f1f0d051e051822681db14944f940e781ce39fc2168e7c81cf108c2128e8881af40fc22687ae819b186c2f986cb0c81001604c83f1000a31fc6408dc302f237248a18619019a372c21684291b9a371c06b8dc50656039c6dd80ed028e3e840a682391b7200f47f3882d0d7e3fc41758614829b36ec6408c7f1b1e417427c814d1ba903b622680ed1b1d039e195832d052218646408c7f228a0bbc6c79123089a039c36a8fa081af372410380d723123e84069c31915fd033604c81791b9218646408c7f07e203346e2832d053e034c2158dc7108a36ec27a83dd10763dfc3e890d11b72010c11c80911b1e006482c40d39b9a1d340698dd5232636ea0bcc423084a01c46e58dcd0e9a3e2c6ea414d8daa441c88c911f0659051e80780e7108637143fc90b481cf178c8078843186a1fe407340ed888a112c0b282491b9d039e31a906903d1035e3a78755230e3752069c0cd1b8a1d3482f8dd4819b1d643ab87511b9a374c8608dd4800b02641f88005085a109421580d31ca2394c72783a708e6018c0bc8e1309ea0f6441d883d107e3dfc3e287cd108e40ec8d78d97008242e400b801913ea035c6fb8181019a04dc0658445097609241db85e91cad035e085803d0292246c06b87a881b313d470940d3813200142158425085a0fc403080d31cfa39c4239914b107620f47bf87c50f9a211c8d78d9f008242e400b8019230203648d88dfe81b33dfc01e83bb0bd23a2c36c90f081a70264215842d07e2034c2398619229620ec41e883f10863dfc423903b0ff2036408080ed05e2039c0218091002e00640a386c3165a149c8ac849f088a03320a3d14b10861fe441f903b10763dfc30c8061028e12940c080cd019604dc2228249097616041db845f0bd215842af8e1f0472053473344a580c231ac6348d95029a1aac6cc41478a4a13d48ac916f019a187422286410bba0eda073c6dd0c32452c41d8f7f10861fe408082f1107e40ec0308147094a46ac0a680e71bf2325c64a86ab8656448419644a58202452c41d8f7f2036039c6c942f180c201b48a29111002200ac0b184c105a6369c0f585f504b646946d240ed8c32018465b8cb51b36451470b84f5029a397c11c832b1bf60b4c0a540d980c2034c239809907e2452c41d8f7f107a211c3e687c5085a45447e680ed231e128422291ad008242e406c80170199036604c842d07e20362076c06100da451488880110056057c0c780ed04b646a206cc0d9094a1b0c52b814789ea45bc6fa861d22e21902069c099085610941f88cbb197e39bc0698e6106560cb4148814713e2455c369828904ea44920a3ccbf197604046ce8e81228a08e470c81471bf9039e30c83a700c206d4085803d0f52035c45540d98a4e295a069c7570ea23a148608e86800b02641f8800508e6018c0698e550c160f6c41d883d107e3dfc3e287cd108e40ec06c8e530852393c2f191af1b2e16dc877853b1bee12ec01e83bc81b339541ea85210e9a1d4c841842f1cba396c19590df20be0b4c6fb91371c25034e031847301320fc48a5883b107a3dfc3e287cd108e034c06c8e89085239cc8d78da1008242e400b801922ba3a3c1248165019611140c08e01007a0ee425d853b0b5e454c24f40d987e2452c42187f90c32018c1ea80d906560cb4169829103d6094c12d828301ce10bc17891070d5530d641e884710763dfc1db849f097616bc29d46ab998e3324829906085e3018c8a588430ff2186419582d303d6094c12d883d108e1f3441d87c508e60bc48d78e7a85e3441c73b40e785a607ac1298429220e3a3206cc3f101ce452c42187f910763dfc031847301b242d473184292252397c02090b90bc600641788fe7076e00f425d908b1bf10bc6222844b2336059206cc0631c2a1d3c1038755112e0362073d14b10861fe441e88470f9a18640da806308e601b48a291110022058c169907103d618d4129825b0512) (ReplayFast.packedGroup 6 0x1dc20e8eff0066022c44f87b904a61afc0798d97032e39226d3cf210c2602546c6805b0c8a11c41ed916d108639243fc819700e6079c12980f297132e240cb807320292e260ed8ee51c920c2451ac2d7171107ee6e88f21012a36346988d2d215a09041228e97006228d475e8621214a07ec6f98da71e1128d604a8d8d1ba242b41208e97006208a43228f2100b6184c04580951b1a016c01887bb0f721f9c35f81c7226a07a241cc0951b1a00ac01881d71d2d07ee03e81fa8d97184c02d810304b6022451a81e68c8b3c8404a8d8d0c8a00ac6dc8f1d1ba21b2c6db804d0096012477f8e971c2208042f88ebd0c4242946f980570206021c41c87bb1e123dfc1de8a5709923c5c79184212089372e1f886468d9736e478e802b001a02546c68dcb1d7a080474b8053009e3bfc70886cb1b463c22365c0951b1a041404a8d8d00b61b2c0434dd3a0863c5a365c7bb1efe3ebc210844d0d963c5a6e5c0951b1a42947e58df304a6015c04f80ff010e1ee43e48dd29b7300ac006800f012a3634104820f1d7a3a5c029804f00963bfc7088db70822372c78480951b1a36e46f9826f01ed372e2f180951b1a10441078e9704223b941048ebd1a6234b46e5862d1be607ec02b80ff047e0adc04381d50f76180c7bf8da1a1da3c8a322cf21012a36346988d2d1b4236dc3228df71d2e374478e82090422101475e8ee51bea3c226e8c0951b1a37446fcc3ff1e1137de04a8d8d07e2083c1008f1d1d7a3694784807d1f5d374604a8d8d212637262058efe8c8b02546c6802d1a6234b46e48f090c8a37cc02b80ff010e1eec3dc87c50f92374478e82090422083c75e8ee51d2e37d603e862d03f6375611f82b703a5374604a8d8d01fe027c02b8dd11d2e080475e807d1f96094c6e9c47701d5374604a8d8d005a17e40eb8229017611146e7844d1dfd373e20e83ce8c8b02546c6802d1b963c7485281051d7a080402d82051d2e021c77285f90f7607647bf82bd1e46187c322909308423bfc2608f169b9701dc04a8d8d04123af41378fd09b9302546d18d8c9b8f07640eb82b71b7708dc1a94db9805a03fc41c4da38c2201740168471020a1f0c1ed4da19e4202546c68d311a5a368474b820f0402082c0188f1d1d7a3b9485286211be6368c12281fb00fa3c246d28da7820620e26d2c09507fe363241cc0571071368e04a8d8d1b423a5c10790ad1e39368604a8d8d1b4a3b946d08ebd0412368a6d2c0951b1a08446d1cf1d048232ea6d0cd311a5a092e125824103ae40d42e085c3055607ec7d5801703ee089c1768352907343243e1c839010d092e15b824a8f4b1e943e180ba9b3f0b5c54f4d9d88c6366e2268aa48a3b14741ed4d99807a0a840e54d9780ca0b5c0f44d958c0607626c9c5c11f4d363e0228096997717e40eb4c35906e1ec40e54a5789860ef2125c24b03a5225e23e89f0907f186c8b347af89be07e40ec8f4b03ad154e30281d8812b41ac2a98ebd22be3c8403780951be61ebc7848063219211ec41d883d1efe1f3441f8db7013e040407582531f963c7481f80e71dfd20fe2a98ebd00de42e2415c60503ad1ebe2a98ebd00de30d42a98ebd22be3c8444b8e11012a37cc23b81011f3e107c21184251dfe3c5c78e882b089a1b1c3d7455394ae3c5c83588971c2202546f985531e3a20fc0368cbb1dfe00f42618099084a3c248a5883b1efe0ef41dc85dd0be2113474b8db7008a331e12081d6907f154c78e8e49107e3c241f5c07107d520fe44b8e1114ae3c5c83580951be6018430c817909ea20fc81d814b05a60b5c64bc32b1dc9154e52b8f170aa6081c1018ee5192e3a5a2a9ca571e2e154c65ac7591dc9154e04a8df3112e38448358a570aa63a5c78b8c9781361d4c79145538c1a018401d85e50aa621741148c9710d61afc86681e6992f454c31c45538c1a1f943f386bf10da079c2a9863894af41ac04a8df3112e384404c8429084610b477f8f091e3a00f48a5883b1efe1f9c7f3903f088a36dc52b816498d7072c74b4a578452090474b820310b9225e44b8f0900e2295c78b842321892bc64408efe912f010c8818ebd0132295c78b84291dfe10b478e80951be6018c30583f108e60f6c41d8f7f207e36dc42187f9008642ec0368e49216a3b9444b82031d2e090415d81d2912f018c30583db10861fe40f3889704a631aa52bc04314ae44447244a57808602548818ebd15e23c240388093083e109452b8f1c95e3010c8818ebd0c322bc404c83f102f2210c3fc80951be6017c83481eb04a6096c635c2890daa3c82578c521027e0f5428d84f51d7a3b9418482d715e102560358c9700d602446358ebd01320fc404a806b001e00ac02280431d2e38442f882031e3a10b42128f171e12130c1de882d1fe2403c23880f704ee3c82635c06b04de442a3f4c06b115510360358092812b01ac20687e91dfe011c21480948fd31034434809907e2108c2168f091e3a182c63547d38fa61fa2206c06b1e2e32d4708840d1e3a429475e8cbb1dfe00f42618869001e011474b85f1013201ac1f88425077a1aac7844cbb808e10ac04a440d9e2e01ac2068c97a21e3bfa206ccb51c2232546db8035192e103426185e3105621a48a68837008a1b0c3d88e971fd632de114828a996b01ac85d4c978c0e183489d8ebc8d571aac4164c958082)) (q (ReplayFast.packedGroup 6 0x40c04287b90d7e425436c40e39c2230d478e81f71d7a038c78b80951b1a1064234802f0f763dfc8258eff0c9e30d478e81f71d7a37cc04a8d8d00ae038c78b841908d200bc3dd8f7f20963bfc10487531e46180416d8e031d2d0b6e30687b90d7e07a416987bb0fce04367d881ca81c702546c68df30206148461a8f1d03ee3af430680951b1a0824187802f036a37cc02b80030d2e34bc28180890f761ee47bf87d10fce1afc36c81e904aa096416980e31e12043408582db088e3bfc20d84bd0c9f17742f285e11d2e380c79144bd9f6202546c6802f0396049474b84bb08f318146fd4447874a178c1de83bb099212f4223875d1116193c37287a6821b37cc61a8f1d012a3634017805703ee3af4104850301121ee435f86d9036a0c3c306852103d209640718f0900061894724807b0a123e22071c02f00ae02243dc8ff10f760e9c45483dd08f2038c3d4810b021e0434171881309f530d60fb8ebd012a36347008e97040200bc6f98057186a37440454c3580061b4c6e580030da61ee47f887bb1efe07dc75e8df3186a37de8a58f08986b30d478b84210c8d30d604a8d8d005e30d42ee85f71bed380600185f9234937de52b8efe9bab013c6d347af8c0a014c3d74da18bba18143018da11dfd371e598847d168d1f5620d9178811b02540468d8c8c8b181402983d2814b02947ee42ed8c16101401885e50fa907de0018627012a36346988d2d04e219140fc81f7002e00346e386d31e3a08441078ee51d2e0bb41748dd506a608dc32c82269b8f000c13886272186000c138862703f200340fb80951b1a34c46968c351e3a08441078ee51d2e0bb41748dc6986b3fe40014645800609c43228715a1523c72322c0030c4e37cc04a8d8d0c8a1c541f8840521f23c2238ac0951b1a015c4228db70e2a3a5c3e9c03101151c5604a8d8d0482012c0eb860521ee3bfa322c00304e2189c04a8d8d1be6015c3dc8ff103f201f4784840501f7182c8a4402b8ba6170c38b4003800637dc724802b1d7a01e404a8d8d00ae01746f98f0904de03ea015c0951b1a016c001c0951b1a3c8432280031e3a00ac6db87150fa630d474b4845805a015c87347d39e42000c78e86c71c023c5c709830b10e21c540158db71e42000c78e86090c8a02546c690b30c723bfc2ee85e100a63c8c3e984d91e1221141e84e019c02384e38a802b1b6e191404a8d8d020a0232702c105011137de38a80951b1a00ac6db802d0c8a01640458df71d2e02546c680590e2a00ac6db8f2100063c7430486450f760c2c7bf88710fa620e481f8f090bba178477f8f2300a6381477287591e2e211426c83d09c0b37dc74b80031e3a1eec7bf802b1b6e40fc77f8053012a363479086450e2a016441c85e11e4617746ff4e0380a637fa700ce031c023bfa701c7bb1efe1c5404a8d8d005636dc01680031e3a178c52b84c11c223c8c162c04f058a3652700c0031e3a181402987590ea63b947918dff857a07626fdc05307a137de04a8d8d00b21c540158db71e42000c78e8645186b179441cc02d0c12041436387d590e6022238ac0031e3a140e04a84171b1903ae28184fd0ac500ae0018f1d012a363420b802a80ab03ac0e5402b812a363401580571be6016c75e8055049709bc846402b80063c740158e970bca20e479086090c8a02546c6808b0f760c2c3f3887110ba18e41149152821301240c0906f0e2a12ec14f8c35077900ae41c8645012a36340158df300ae022c015824b1be500ae02581bb107200ac78483af00063c7432280951b1a028403b8029021240540c78dfb01161ee435f87d51bee13c40a881491c9137ee04a8d8d00b2016c7248ebd02a23e1a6fbc077012a363407b8f8904a618b46fb447b809611ea125c0951b1a015c02580031e3a3c843dc86bf04963af465bc25b0db120e604a8d8d006200cc74b8eff0c0a090441c447b812a36340818dfb1be500ae04a8d8d00ba3c840018f1d0c12191423d802b009a012c0248eff1d2e38442f18cb7208e18e265bc645012a363402e8cb70616439265bc0031e3a1b0c32287eb196e21726fbc6d91d7911ee6fb847a8497000c78e8d311a5a09040eb824b0c063b946fec7551e4511ee7908df308f6191404a8d8d020628626fbc0951b1a37dc018802f1d2e38446fdc181048240b228ec6090d8e11c428e4df780063c7404a8d8d00ba3c84304864501161ee47f8847107b537d6028915495e302546c6841508162bc478b4db988da3bfa6d3c5f91b2f0aec0ec47cd85461f32634c07b1f5d2e262f883ba81e71afc0f38d9701e5190e30f86dd0c851f362f781ca88db17c423640f384a63ed472440038f9a3bfc04a8d8d000636dc32280f28f9b1f340018db70c8a3c8404a8d8d020a285420e8f090fe718443e9c02d020a11c445447cd87e242420fdc43d0cb903ce231810518d103ae3e981248007191479080951b1a07ec0798ebd0c4242946f98057020611dc6e887cd1e2e02343dd87b91efe3fc43e490c91e1201f47e5825301d6000c7e48f2309823bfc20e8a148f9b02546c690a51be6015c3228f210f9a3bfc01980890f723fc486490ab1e111f362138aa281e7191479080951b1a016c30980f31be6040c23b825b03ce1fcc3fb87cd061603ac001808481e73c8430980951b1a016c7728645014237445c48da71e12) (ReplayFast.packedGroup 6 0x2e475e805b016e078c0fb8e11009e0b1415d8f2303b217843028eff0066022c3dd8f7f077a1c0454e41f783c6000c04680b91d7a186404a8d8d00b602dc6988d2d005e022c3dd87b906161afc43881e704a607dc15582bd056e3c8c2f086390d861af43c683530cb2029c11b822683ef02546c6802f1efe3684090808d221207620f1c003011a02e475e8619024202546c6805b016e34c46968ee5021e078c708802f0116227c3dd87b904a63dfc35f8ff11b4241dc1ee82d309e21d547918219003e07dc0d081668433447404641f7801e029c16181d883c70b146fe4121811a01cc03b8f09012a36347008f1d080a043c00180b91d7a1864724805b016e078c15d8e11005e022c3dc86bf03ce042c83b8381012a363420280b700b60aec708802f01161ee47f8900f08de1eec3e882bd1e460a7c09284bf0241078e04a8d8d011a01dc7848e011e3a1014006800301723af402d80b703b2177430286031dfe10cc79180331706022c3dd87012261048604a8d8d080a18641d3805b036a02dc04680d500061a5c6958d2f053e0aec15e8e111e4600bc04587bb0f721f443d486bf1fe204940f3900f098e086423582631016151a087c003011a02e475e8e49016e3b941848d9e816f023400180b9016e3af205cc07509ad02de0468003012a36341048f1d04ee42a2046c0951b1a07dc75e80b7011a0804087804f1d2d023612a80b9012a36346f98057011a3bfc019812101121ee435f81f71d7a078c0f482d304b23c742f1832704aa02e404a8d8d1be6015c0468eff0066048404487bb0fce02dc14f82bb18d509660fb8ebd012a36346f980570172023477f8033024202243dc86bf03c607a416982550f761f9c05b8dd51d2e0ca42f8829f0395078e12a80b9012a36346f98057011a3bfc019812101121eec3f380b703ee3af42dc860d1e3a375474b81cb053e0ca42dc80951b1a023477f8033017237cc02b812101121eec3f38255016e07dc75e860d1e3a375474b8feb04521ee435f800305a6078c12986d30509095605c80951b1a37cc02b808d1dfe00cc09080890f721afc0fb8ebd0006096416981e903c6183412a4259817202546c68df300ae023477f8033024202243dd8f7f016e096422385b9077a0eec25d906f089a36da223c259016e044477280b9012a36346f98057011a3bfc019812101121ee435f81f71d7a000c0f38253088e3c2403d81630a123c5c3ac8714888f02e404a8d8d1be6015c0468eff0066048404487b903ee3af47f8914a84b33b9405c80951b1a37cc02b808d1dfe00cc09080890f721afc0fb8ebd0006392416b90b503c6095678e82532151048612c8df2817302546c68dc9011b02dc0fb8ebd012a36346f980571a5634bc02880b9021e023478b88811e3a048474b803104aa071c12cc0950206363212ac5e50062183402b87bb0f721f9c35f885d03961b640f4828f06be095412c82db902a1ff411a412183ee3af405b8051021e023478b84db017236dc04a8d8d1be6181432287d507a2111478483f108e6040c8c584a0821f02dc0fb8ebd012a3634100820504123a5c7728da71e39023605b8df3012a36340878f1d02062bc4046410f812a36346f984190206023604681211e3a043c3278cb482431ee47f880b703ee3af46f980030bee2bc48a58f09083a20fa087c30b10e21ee435f80b91b6e02dc02881f71d7a02546c68df300ae000c696860d08321b6431c82530eb21d4c3618ee51e461804271908f07a617342e9845b08ae1ae43c586e8817302dc028810f1e3a04848aa8f2301720b563a98f168173043c78e80b700a204848aa8f230bc207dc75e80951b1a08246f980ff013e00b402b84db07a20f3430284451d2e02e43dd81c7882e022205cc0951b1a00b43e287e70172072c0ba85ba824307dc75e80951b1a043c78e82091be60fc442287b91fe2048478b841b1bed04860878f1d07e21d640908ee482ef1734863412183ee3af404a8d8d1be6015c0878f1d0c1a082442287b90d7e07a416980b70ea60c9c15f8f22821f02dc4408f17012a36340878f09080637cc07f802d03ee3af402b87c32295043e2fb80b71102000c30d8051083a0f4426a810f0aaa3ebc1f3807b0a31043e05b85f700a210741e884e11b9e02b423240e98096075a071c7550eb23c8c78b84d908360f4205bce11012a36340718ee503ee3af4102802f1be6015c16d85b90b7a040c04287bb0f721f9c35f81e703d2094c12a825905aa03a41438229016e071c74b40e98daa000a05bc0951b1a384401781f71d7a038c77282051be6015c08180850f7a213c3dc87c91fe21eec3e281b51a5634bc11482411b6e027c05d80b70f5211142268449089e05dc08781211dfe206c7db854707e211d48a580e91e12166c2ca841b0a623c5a0e3c2a1038d0b6e70880951b1a038c77281f71d7a08140178df300ae000c0818085061621c416d86c30da63c7430684170c710b6e16d8f1d012a3634708802f03ee3af40718ee5040a37cc02b8103010a1ee435f828904a6079c0f182d71c92111c30c84151ba63c22223c0e31dca07dc75e80951b1a0814708802f1be6015c08180850f721afc3dd82db1e3a0a2412981e305ae3924001861b1fe23dfc8a58f0920863c5c52b90891dfd0b6e04a8d8d1c2200bc0fb8ebd01c63b941028df300ae)))) (q (q (ReplayFast.packedGroup 6 0x32be0258dc8989f014c3724c4b9982316c6258207189d311e6578c4718b533066e58cce995f32bc66c8201198132be104820f195d333e6758209199d311e6258203188d372e108820519b137262ff824f03ad1b9612186e49b73010c09b45ef8c0637fa02ac5ef054a01526dbc16d034d369e0b88173037a01f40144da584ee03e26d0c56102da15440b980d10196013422f4d9f9bfe076415d84e89b3b16840ca4d8d8bbe082431c4d318aee0da43ba4d2f9e660e72696c07d1fa120e620b85e5041e20e23f9c16d02de069a092c3ff0fe5002e00581249a57194484242a185422b6a0d4c16d02de06a265acf8f0d1d325e30d86b685db01741764c7f8d9a188c86e43dd80ba0f72635c20b011530d60b8817321452f9612d8bd6810f04140434af180b20212441c3bb20060222420c8411105052e02c814a94af0df41ce47af8c5a01f43d748b1816a05fa454c6710cf6176a44fc5fd0bf61392445c76d0cae158a440c3c3087121ce0a881570051202633f8587095a14d41df880909ca3c947f048578a36147c256853e909b12b429a84e690931c1c38585da908b164c0f18fdb0b61206e10b80df103520fe2e685c10e2d20be21c84310c3e3e2240dc3890d4a3cea409c56d0fdd078e1c281e2901706346fa8462901318ec1ef842e900b18046fa83d10ffb03140c645558ab2155428c47ef86ca02bc0bf47e3872e1e8211ac35904691f466aa8e8f0412395a3e4c67f08bd1f161cd87c38fba1e023dec6a511621e123d6c1c304651e2e2b588528e2b12d408e46ed871616843c146e58bfe075a36cc5730ee91af637684b88d731bbc04a46ab8d56098a0eac5ff03a91aae3f1880884bb077412e41e38b26078a11ac21704691a662b988568cb31c6c186464f8b4a1e3a2dec1ed204d16ee33e86730bb516e61bf84498b321122281c37f0f01113e2ce844e89f70d8c38187728343068427d44e18952149439084cd10921e0226bc69b0f05135614882ca898f155423244c18bfa0f4225fc7ad114912f67ac877289430e6c23dcf430ee911d6274846f8ab21192235c601079d11a63db8894889f1a643c144498e421e02223c4ad0a2d109e0ee82e0877b047c16643378dfa1bfc5f242d587161e04161cf2f03290a16311873a84fb18a41f3427b8d4a1e0a12cc56f0dfa1dca12ac59d03ed08be7b5877284571cac3c041f7870a078e391878083432134459418b8c5244ca0bcc4430ac5059e02781d2824317e40ea410f80f60fa207ec9f113ca03944ef40f38bf201140eb40e38bea17dc77e40b780e63ce2052c7170e220a44875409582260a72046c07504f5009e0399072800702dc04680d500061a5c04a8d8d1a5634bc05c8ebd00b6009c74b8031014a038c03b80f301121eec3dc87e70d7e03f48468db702423c7430685e510ba1b640f481cb045e08ac1478381021d0486001808d01c603f403b908d1b6e029404a8d8d01723af402d80b7004e3a5c01880f301121eec7bf809d083a36e207ec00304ee0232079c0e3011a01dc00180951b1a041463f8db681c702546c680271d2e00c4001808d016e03f407987e51fd608a407140f39e12000c04680b91d7a186404a8d8d00b602dc35f907705a603cc64b410f866e201413140fd804e3a5c2f28f1d000617748d240e384ee0a0a052c08d00060fc404e8da51e11027603b912a804f000c04a8d8d0242009c1f8912b1bf1009e09080951b1a000c04680b91d7a016c05b80271e1218948958f89013a38441628f2301c63c742f080fd083614d477f8033105e02546c680330a123924306800300b634c4696903f077636dc222847b014a1fbc0758ee503160aec00440fd813a38441628f23012a3634001808d01723af402d80271e12048489580e305aa3c72071c0b7012a363420e84211dfe3c5c019882f0981027609080271e12000c3128f892256027477f80e31e3a1b442fc864081c702546c6802f0006023405c8ebd00b602dc30685e301c63c5c29b808b1fee21ca071c02f21ca400c825409d8242009c78480032256014c302841d0836076478e8f170ea63c8c15e80e31dc9009e0908003011a02e475e80951b1a34c469681e31e3a17e40fb8e11005e043c013809d1c9203f415582bd056e3c8c0b381d702f2086477f83ad20260d4c0d082ef02b905e604a8d8d005e016c05b882e82cf02546c6802f016e0234007805302ce3bfa07ec1e31e3a17e40ec8053009603f20b3c6ab043103f66db8eff016e367204ec027021e02546c681f71c2200bc001808d01723af41d3812100b606d405b810b01161eec3dc8f7f0f521afc04e90771f760b4c77f82191e460af41944027821e02546c681f71c2200bc0f18f1d0bf2000c30d808d01723af430c81210376016c05b8d311a5a00440ec82ab057a0adc79180271c920474258808b0f761ee47bf8ff1043205e477f8f17084e0f42013c027003e046437985db0cb20d4c13e81a101f9043e04a8d8d03ee38440178003011a02e475e861902423b94087889f04a6059c00f911c82cf000c04680b91d7a186404a8d8d00b607dc708802f016e022c3dc8ff107ba13c435f907705a6043c090819702cd0866264917a83ef078c78e80030242023405c8ebd009e369c08781110c3202546c6805b016e02340cb90731f2e13c4169905683c702546c68003011a) (q (ReplayFast.packedGroup 6 0x6161ae818503121bd4433867d0e1e1dcc2b9846318591abe1b586e7046e0b220c4c1850bb61c442c28f5481af0dac11d86ae80470e5c0b7876906d63d942d68347052a0a4c36a8e7d031236ec5fa8f1d0dba008c314873301ad008e2ed8ccf00460ebc75e4f1d8db6094206bc3471b760dac0e782b1031a15342c4858501ae0f4c2174bf5868e0dac33984cf8cba09442a68fcc83130d7478b85ad072e412c14686d51cfa1c6c1ce881f101e0a4c14a834702de1da41b58f650312032406180bd03023d540148bf505c604fc65e807700d6133c2e085c303a21d0422182cd0ac6219c27f843097eb2fdc2408bf4899f0e5c0b7876906d63d942d68f55005239f43f6807700d63c742e5863b0e66110c2b184b91f1e133c21b4f1d8e8216ec667865d0ab2145c29a871104820b326ddc36b0cfa074412847cf8daa06b473e872f0e6a16b41c882910ed21f3c0d7816f06da3d941a98abd1e3a089c2c48f551152119422f818107820efc412c71105951f3e73e872f0e6e1cd42d6816f07220a443b4836b1eca0d4c11081af030a219c36e82371d0e3f3c16340d78a76035c6dd4565824e04b401441078aca1e8c5a58ae1035a410c0d786b1016639f42d683950ed22c8c36e904b0b1205bc1b68f651eaa0e8440f8821104a203c44e87cf1ba6041c1a9826903460fbc59c858906da04c41df818d228a10ca083c2950b121c6c5798b3906f204c41df810700fe3e3a083c36d0526041c7a7504b86460c645c545658f462d2c1e2856515c141267ad839ea08f3ccc1cf45658aca06b2822d031073d15962b28da1914e1edc81783a08acb410c3588e7d0e6e1cd42d6816f05020a441ae8f1d0db61b742b28da1035d3eee1df84629b430db481082c90a7620ac74345658e5e1cdc39a83950ed21bd43b98f3f0aca3d547dd834d1b4239244a28e729f770f043878fbaa0870a0455e502186da4082818cf33032940be1918aa8a04f13248a64c2d9ba630b20c2c36b05920b2c0e881851eaa176a80dc131035d221e0fe888700ea32f2808c5c121850236046888700f2068a800c3c11d0d0d361a3833d069a0f627fbc347067a0b227f5c0ef00513f7616482cb009e075a7edc01501213f567ce827e849f0dac0988585031a093c1664fd1852600a27e6c2b103193f2e1b58f491eca0a542ed4fbb8a763a1a7d8c581077e388427246ab9fc60e1c3554fa18b1206327cfccaf059d3e1e37a82ce9ce71cd47394da186da05b41488f86878b2d2c57087a3078a36841414227887a10fc1134f9b8866436c21b4f8f909a10cc31487409b431ac46d0832a9edb088c13f4da19eda06ba2a8c5510ac236842324f6d85220e543b48f6c9f0f0e543b487350e5e0f627b6c16d06da0d4c13481ad0b5a068c82f8fd89ed3013421c43d99eca0f641a94f4f851a0d1c17081db04fd3d160258cba9e73012c8164f1786f63c5a791c07509bd3c867ad83a09e3b02cc5914b7b96f602cc5d643c58db60f1278bc37917a53c2666785db004603da77fc29506a53bf606d81949dcb17142e087409d2f385c16743c58dba0f126ddc58503190f1636a81ad05020dac3b4816f0b5a0e5c6dd878f20be068c74d88911d2e01dc19584330e6e1cd477283c50a753bae1a98f650442176a772c36b0ed20a443978353043e088466780f69d7b073c7dd809108653a6e4488e9700ee10da74cd11119793a5e03588909b770dac1558dba9d2301341e94e8d803e058a745c06b19793a1e21c842f00e23e220fac06f03e90ab61b5816d031a0ab47a4425f866a097a742c13f05c5029e05382269d0703742cf81949d030aac1a94e7d8b5a0e5c3c74e7b8262063273ccb470db22c8a73bc6b50bb539ce39785da9ce308840fd4e6f86f23d6272fc59b032939763f08e5986fa0652727c0dd1e69392635981fa81670d7434c80b3114e0ccc712c7b7073d388e1c78352998f012c6634145828a166c0c94e218ab2117a70fc36b026203240c646d98cca1b62083c0d501de03c40838029015a04b40c64e1b8aee1fba70cc8550aee3dbc3f74e17868e094270ac2b104a11be637c88649c27094410e828884c7098c401881e8d5f060416346ad8d5a1abc2ed480b8b12202a28ec3fd0a3937ee36d90969b1b18346c642f188120bc2402c6011009135e1c484d69037167440d4af1805e2bc216ac5a105a9368e1ff8da285db083c1764cb780b632da236c03708d914be297912e91630d9445843858b4237ea115c385045537461b48dd0849701d41254b89807e2e22071c5f301c513ee2b784fa843300f410c47d580a21f52708c35d1e89380e77587470e9e1d3476a42398c0208e26d3c3af1b4d20ae029882a9c0301f47a74dff87161f8479685a11bf6064c38d813f0a3122c62ba88b09bfb04bc0c64dfb87161e02115c599045537e61ac8398900b0f2c2c488049bef15c43f74dc98aea37226f9c5930b61002e04f8035001537562d88fdb0f0106860d087809ba70d7412c4dd18aee05fa6dfc4f31b7d373e028902f0981372e2d781ac9b9302c40bf4cbd872e32f222cc0450dc90cc622a84590ac50b9e03e841b0a0e3d3a172c2e706620b9211cc05104713666283873e99d7189435b451d80d2147266cc00d1f4d079e80081e6860f0c1c7c24ccf803a40423dfcccf0f7e1faa667c5f11b3133064f3812313b9) (ReplayFast.packedGroup 6 0x6bc8458b050742207c7968bc2833f0bdc38587070e1a1bd484581ad072606bc0b6836f0ece43bc1488353044641f481780231eca162c067844302ca367400a8011009a0f6435681ef033e2f4c29d86dd105e26f41f48b050c5e0e8438d87b31045067e0cf81970ac60c3439c84b8a1df0bdc3c88b4b205e2c1459790a915e507ce0968127124a07ca854c3790e4616743e183a0a0c7003409b4d5d86de35743bc40e9830203a26cec017001a033a618c5a10716064a2c1c36f0e1a160c3bc4c1b80824402605c38b1b3904ce1e481331f192f36023846297130fc45c449bd967214b458a46af8b9a190217bcb49211626f41c68291004606b40b786af035e0a2c1b68bcd0ed216b435883531cfa09a417b81a296f705bc1c682f316f52f0e4908bc2979b248401189bd0d5e06b455e830f21162c141d080b3035e207c7968bc396960dfc5e646af937a0a440d78023053e40bc86e879d0ef62c1435783a110422274618848718352dee13790a91f5526f65a489bd053e40bc5798b050742207c7968b2f04aa1abc83149bda11606b41c981af0352008c14f828b065640bc582879d0ef61da435885ad0d5e1b7404c8bc31ace35ac0598b7b078a26f40d190ef165d2dee5bd8637181526f61c9836d04d226f2877c197222211dc6a249bd937a0d4a875c3df086d430611180bf197108b61168770877b1bd41de4bcd924a2c8c860815921d52f0e0118bcd090e2f0a876c37f0b3a0e743ee81f6a1d70e4c2d581a301e203bc1e289bd0052049c38a50e78a6a12b4871c3bf1f1926f6149834b038211141e289bd0f9d437e4148782a1bb0db473d813101d10b0e376838b0b420b0a86dc2c72042075a86ac5ff0d1d41f63b6907ca1a312b429a8581077e13920a7c155029e00a277fc76b1dfd433631384de9f7316047dc50c7a2b6127a861d0b90082005c06550c188922cfa85ac6f70f4d42b67458092878b16241b683c4a11f42ec85c818ca117008c1415083896a158a839c359073d412e3748710937b05b47aa8589137903a681080e9058d4086163860305953fae1c783049fab01ec0b14f1785224082711c2911c45357616485ff1fb91ef62ce87bc9a9b161c33f8778980f0dfc1cf4c03809a40b25fec5ab03452fde7a18f3e97ab112c5c44bd38b5605640d148b38c521cf2443c3a31165041e0838e1a8f0b35646a6820d1ab9173e2ad854f09cd0ab60828d44849316b47aa41f98c36423a052c35b1fd5008e05280230ece0dac0d481af035a162c0fc821d07260d4c15682af04921de20fcc023035e162c0d681a9014a1d9c1b582890d021de419582bf055e0e3c830818c814b008c3b3836b035206bc0d6858b0f0a3d94052821d050220047a482950f4216b47aa81f90ef21a1c33b8243185a176c1668e7d0c5604b444341f98ece162c2d68f551e92200410e836b1eca1c2c15a8c2d031a39f406187cf1faa32f20f8c1f104fd0296011876706d606a43c28f65035e162c0d682890d021de438687070e162f4c14880a5215a3bf4841821f024e07cc00e85cf1eaa07e40cd909883e7212401481f302aa42625e9c02305121e445ea904b1e2e0e8440f8f2d17a62aa45678b4b03ba300a5eacb9317e22f5460381dd21152f4e5e98bf717f91e160d68393071e0ddc1cb878520960e8440f8f2d159e41cc5a5478597262fc45ea8c0703ba1c8c3c2502fa05e2c12856c36b06a608dc16350aba176010c00c81369b930da46e44f4786d23d1a011c023160942a62ab81a2a1473e7473e509985220c0a745c06d1d1541b61b4906ca10b02b48424f4f86d215dc7a75063a0c62aa284bc06d02b942567fc8641211f18743c7508b8702422a70fc5851c3d42361a9855f0155422625c8562a0df0ac41a94c03a1122cba3c2cc030d4a167483788070f09422e6019089a0de201c13d508587463742841c36b039e04b41634e7980da068a408c06d02c50b9640882e4821300fc0844e258d363af479786ec8047008c5a44c2d872a30b26d0ce25114d008e6d08023035e0d7473c8dd30b12387c59c5041a0824442838c3931e91008e1408023169141be352906e804741c40114c1b9ba6306a838cacf06ba0dfc1cf881f1e5a41ca618cdd3186139ee2c28e7a80470a7c0119070a0e709ec5975071962a121c597506f81be0992836cf471e7e3e1e08f8f86a0d3055c28d44758b0211d2831c083162902362d68397011941761498111058d41661ae8772a0af1cdc3c74e1786d6385c16350538d6a3f62616c6b50d663f2a11ac23506b21ffc6165049a0923722742c28d1d09221e1ca85ad1eaa176c3e786b504fd0236443808d1cf941161a18250a0870d6c6e44feb8ae205fa5fbcbf704f7167413d4fcf86fa3a0a7e6c3e10a353e862a5855908cd3e3e0e08fd09e9f1dd47b78dd0898f15242634efd8eda08841a94ebd8b423bf272fc0c91f4130b6410839e97eb166c8224213810618dc1094335815a3f12170c33504ae0b821c3c387032920060b882931e911f6e2bb8369020e05f23e7c0f11fd51abe0118b04878b04b43fe4189a28a068a0c2c0db070e397a083cf6f1e7d035e11a88010fb5008e0d68b4b15c20f143d181070f9e0a0c0d7904b072e05bc3b4836b1eca16b478b835d00460d4c11080d70daa39f41ce8821113a1abc0c285c1046e0b1c16481310e21))) (q (q (ReplayFast.packedGroup 6 0x33ee3b5876919f646ec8d78d04a3771d3c3a38ce51716340a8dcd1b718a6155c1d781bb0a9e1db42af83510c0a3fec63283f108f2466c62e841318b213643a38c62a36f10248db47f98ff207aa8dbd19b081631741f88d8ea33706ec2fc90eea04f1dac3b486292335104602c8410993733b46728cf519361b2481351558066416a3a2c76d0ed60ebc8aa46f990ee1be433643018a161dac3b4862b06021d128dac76b0ed218ac39d51b38ed61da48d748b38ed61da445951b1882631628d7c6290a0e1cea8d6cd030ea633ea5c5c76b0ece2e2a86ac07701ed2e2e15e8b8a8d9f1b3c86a51ab8ed61da439d873d09e20b4c826d04d201943be3b6876b075e43ba80ec04b048240728d4c5b70e85468e3a780029c0b00b4702445388a60eea8d0c4d90e21467636a8cdea1ab1db43b390d4a1ef090463b50d584864352208c41121ed466e2838744880b10142088cf8a333104c2048cfa99ef1d343ac8cf6a32f0ff42048cf8a32b1db43b486250d8133a63a7874d19d1464e3b6876b03760eb430285da87f3341c67e83f918b9431e2f185e11a050ac65ea844b218d02561588094a3230fcc22585e907b600041dd518b8d8a192c118866e83cf18340f3474b86fe15ac3a551898a56159c6f94c2d8ed230b2726c38d1c99461e18c8bf0a30b0b4c83b5181887a11928bfc24110553d161208f44a01b1864806517d807e07323e1c37f0b321f0c6b2517b8fb23d1a8bcce831661399e2ac854d09c9395e72b8d551ad207fc6af4e579cce082c1028e569ccf399c1008ea2a2e7160427250638032418a8b8c57f03193cde2bc85331e6d194e44f868d0eda194a132c26507411d2e1ae8df31baa216c430889d0f6e41643a5839c911f223c82c516f86ba199c23d9072a2db187c1f341fb8cea07ea384c6850e121de28b5c38b0891459e2c785270b6139261c48dd48de70894724427b871209ea270c29b0de513462cc84e080e701cc268515d86da15947c782cea1e70d6c879515ba27a45666b984091af93bde77b840b1b0104de00f8136a1e743cc0bf4a2980f218ba503ca29140d0e1e06d8386a2af005c00680caa2ab18b42ed515389d2139c387804d079d3a4622e8e909d2f3a5c1e6515186de1de28a7c5930a05452e1a083390591405e14a9016a293162c3bc504b8c02412a8a1c433075a0f042ed50db80220a4c09590da9cf70db473d5035896240d2711c16f1c4545063408582a27b44f477983f91e0144f620284111dd935961ae8c068faf17fc34941498fae0522528c5690ace29426adcd5b1aca2852586c49309322c3289dc37f0ebd3a5e0298e96a2730dbc42487789bab164c6ea51378b0e117a89ac29306960a54844511986da3e3c16582c903761592845c58908bd40d6149917c94570df41cf4a29945205145154eeb86d63baa818c4b30e5a1462750c5fd07953a462fe8e909d030d0419c82ce9ccb0e4439791189b1f01c46c74e5586fa40c2726ce730f1d2cde293852b166d1036022840c856f0adc7404d4f8ed20a448d04a9f953e0c6455047859caa39346a78203041e1e12726ce550422081c3c24d4f9a9e08247264e559caa39940ff820b0f09399675082011acd39567328e55040a354a6adc499091e285a6a8d0351aa2080c1078d5a9aa335441048e52a06b3a246be82011d5d3f4630087109d2f0dac02680511d2d385e1958e169ebf0d1c19e82ce9eb316bc0d74e8d86da05b47b28fd106a537867a183a09b4317342e087108ebf0d746d090588c6f18dc3af4ddf9ba60d747ac4da9913a1a626b2c493172d2096810882498730c644f44a2586b20d745124bed9bbe359407f8da897d7005c746482986fe20a422441d59056075481a846297270d7479a4b8b8c061c4a5c3cb8718722fb25c3c6ff17d51efe01987be86270c4c5c58b8706222e4a213c58509cd0bf617e84269baf01ac7af4dc5801e422a377cdd71b8a080c6f04427822e09e6377829c84bf09e418641dd83ba0c6c12f8426900f20a41154261900e098272fc3711cbd37f62c28371018637f27ccc0791f313af61c48ebca26316ac8274beb8dfa2faa85dd0bb0086006409d42a986ae0aa2708c6671c210cce199819704fd3fee3148ffaa25f030c0c6512d86e60d4a894c6010e2d44962ff868ca243007c00c80f6a23f170c389511d8b02158c22b84ec98731c0461c438386d20e0a88cc29906090a9e14782a6a1bf0dfc86f46f3896e1bca885c5d10baa1ada880c35721f143fe1ad839ea0930d6c8244f6f86c23dbc27d426584ca207a87cc37f063e0e72878c81f1e5a112282bc39120ad43be30f85daa117003407b4bd3871e2f4a83ec6e7107e1cf273bc049225932d62fd8cb48667099c8a042658fc2302a130c265066609826e4c5f50c8217343894bf7a1c615647f247df8fbe229c7ae436186c215c4091817c97e30de41ce4bdf808604d21c1cdc91ede1b620a2c38302892f6e2e087128aa7014c2a94bc386ba0e665fb839886270c4c5ed831d17e10c4e189831717bd26f600880190121208e1d983ad09c91ece1bf844e85ef1acc73b419f9e5a140a011c023033e0a2a0f9c6270d6d067e0d782f706de162c0cf86db0ef1067e84581ad072606bc0b682f706de1d9c877829106a6088c83e8f650b16067c0c682bf03e5067e0cf844521de0bdc8178791035a) (ReplayFast.packedGroup 6 0x59c225844d0dae329204dd1c10eda1d9c04d8cfd0bf2173c5c28cfe8b9f026c67e876d0ed2173c36186c5192e34022e7c6611a0211c42e74661813633f42fc91c10eda1dac0dd861b0bb6198463884510da626fa330c09b1e8a33f22e7c09b19fa17e48e084050eda1dac0dd866102cf309c60489bb0c76176a04dc03d238210142e78167190a03ec41e88470d2633fc36491bb1a0a128c6388cc70c06340c3aa8ce501360bd4629820919a5128e228810109451a4e3b687670d25026e04d91a92359059e01e86cf19ca08440b346cf807a1fa4629820919a601d484387288b9f00f423884731a02321405c8cd30412059e3f48c52807b4704202803d0da23274162816719fa182c86385cf18e232bc67f86c90c7221ac7f880fb2032321207dc06301f5173e01e816719fa1b4464e804f23821b9467f84510d922ebc36a87031a01059e01e91c1080a1db43b381bb0bf2059c3678cff0b9e1a32368c03d23821db43b386d119fe1a4e2ff86928da300f48e084050ece1b445d18b970cd611445bc824118e11b4601e816719fa182c20283d508661b442e0860312b634144ae91ab19a525766818cfd023e446c3aa8c9a92b700f40b391bb19f91b460b3803d19fa1b44394d1bb1a091b4601e816719fa177c3b6876b03761b442ed862b0c46334c28e8d008da300f48e0866112c1059e01e91c1080a1db43b58767037617e436785cf02ce341430e85db12da258433289688d9f1db43b5895b0bb6186c68084711731059e0dd803d0bf247041ea81670cc311446638c708b9f1db43b5863b0bb61b44680847112c5059e38d876d0ed6155c3b387690ab625845d585db0a2a14dc810403da3820e9c202876d0ed61d9c3b481bb02ce00f42e785e90d9e17e42258b97176225844ae8bb30776176c41686070c36187431d8baf0d8a198469a871d0f4d1b3e2e78167007a047c8e084050a9e156c367860309da1ca482d8f7518851ca6691844b09922ea2367c5cf0bd2059c01e91c1074e10143b6876b0ece1da40dd86cf12ca112c5d8896112ba2ecc1dd8baf0cc2176c41686c50c0e1afc68f87a7200a188c66d8d250e5241da4b2c6cf0b9e470422586c9175d1b3e2e78167007a101436186cf0d86173c2f48167007a47041ea840508962e5c1dd84331062011443c81d7045242bc36a8d1e8d9f17a4305863910da3dfc82d45cf8d9e363c0b3811f0d9e173c1ea840512ca18c42178b9b0986132468c496582ce047c36785cf23820f542028d9b238e13245cd8965085e2e7c65346cf82ce47042028b83173a1b3c6cd91c709922e6c4b28b9f194e34725cfc76d0ed61d9c0dd8caf0bfe31d42ed863b0d191b3e8e08b83173a059c3058b9f089a0bc45d486c7099234cc3678d28973f059c8e08b83173a182c20291c709922ea48a6849514352e763b587670c061c425c1c167023e4704202854f0ab613b45c18b9d0a6a14cc5cb8b9f08fa2e625cec4050ed22e9c5d58bad173a14e45dd847d176d2eb63b48721174a14e45de847d17712eae5d9872117552e9e301876d0ece2e9c349c2430d252e9e3b48d1d2196000a5c1c4bb0ece1da4305914d05971b0c3cd4167a38210142a787690ab60b2c1628b83097613940b38039089a2e5c4b08bb3077214d429c882d1efe2eac5d686bf10da1c8487b918518ce182c1788489174d46163b6876b0ece06ec2fc85db0c3a18ec3468002a1ef101462191c318cf1da469291b50e7e461466d416785960b142ad854f1706139425d91c107aa101463391c502ce112c5cb83b708663dfc4368c4302ca31d2621c60b0d9242ca0b3cc431b2e0aec2ff90f702cd310e16291c718ce47246578c42a39333bc3aa8d1ca38f34a46578c7aa38b178c2f68d2298cf013c63391c38bf210143b6876b0ece1da40dd844b172e258429c85db204318ec3cc4ca38bf21db43b38b858dae1a320b2c24102c9114e01c845297070b2c5c2844b089a328c5c14ca78bf232966638c769947013c633c5f9198e1b9463b4b83889a112c1628b8318860b146578cef1a3a1d546944c4398de31ec3aa8c7497070b141ea84050ece365c15d85ff1a522e0c8e18432970b4704552470388e22e9a165d1c118861c0c1658ba90ece2ec45c586fd19491c0e62191c1080a153c2ad84ed0b9e180c5c28703193d310e225844d194232bc6334b858ed22e5c5d985351756432c3908ca68e071db43b3860b198e319c17886c30d921a3465042cba3821c0c3b587670e220f54202876d0ed60cfc3b3834b037632941658b8303b20054022804b0bb6310c2198c67024a186c6514703867e153c3b3834b0ab617fc301902119423294276844b17522ec43818b849b1f180c6c742f58ed61da431582f50e792e0e5d18b9b0e062e0a8e1c045057626f409d506b8e5221920f9c76d0ed207ca6cbc04f1b2d3ede677821118bd0b6610282d89b1f1dac3b382c50b9e1c42202c3f120d610147db8d8f07fe0fcc6294d8fa0d60fc42028fb71b1e31542058cf8a383157c2a78461195e117a202c40507e2191c7a2855f0a9e47044158460a383157c2a7868308c91016202906b1b1e46fe62e83ff1a0d10166c7906b1ffd0fde2028c5507ee314a8dccd0707e633f28dbc41307f6341a6c7c3f1236e363c8dc51b7a36e466c1f8841719fa46f67db91af8abe153c627917f08c9)) (q (ReplayFast.packedGroup 6 0xeec41688370f8202ec044820519da2e2c69181651a3e048430980f282cb0ebc3b6876b0ed218941dc85da8243322466d834f068a347c13f825b08ee2f5a079ccfd0bd20e9403b80f31a3e192c3d386e11a4a18a48d990fc81e709dc8ca40bb807a466c01c91c102060414644901d18e9021e0338039238210143b687690d92177c0438cd304123634206886b04a61afc05d845118e2331c80e85c1190a32dc3608d00817700f48cd803900fe47042028b970872148467d408780ce1b2401e8039080a45547bf886d1b1a021c1088cd1171633843a9874719ae46cc6714087880a00e403386c922aa3dfc4368d8d089647045d790b30c124672033c03d23360ebc01c91c1080a1db43b581bb010e019c67f8d1d0066113463b804b0176349c31285db0c0634a40798cdd0412016c80e82411916074c08180890f763dfc10c875519420aec67740f380ce00f405d85ed1a4d02ee033803d233634740dd80bb19ba1d143018d290ea6345403e862d1f12141c04b40bb80ce021c67f844d18ee00f48cd8d1d007200cc8e0840504121b2c80e8c8a810f47040d0803d2336470425d8039006601fc01e919b010e10e48e087691fce20b441b86bf0f8202ec5d98067017600f401c80f319ba183402d81e905a61c8c813800281e702ec01e803903761d143018d290e8e000c18083d6817700f401c91c104221a4c6778b8b236634a404bc7470005021e01e919b007247042028b970d263474104905119b900f68e0803d010e1a4c6844087807a33e404b8d070bc600e403f8433074a4704202876d0ece1da42259155181e26d45cb882d042208246738cd51716021c6868d0b0c96182485a4097807200f467c8033238210140dd85f9017634242f4844b077620c443c80f30452048468580970d863fe2090c6c5215d03ce01e8cf9017634242258039006610142f483bb105a1afc2fc83a50eda1dac0dd8121197600542ed861d0c4210446878cd51a1a0b6415e8ce6812f1db43b58096817747046514039807200f48cd8c5501e608a467c85f9238210143b6876903761a4c6638d0918e617a42258453106221e405d86c30d8a0f7205dc76d0ed642bc68580978c361b4c4df85da807300f404b8c551a0e01140b28c73012200f40338d09008a01ac643803d19f2112c2028769007240fc080809f10621f1c42380bb094608a468583b903ad0f5623b8c86812f47042118627012e1a4c62f4165a38205920d0c69319fd025e04b83af23821dac0dd8d8f0cc21d4c3a68d291a6e06841ea86290b7519861d7876d0abe0d442ab854f0376345468c85ff0e8e3fec68d409780e2011404b46278846470425dc6931a39108e25584ba812f108c04b44bb89760ebc3b6876b0376317463086250bb6180c2e7c5cf18c517b603e8f728b9f1d1c3a98c652366316225dc4050c961b142558c5d18a6177c304844b097630fc178903f105a20c443c88470cda128c62085cf189a09bc69645cf98a60e940da82070f4e314437b8b8b18c5128e36284a28977314c225869723820d3c1a28cc7203a17043018c4118c611dc3a98c5909763e2403e8c4d04fe2f9225dc5070e8e3192255c0711155128e23b84a28823181c30d861d0c42342c6878cd50c961b840da87a6881b082402d81e687bb325c68543d7882232b21eac76d0ece1f5a1dcc6d51ee100f601e82f58ece1da43cd403d8daa00f204dc1812155021e13886270d81019e8e08692807b4704033803d0d26349a01ec08700ce026c01e91c1080a17a422583b918c200cc1dd882d1fe21b7463083d50ed2347c219860b0422082460883dd19e6337c39082f51a690ee604d844b0bd2021c03391c1080a157c2ab854f0ab60ee468f87e9191a03ec41d8f7f08a6059463c43b98d8610143b6876b037617e4079816708e6323c1408f090c761032043c067013647041dc8d1f0bf20684693844b0bd210146638c790072114c41888370f8e1f041eb8c6100ba021a1ebc5f9198e31e42af85570a9e156c07982290fd23234080809f01750ee604d806723820684693844b07aa101431886c9184e303423984330fd2323a033c09b238211c41dc80670cc2068468e86c7184e470404d83d5077211c403384050cc2068468e86c7182a10cc226816518ed06863b687672249019e8e086930d86470404d83b908e210143b387690342170466380671a3a31dc226903f1062211c24f83b78b5e1e72033c471013647041ea84050ed217a42258c2b181226e421784330a42011403381d7107608a443b90ae83431b0c2388611013647041ea83a7080a1db43b587670ed206ec25d85e90896192c6158c09137230a44dd842f0866176c29086030b9e019c41d88771efe19bc1db82290df231ec6ce88aa80cf192c2f484710c220e9c8c883db07ae20b4033859910fa1e9c354872709560e240d045cf8c96112c2f484710c220e9c229882d10623fc443e87a7108e0f5c3548727093e0e242b58dd4897711c404d91c11a3a12ec3018d290ea61d0c2db8d1489771db43b581bb198e176c63b844d13750ee6238876d0ed606ec2fc83b90bb626ec225844d0dba1db43b3868d19490ee62fc8471080a1db43b587670c42173c346866119ba403c41d8f7f198e31dc01c844d07720eec25d85ed0e2234a2330c44b0d8a309a2e7c5f9080a1db43b581bb0d86) (ReplayFast.packedGroup 6 0x79e01c8c49040618340b2886d0fce072403b886b0d7e17940f381e904a60b4c459901f18ca40f40cb8c44839300e4624876d0abe153c3b38c3f006e072442e8c5f04521b6c208868e80c3096c03081e68b8f42442e3809918b9171e8488087074e347c01c8cc319b6080417680310d960c3c3a185bf8ece1da45c78ba3174a28546b28265020a20845b087d9034a37445aa42eda12216fc8d48d1305da46da2dfc5bf0132171c1ea84170812314a2e3cfff082e173a2dfc09903e50f563b587670c0246821d3c7670ed21b543cd42f5807217942f08cca85db0bb46898407082a33f407d8c5c85db466407d81f3882e46c207dc071221d021e04386d503e5021e04386c305e9039e68f84711a0d021e84880e7061e41440438d1f1a0e0f542388c5d0b7e092c2f18c88810f424482880e7061e00e43b483d50b8e0e9c30582ed0496021c60c89b7182a2e6436d85d70bd2312462f8c410bca192c07d883b107a219443f808904a61c7487d8c648bd300e41078c810bc7040c52345d7807233241078c6085db00e42df84711992318463c810505d9171e01c855f0aae153c3b4855b18aa2064685820f174a2e64352847716fe09bc64343d5983616fc2e3808707aa342a2e3c06f10ea09bc88445bf80720d3c2af833f0a9e1d9c3b48c19182e30545ff86db1e3a3d5c1bf846517820e6c6048da91041039e0739051232e46e2073d05101ce16367ff91be89a30d141a5871b060a3fb225ec4ad0a661392226cfbf1e663af219ec347067a0b1a208c6910bfa1182202cd6307fa359a1d9caa1063e2a721d8c0151cca0bda1d7c3af08a2112c6d843af9b66113477a43ad84f63cbc7f142bd8a4e375215dc323074108661ad918683a71c84281401d8dfa15bc2684015802a16fc46e801d0a42074c1d882ba83a7007429081d3057604c41d941d3803a171c2eb82bd0e2612f4208858d0b5616a4481801d0a420ebc49b88f711c60d5c52b8405103d007648181d3003a24da0e9c74b1262074c1d682188b7f16bc7c944058fc23cb479384050a050b661ad82d8897b240c18f88f689770ff420b8d70802b24942db8014894704ec0c6440386fa41ca1fcc37b073d0fde3fc884287eb0fdc1fc43b18b0a208a124c37d21fd007600e81d38806122424e88ca803b1e4400e856b07ea273200ecf59043205b42c482490ed20ec42d4801d0946240c0e9848b119e289429390328947240c7ac89cd129a271c1be916706ba216c430889d0f6e374c82c8853230e0e744e186f5131a265c1878f1687eb122c46a413982720e721d8c16d0b123d52124c76904910eb62c383f4803b0ec41d68683003911ae10b80e50d5510a67a18a56884f0dfc21443b3875a0ecc213446786ea0632229c6fd084510a61ab90f121f1108e1ae84bc883313e472144118ece05b42c58f54881f3d6c0be440d86fe3752202c13f0e36146a201c8d10916272a00ec5890192119a00ac01d002910067a5832c87eb0ec41d687c8803b0ebc1d68431003a3f6a00ac015120d0f767b58dd286a3168c28b4015802a0fc400e809306a10f5e89e84030832103c77743bb8b52158a1dcc3f5080235d21a8c351075e0eb41dc8d7307e635e21dcc3af075a0ffc2058eec86a310541d783ad080e0fec6b8430181ba302a16cc37f07390af6293891e857714ac48c4219921a11f448941d39182122c4a641c78dea047c3ed41a1815a3d3a0b3c0411ed1015e02b8103038d049602c812482cb179431c4125806231aa090c5fb0eee40aa05dc4e708d613a2044c6c50c96222203fc62910cd00f60118a1c807300e4044803d085246f201ec039017600f403f8c4f1a2a1d6467740f399d233dc68d40bb81e602ec01c403d811201fc01c803d0856313c68e40898072022403f8121189e3422090c121007246f48d7841b01e61912090c08900fe00e430283ad0eda157c1a885570a9e06ec6278d0919de466c7fd8120811301fc01c919322fe313c62f8c77011233bc0b28d27024a3edc1028d1d0c4233720b2ccef0c36188c090d1a31a39022601c917f235e19148de855301e614e4044408788e611c4647407f80fe00e48c98605080a1db43b581bb237a45fc8d780870856466c30d8c55187e318422886c508e2059a043c2f50072154c8bf91af0c8a39ec8de80870a7206ba043c039010e46f40298437220600e48de8087086e46bc32280f300a604842ab83450ed20d2c2ad91110606145c39f41218072021c8c986d50c5d021e01c91af0c8a46f403f8605075a1db42af83510aae153c0dd8ffb0836107c62c80f319ee317203fc039232618141d6876d0abe0d442ab83450a9e1da41a581bb00fe021c17a91bd22fe46bc31d8645086e03cc3a28ffb060a04842288105146e293c52a8a17147a0c6c854412198ea31f43a78c6e81e700e430280530a9e156c6cf40bba35e1912044ce7b035d021e01c803d0ece1da48d786450a721e72033c7690ece1e6201ed1bd007310140dd91c1007201fc01e919b00ce021c696862d00fa1d142ee86031ee609bc8288f890872141c290808919f6112c58e80bb1a6611dc64840bb817611dc3a38d3481771d1c649408999fa348c68f8c891a4a0e94019844b0776192c30784770dc220d44dc85be810f019c01e919b007201fc8e084050376021c67e8cdb006617a422581b500b6))))) (q (q (q (ReplayFast.packedGroup 6 0xe641f686f50dfe047c4c882cf06d625ec1d388cc85b30dfc23d425591b20d6c0e081bb04aa276c4d086f906f208641cc88210dea1bfc3ec89951e8e047c167836b12fe386c46b425586fe1c0c16c881f1e5a11244cc825513891c0e18c899f13321c843e146f98632268237bc72311f11b8e1018c4c8da30d7473787728d9f20848c346cb8ade1bf4292888e88530d7418f842910a51b062b590588d1b05bc34646ad8a560bda355c56b0b611a9e7a386a1823e3cda349c35706b225ba0bdc0af02f5067e40f8541033d11a63ae846907411a461b691708d1f15ac3af468d8ed20e5c7b2466d86c237dc4b746398c722452330c1af0bda1e72326c8df12663af4477464b9f4e215a233c58b08cd192637f86fd131d18e6479812311b1189e0de801b004a07040af8feb02c5184e13d87dd1fe90c4618883a08c1b237c0d288d88c17063c0d3460990420b62301c37d06fe25522fdc78511c917b60b6876706ea3d922f4c5d1037a17640e0830306120e4439d45e38b420e1a2f0c8f30dfe24b22efce550741176e19c83028baf1ac43c74497892e292c2448a46892f126424b848314b1173e24e848b179d1246248849d091227c2248c9f909162cc21ebc5af07ae371c59243d78912124458e43b987ae456c20383b91ae1171e043833f0c3610ba2dfcd2f032516ee14885bc8aeb15e41df8f810a72156427340b18aea02c4879438786fa411c1c341fb844a07ea127c70d049e160a2c6c66b07e915967df8f331fc5155e2fa8f828a9f163c17b451d896a054428c44d18e661cb4043447b88921f7416c446d902200447f444118b2a0e1a1fac35d08f60e7a097c3750b1604bc3fe43ed86b6103c16c43d9823e45ea126c7d9113a3d1c7a88772847b08f4126835287ab10fc07b40338066102c02d8882874f3c843f7434d80ee0fa219fc6510c4a021a183c35d14550bde2b385b0832b0654005cf470016374217ac3c3018a1182176c5a3227d02de0268e9107a618043bc4015802a02da173c0151c990b7600a911885b700548ae42cb802a3baa151c01522710a8600a8f8e850f00547464257802a15920a7c015029d082e00a82f683e700543e741e9802a30b20f3c0151f95079600a83d883c300541a641c9802a39ca0d9c0150b75059600a86ac829300544394125802a2022086c0151151042600a884881e700547c840e7802a404a047c0151fc1021e00a85da8053005401440599f4e172c221400780b2042c0a48006810b02146f684731e05021623884771bcd01ce26d8fc0800346a40004031808e0f32003c031213d00060398007000202143b585570ed2156c7a680f2810b4144039c007013207cc00080071546017601c807300ba32ca039c039041a081c658405d841a080c6684007a122001a02bc5f30dae1a3a003c03919860004676809918ba082c018800719b6016c02b858d00ba349404787f10fce1f3469184150816344c1ea8cfc80bb1dac1a287690696436431483030e79015e0008099000e336c01c8ced19863174105834506961344692805721b232ac1818a3480af00046768099000e336c01c8cc318ba082c2688d250eda1da402b86d50c91015e0738b98800f005401c8cc318ba00c4676820b0eda1dac0de80071956016402b81250f761ee47bf87e71fe21f34691805d0e8a40142ed8d0701ce181c1ed405d8072330c30085fb19fa2f5468e405798ba001c2c68057081633f202bc1bd0e8a33b465580590072330c018820b068a0d2c3008d230f9a1fac1858085082a040c6898c8905ce09bc183400799da001c86c8e010a1234943a88d12800f33b42c680070072330c676833f0696015c6fa82c91a460a8c56d40578072330c676833f06960b1c1508c9e800f3174683805d0072330c1058cfd07ea17c43df8c9f000e042463a40078072330c105846d20063812000c0390ed2171c00085e50bbe0bd46fd8cc48003000404383a705da171c0308057000e016c169803900e60594436886b10e21f9c7f8830b021a1f4c666410d80721da4459873f09e2403465f80310219059630687670ed20b2c31c4073810e0bb42e3800100c2015c3b487231749001e169806100721d9c3b48cb119be06cc2f280310d8e01cc3048165000e0174436886f19aa1f9c42388b310ba338c114871f10ca192c66e86db0d22308c3cf84450d3e16bc24f4061807208241078cb080af00042e382ed010e0e9c01c87670ed2015c6648cdf0c1a016c0f486bf0f3621ac361816480af00042e382ed00721d9c3b4860900ae016c0f480610d7e21ac3638d8d0f361b6c66240578b8e182400082ed010e00e465880310d8e0594438830b00ae01cc02c8ca9010e320c00082ed061e065c2df81ac80e700e465880310c121b1c0b2886d0fce217411485e503960a7c438830b107231b444c90e51931018630481e90d7e21ac3b3876905960592000c0150132171c1768087074e0c3c01c8761189a31846248c3d036a183436385e50406059428e886d10d631547bf87e70d7e21f40308c4100ee072405680a103ce001c000806503962174622835f0452436463281e103ca095c16d8253203e0a1c0ac86db07da317c2e88bd500e6013462942db8ec21da45f98bef0efa1a841cd8865103e1b8c40a41e186be001c0da81e105ba0a3c16d906b0d4d0b6e326864b05b5) (q (ReplayFast.packedGroup 6 0x4e45c88ff002607940d481c10502050400d802511b215dc1c2837f0f6a18e44be401b91fe006c48781410e4e122c490401b91fe243c0f2835d0026180c1cf881f0fc205d4741860c802707043ca81af037e06f40d481c1072a008400d86dd0ed2004c0dd828701220cb42fd41e5828224b20e0c1c1035e07040a0879f0ed206a41ca8255051507060a0879b035205042ea85d10b921da41ca81e504aa190401289ad03821fcc0f341c18282095401289b1118e24f41c189a512b218d42db85c90bb2070438988f31ede1bfc4d48d210fb6418408f849b17ee268a0f2c141125a05041648769038217440d483950b9217640b681e506aa06fc010801b00260a1c0d288e91252050447f88df0cce100c410889d0bc21dc218bc0dd0b3e177a164c025127a25cc4d688c71c3226c20d4c289035223fa12ac16d06e23d920d4c2550ed20a0c0a081a902da0dc43468f6506ee0e44164835d073e207c3f086a102820a0c12a81a906e21a343b4816d1eca0e4416487950ed205b41b88f6506ee0d741cf881f0fc21a3439d871f09160c5c2498980862f10444a542c991a6261c4b58951133e036c18b85df0b2a1e544eb41a9828206a212ac283028209544d9898911ae276c1648fbf1042227431380250709189e39d89c10ae61d7c1fa86f50cbe1bdc0c0862710a6265212ac8ff028224b40a087291aca207c3f082550e4e193212ac1af0506095439dc0c90d061bda12ac2550e53050446988c51f7e207c796827b11911c9e0d280248e3f260c4a789c90b3e0e1a384c6ff0ebd1a8635088be8c1b122c306894e8e07167c06e8b9288a70c8c22946f986d6353a37bc1bf03760dc412846a1918a3f8c4644693895a14cc28c466d8c0a365a330c37522911966008800d02c508f601c823c85eb162417a464980721eba0e9c59303a517c60b7907085db14cc176451d8b5614722ebc3950bad12f62bc84bc8bdb161c38445bf8be245f20f0c34303c115b633c8e7089c700e4624447b8072330a0eec38103b903a61b680e8846b0dec11a43d99d423a5a1dec34922690d3e18c90a885d30ba45bd42e187020b8218ec3890f790ade01c82b683c30d3c0f042c586ea3d8434580c91cbe0b147094139827216c20d5c767225906a601281ae8283050445c4195872a0d4a019c5f1006505060ca876703560dcc0a081a91ec905060ca81af063a0e3c0a081bd0026006c0dd86dd01220cac2fd41ab802600840d583bd01950e161ec89d8835706ac18e81950fc606542f681ae83570c740d58195037a070433f8791070a160c2b6869308f625f44c989d91392167440d90f9084e0c7c8548983103e274c4cd83931e5a056432c850288f71e440ca8661063a1e440d5867f070a0ce41bb83931a9a11ec23384e308c515b60ca85be870b06ac33f85870f220e140ca81bf0ece06a40e0836f06a60c741c9828288f70f6423d856d1272250440d893a8adb15b43da8639891625da1c2c1950b92176438b877906aa0dd41c285bf935611ee24589a6870b0e141ec837f073e20843ec847b0916250223dc8130cda25e21ecc48b139d0e164c989d113b225142b88123063e0fb218ec195035906ae1c281950ece0a2c14183bd035605bc1c987911eca0dbc1ec896f1272255c4ba897312fe0c741bf80b087b3124c4af89a5131624fc18e856d074d0ef61418195222e17b21c2c195124109564848493124106563cb88ff032a17b41de8393071a0e5412a83a1103e3cb449988df0dee0e121dec195034a1e4c0ca85ed06ee24a449988ef1c4a237a182c2bf064d0b661b78e2285930dfc1bd898883630e34186419591fe1e5c3c988d906b606541bf839f103e3cb488581a7037a06fc0e0890f0b3a1ecc23d8781072609fc38d8723032e0c344ce41958f2624ca0a0c5ed07260a2209ac56b07e900960a088d9026a24b40ca8025037a07040dd81b105b20b241de8339060a1cdc49943bd83760b641de8971134219243ca899c877b0d6c1bc8bf107b20e620d8c1b104ab0c6447c41b1837a07040dd82c90672426418287370d4206c2012c92d028223642e48013004a17642df4195925a050446c85c9002600942ec85bf125a04d40ca88d8826b050446c85c9002600942ec82550e2604d479b86391259095646c8141061e0d6c1de892d11be0df452b8ddf0732208448a86f504a90ef646c830f07791a9e0ac9130877b24b42bb88b9074e23a41b583bd0d1a24ca350c37906fe180c0ac89a08bd31bd435045bf8e2604d479b863884ab1f6435341b18aee0d6c1cf83d90ebd06561b582c882832364496825502821a340ca831f11e60dac47487951252386445c4195925a236412a81410d1a15dc0ca85e106d623a41d388b8832b378479f41439cfa09dc65e4141804a006c0af835b036222dc48e88df06fa166c2f486f914ae377c2df829f103e20840a081430fc21f640ca45e9861e0c642f488f88df315dc1ad86f9114e17843b946f986b61edc52b88de8c93378442a46398c9218e43ed4627838206ec86743d98dea20841ec82cc88f71ecc13d8984859307040dd82c9038e0b1a16cc37f06b615dc16c43bd86fe0d6c0e081bb0aee0e647c383ec85b30e641de83ec84ab236412a85d90ba21cec0de82d9061e189c18442d992660dfc16c847b13a90b66499837f06b607040dd857705b2) (ReplayFast.packedGroup 6 0x292351cb0313ea1a8c3eb87e3168a1fac16282b68fd71fac4318b2c8fd72dcc7de8b648fd30dd47b080c90d16202a351cb41160627d43f487e3168a0dfc35147e993ea1e943f187e9184a30bc4318b708fd327d42408b2c8fc70adc3c987a48fb707b43e547d7834a1e923e9c7d920851f4614b90608f9f030c01447bb86b2393a3accf2b16591bb625887588dc332f4860814e8d531a1c33b808689af0d5c26b46a394e6412459040b58d461a7c05a42e585ca22ba05ac0b5215d19a611b823f06a50ade5a189f50f4a2c0c3548b450cd22a4415b87e106022cb2334c37f0cd22aec83988210fb21b82334c66904520694539857706fe246c6b283f50ebe207c2f38f2d0f762cb2354c6a913e91b8670d87ce8d532cb42468795168119a63e88a9106fa02cc55d87d3159a006c1408b408cc716841be801b0ae60d741fa875f073e19a4331881f0fc23cb418085030dda183c37086a88fa71f44548856516591f463e88b4506fe06948248a728fa306943ca8a7307062d023e7c1a514e51f360b6836d1cf60a441a980ad042a22123e4c5391f611eee2ce844f0f06140c34f86a3215e1b8405a46a98d5221fc3dd47c78b3a437a3dfc76b1f8d1ef61ca8769043a397c064837102da025412885c51dfe013c0ec409582da0dc40648e5f06a60254128466f8cde02d643c87ba801702d400547bb816a21423d4c0b50f511ee66b287dd04f51ebe34180c9098d1eb621786291d0d1e9e2f985ee8f4b2cfc4fa848b16591e6614b81c084c70dec10b82631bf1171e2e3877289af0dfc79484d68efb1a1c0e44761822e1d823bac32d06111dc61bf83591e5209ea356c2591ef61ab23b0c07902c500d63ec889d00690e7640f885911360e7435587570d8100d605a83690aee3d1c0bf86d9021600d43d241f786ba07dc3ee91868eb304a48714755878620ba3a6c6290e991d4e16d863888eb1bd432f84748e9f0d6c603474d9f120fbc3a2c07719791cee14c81c88e530e44397878e8c4f39f425685ad197a189c28c47278e6e175a38fc37b20911bde3a487728d4313dc778463f8b5605240d144c186ea1304402863f08cd02fe05f80c500511a4e2fa85f30cc11a3673384608ccf32f411d80770152070407b464d87c208ea274c585095a13a2260c0511bea130433040b5816a22ec24589108c1b12b42c2860d0e1a160c0988e7b214213b231fce910cc118e62d484ad072e052473e81a32262189e28f8535013918362c584ad0e1a04c4274c53509d1180e2eb87a2816b02d44914239896a05440939168816f0dd42c580b708ce014411c83d30bfa19822fdc43d010d17be0fc863e8bd322743ec8f470bd23cfa05ac0b5120a244424388ba8bc3168c34945df8e1a3d822ecc04d1e7916560008562873315dc1cc454787ce0fa42e0800d079d134631482d087530f341e5800d1b250e967ae831f1bc102d61d488e1075202d41d28547034a22f43cb84d08a8f254c0d2894889a3251c2468942874b13443c9879712020d6c1d2893489a302d449743a589a224aa05ac0b50a72148448083a5122d13467958910816b02d42a381a511b502d645d84d1120222ec05a83a911c224d40b78769122e374c37e8f6f114e041c47a88eb0f6e3efc10c859489a302d40d0893512161e5424a892a83430efc26886f51f62399c32f81a11fc902d61d488e1034a236c2bb80b50b3a24422e8c3191bbd02d6480816901690e661bf835d07da17a41cc45c78dea1dd432f8fb089971bf4265454791c20ea61d48793126a151c45d459591e23d2c47d454787521e5c1c58911091a26bc74187e1103e0aec4b343ab82623cda1d4c92f12020df41ae904712020df41d488ba874b0e941d584d58dfa15bc2658dd287533a0c48842b7903e359205ac76307560ea405a8546847716ac22340cf8382068a01ec1a5019e008c01e823389162bfa0e1ce7b02620db486e823b058d033e01e89ea80971eb4167403d809627840d2804b007a122c553404b8b2a39ec1b681a5026205b419183a11042209c3ff889d103a0e3c14881c313ee15ac36091670dea27d426a82cf0b562f4c2568039056e012c050911d0476033a0e1c35d015a0e3c148802309161b0437a84d5059e070c15b8215047608cc55c45959cf604c4148836d0ba206942ca85c70bab122c59945d186da0a440988e7b0b2a27ea2e4ca5308fa296a2e3c02314bd16562c1870d1f3d0e0681b83b284bb0e0412e44d18b021f6c79f811f114a42148b0446b86320c5456c44118836147a117c37f06ba1d2c2b5839d0ea21d5c117914e87ef13dc2798e2a8763087413f438586823d9a00dc66500350dde03483f7201d0cfe7158e3309e638b2173cadb14da048c588401380260cfa16dc01309a10b2600985c68547004c1d8407f802601fa00ac0130029095e00982e684ab004c877420b80260b6a0f9c0130545079e009914283cb004c12b414f8026053a0e4c0130415070600981f2837f004c0e441b3802606ca0b2c01302c905260098148824b004c092410d80260432084c013021103ce00980f2837b004c433408f8026023a043c013010d00a6009802880cb019483d41bb80a617ba0d4c6a508d505061c48f3a81af1f4406b8eb70402360a06bc20f0406357a05ac7b71ac900967348d6b04023a92010c0b501ae22c200dc57307e9))) (q (q (ReplayFast.packedGroup 6 0x56405cc0b907a903fe15f807508fa01d405b82bf081a0e5c3c380ff0192206207fc7330e5a1c6c3b4837102da03fc16d82cb0442133a07fc32b0ffa1bd423440958822025205bc075016e16a42d780ff08d62b9c82b86d50f4503fe05b84410d2a16bc3d180ff0192202207fc075050203fc72f880888fb1b5473e40ff907232f45e98853064e010c6d68de501fe35b2220cc0517c21bf45ee40b7816e2022206c6730cfa0b6c1dbc6cd1cf90afe2d787a2816f08e403a83970b520dc40b685af0b12032472f83c510aa32f423087a30d06210c77e80b681ab11bc28f40b78b52122c24c8bff08ca118c2ac83c105b6147a03ac0b713fa02dc1db80750b5e204c06a81ad0a421034306858b02da21ac22040d581aa02dc15f856913dd0afe03a83b70c1a21dc06a80b71be621843db89ef08fa0afa244c29d0b9a137a206c9f1091227e203ac0b70a5601d215fd101146101d62d781ad016e03545288df310c21edc42c8f2d0b5e01d441682be80eb21dc05b80d5076e1d9c11c8a51081a1c6c1b8816d108a21f45e9838f02b23d2c71183d51b8a01d4073487d946e11f451c4877816e27aa439c7cf08cd123e529848f1499219644b89ee89f7290452184fb145d19362c28239203639ec428864d0f9d21362d58077032e37f42c285350366413c07780cf01e608e4426902909d10afe43282bf04f627c2438c851035914ae29589f290cb28f423e8a3e90870d1c70a47fd83a23fdc6dd43d585220c3206ac5af01aa0edc3d08f610d1603241b8880b0d1603242c4812508ca118c21f83c31cbe03241b881ad07aa18fc0938343100910463448679010d0c762088028857f440451342b58ad6159c52e40d58b5e03541ea83b6842b1ce43988cce833b065c0d640d581aa397c06480b706e205b42d781ad1c3e0f1409385ab033a065c0678461076e1d9c7b088050f420ad47d287070e160afc43982150dba0b2c03580750daa1e143178a21141e286438d831c88c3397c09383c506e205b423040b786e216bc0d685ab10ca08e405b80c91cbe387c1e288550ffa068c1a1879d100b1a2c7b08fa504a11ff643280b7078a16bc0d682390b560dc40b6819d0ffa118603b846101ce3bfa3fec5af035a219411c80b7033a03243fe88730f391ff62d781ad10ca08e405b83c5033a16ac0648855019e387c72f837102da01ac03a83b70d163d843d082b51f4a1c1c38582bf0dba3bf466786d50f0a202c31784370e3614842458bb517022ee42b38e4888c30f1472f80c90b120dc40b6807703ca039c21f887904a21a2433c808707be00042308dcf08c90b1e1a380950d060a2205bc5af10ee219440280b7030209040d685ab03460d045e98371058d02de43e85af035a219411c8805017a030c01485ab10ee21c40b6819d00ee01ac28d85170ab612cc3fe80b710261c2c44288430e7922161488739059521f62d781ad10ca20142d5887703020dc443e8bd303460d0412082c786560b1a43ec7fd10ca16bc43880b7035a08e440280bd018600a4035853f07c210cc24e848b09261b7461347fd90e21ff2402c80508ce0eda402c8710b5e21f429f81ad0b5621dc4328239025a033c4028885076d133637e84cc910b06b40ce816d0ece02dc4098873056a1c1c38582cb00d601dc219863b0511220e2458493184d21f62d781ad10ee219411c8871100a067443e83b68ffb122c24988090ffa208c3a58c2890ff0f4c32285f70bfa3a6a43ec16d0b5e1d9c05b881310e60ad4383870b00ee01ac165851b1087187421a8b0c900b0edc2d781ad0b5621dc0d1834310ca08e4438837110263e9442143d986e220141ec4879807241ba43bc5af035a219411c8157033221441db887382da21cc233487582ae052407380aa90e704b440980e7056a06aa428c0bd10a121c62d788650c1a1e72437c56b0ad22c9a326c4ad0c9a454a251c54b096a128a436cfc1008610d2067c393019d0bf61b8816d02a2055c0cc819702920bf407380bd211921ae6fe8585095a0dc40a881570292039c05e8f1d0aa6365427247058a6a2c32220c2810ece16ac256913104761c142b186290e7a023c5e9844121a905e62c5876706e205b40d58251053a19dc259817880b301642b148398f76448441c4867801e04ea432c8190b5e0f543ce485d911615b242dc3c722e521560ab8197029210460738cb887ab397c0648589035a16ac3458f6109ba1eec42a87a105020f5442d853f08ca1564208846287ab20fc015907d037a2f4c1ea8f7690b716ac28e85191f823e8242ace5f035a137434580c902a2194e7e0846289bb3d843b38e5f0b1216ac0b684ad1bfa13742b1843f087a0524079808f07ca08ea0d9c585095a0dc40b6807701ee02a42b1876b00720004448853507be06cc329485382ae0544073884890a3030c0a4484982a20dc40a4813b017a06342a680aa90871ddc128483b8086119a41cd109027520d600f84b502f12066245881890630a0416247cf817a1f3a416c2810f41208e2958b2a90370a5c0d5481989262c72409c6610d021e82404c48b092630023fec48b092630aa3fcc3e108611fbe1f085168fc701dc01442618d4a098413d47bb8032003409d41b183de06c2351c2b70f4a1e5c3518b408eb3167c3dd46a396061a8c3f18a7306b61d645a247eb877e14e421847d78fb2) (ReplayFast.packedGroup 6 0xa20fec1fd0a2900ce100803285830b0443c454f86d6210a291c5230a9d0dde30c837683870d1c0e1445188a216c217cc2f91f310b2601586a280ab1944164403b807601522d8c5eb231516161b986810ef115a62b5835d0271155e24988648a9b2c7424589ee8a930c8c54d453f86f641ca0f1c31903c61f741ac8ff48a270d644f1446783ca119a285c041107514060ac87370c4d13fe1d689f089f7380c78844ed88d211ac04844e9878610ca267c4cf0c81139e57681e3166911f60f7847c89bb1c045ba43bb8ed20eea267c3df0c3a146a251c54920a912762d49056892f10dc21885f71ff1123e259833088fb1ce4184446b808e010c273446980da01c422344618e62021a0fec1fd0a2d110654080dd1595103606d840c886b104418e440d81ba2f621ecc1711f590f4e06d80df15190ee657f8863150d0ebe2178047086d0c761b58f5285fb152c710415382b6054c09642dd8c52187421b412b8256438a15ac78705690b5e387885a858f12b428a807b209d0afe37e875e856b15b416d42af8e6e0c220e3d0d1038e439a13cc5a90e4d08861e481b3818e118a0d6c35d06b62d7a0cec35d06b628120cac27900e9050e0b89082805700ac7ac412d863a03560608028817b33044f940758ed208740ca402b8b5e06b409685af00ea00ac0b687690b5212b42c285631bfa0dc41cb847d0e6e035470f901b1cf608e4140864d017a1f3c046853508863a2c2e18efd079e13b415782b30dba1e146ad40d580ea00ac2d7812d08fa1cdc2d48397081a1e440b68769095a16142b18dfd05fa0afc06a80c91cbe136c23140d5850206ca015c5af035a04b403a85af081a11f40ce853f09fe00ac2d4816d0b12032442e846307820b6a015c075025a03540a1847d033a141c2d7853f0e5a0a042068cbd0f220dc401587110aae18040e888911d1610ca015c075025a03540a1847d0f0e067428385af0a7e1c6c2208281197a371411c840d0f2200ac19582211d160b1c29582b513e610cc31885c90dfa1d6c4468893113a20743608460858f19141e982cd03021ff20cec075025a03540a1847d0e5a1104140808d081a32f4015852b0f220dc42d782c7033a1c442ab860103a2224474580771aa210d41dc8a14833b11f43c38733050208e4220840d197a1e441b884f1065606741108e8b00ee371443f8430844337141b882dd1122039c05481d10cba0b6a0cec08d197a371429583d9215a123c16889f30dfa390c75a8ed51dee360478282d7040a41320a1c02b0a5601d4096879101aa1a54519814308fa1c6c39b850701fe0c9c767875d0f0e2234773889d09f61b042388a5a82871e4434a82210e6e06740a1422181fe0c9c76a419d997a16a41b885d70a36146428e8dc507c21f3c2514179987227aa096c5af025a00ac432412d858a1e8a06ac02b00ea16bc06a852b035a0544428840d025a444c23e85130a161b740bc82c70ca505e621b87ab075e0ee4522412d881a056442881510f2205e42a687ed10ea04b40ce850b08f9067634a815901fe0c9c5198ed4825b073c70b40d58b5e06b401580750b521da40b685af02a211a4096850b0a0239f43d1858b0a0a222c0ce80d510c9067609d800f058a110a096c46902ae0564428815100ea0e5c015837102da16bc24b8221033a1cb4399846b025a039c43c82510d521e8a235c37102da1ae409d886d1dfa0b6c34987a2833b21440a890bd033a21d40218051086108860a885a90ed205b4287851307be39f43d1858b0ac6222c35d82c50442219c221446990a216bc23387a288c316c42c88a3e82f30dc4438818c8287146c04ece7d013a32f204ac29b0e2900ae2d781ad00ea025401584dd08c100ae2d781ad00ea0e5c04a846900561e442c585a90ed205b40bc821d058a20d40a1417980ea02543c882888287050c65e8bd3109221440078467009e05e20a1c0f1028621ca015c677005619820a1c19702da0e5c10e81ab0b5209dc0a190570d7111a62d784690359088611c85a90442030c42880ce84430dc40b68397043a3bfc3b485f10b16119c11088430efa39f2234c075012a0354230c49d0f22220a110c72d0e661aa40f988431df9035611c83970b1616a41b880c91cbe1a2c7b083c510aa20143858cbd0442118416d80d4812b16bc04a81ac81ff03fc23442bf8b5205b43b484ad0b0a158c6fe87a305fa02a40cb86390476199c39980771f4e1bb4426409586e201d42d48095072e0afc0b68769095a16142b18dfd0b5e1e8c23582fd015218e422187370b863bf481586b909d23f7a17eccbd05fa11f20d9c371095a05b40d991210152065c28f82791dfa110a235c075081a025415f816d0ed216a425685850ac637f40648e5f087e04a40a4866700e6118a234c46b15cd0afe2d78e1f035a1c143264095857e0252163c1ad072e1a0c1408e5f019216a43b48441078a049c42a832b197a118428d872d0e660b1a15fc48b104503fe23582be816f056c0a98028812b16bc0d680b701fe0e0404a42bf863e2b5a04ac0750b520afc04a86d520ad025607f82bf00ea0c9c23e88190e661cb41cb87690192397c14080951072087c65e863f0a16010c5f640ff81fe01d42208469016d0b1e0b682c705961ff4300846288d30c6457b8aef15da0d742c886ac81ff01d407f8441872e16a482b873717a6)) (q (ReplayFast.packedGroup 6 0x13fe2318fc5078e17ea108c2111aae3a4c1048e5a899f12fc8ac44cd867645da252c271214508461088203041e3582108ceb90402361a102c4a5040a081c1088d5e840b3adc1028d82897f101c20984151ae9129676c8d6904123a8a028c051079d125603d815e89030f84219408f811e3532226c33b0bb5110663f901703910f4e38690d084af16b433a868507a6095c0e4877709490fd621f802887bb1a140f943d38cea1a140df43ab86fe201a1ccc4cf0c8d06e618f8ff4836f06dc0dc881487070f4c22042e389521332126c4a9097e09620e7c37f07ba11220b5c323105102c63908b42804305ac0108281092a05ac3cb80b1164e2c745648afd1f7e207c796827b0f2a2ca2058c0b10c8906a62ab8b0a81670da412640b1892a05ac3cb81a906fe073c05983831502279405886ec816702cc3cb81cf0ae60b8c7df881f1e5a0dfc89d86f509021c2415f84490d460fd40d28a8307562a3a171c35d06fe277c4f081a50646277415f882913e60e6435140b38f2e02cc0e7c1cf11da2b4c33189e4839f073c22684fe839f27ec55680db064609920d4c797039e06a45408a9b13ca069415d8a670fa620820d4c7970352073e0e7879515a9073e0e782e306ba15cc1be8795070e1d7c2a4859b0dea1bf437f86a3167a0eac57242e38aca27c20e7c79516a106a63ca867d0a9102ce4fd82e3152d008624a816b004202cc5528afd156e27bc15d88210fb206a45378e1b0f2e2c9a0d4cafd154a1e5459482bb103e0dfc3f089ef034a2a2c7418b1c816719143ca879701662b0c4f18ac106fe06a44f1825311ce198c31340b38f2e1e54059837f20e6208444e86990c3227ea059c9fd01662d420d4d04914c9008624a816b00422adc57e8ac90f2a1992010c02113ca120456540218c8a1e540d48021039e2b0c4f1844d0c4d06a60d4837b0b921e5c34945c98f2e27ea0d4c1a50352278c2408ab883531e540d483590f2e2d442f18a9683531e544fe89df035227c2010c5c90cd600844ee848114e1199659487711639073e2b981ce892b2c8c4fb8481165d05ae0b589f7168e12545914653837e1e3a2e4ca650e3e278a2c6cf2b1f7a0d6c5324557958a0eb457f43f593e21c7c538416b82d60fd44fc8aab160e1e4c5a7837f164a0aec824881f14ee1f840d28a951f9e2cc21fac16b0f260fd457e8b29154a0dfc15d881f1e5a113c58e43b9877227aa2a6c3730d0e17d43bc4549961629ec38f89fc88ff0cb42e4832a880708741c6881a87eb11fc24a89f0876710e430f843087071524562438187660c8438c40d381a62bb20e8c69d0d362cd20b5c16b03a10b8e38f81a514f107465a689fb091a2cca0b5c7a30a9a05ac1c1400b8216002a0e7c37b0b19061637f831f178505ae1ae8381164a27bc0e783f515923efc1bd881f10421f8444e8259163e05ac54582e3034a29bc0e8855682d7036c0c2816b164204fc39b85e087eb0e040e78391164a27bc3b483f5156e386453786ad06fa100c8b78e11104215bc56e87ff0f9a2c7a1fac76907ea2a2c0b781a51e9629bc2abc3a515b90fd61ae837d07e9073e1c08b2513de0a242ab8a8b039e0b8e55b8e19034a29ba0e7c55715160e5c1ae8aeb06f20e7c410889d0fb2207c40785a50ed208740d28a6f0aee05fc69880ad0cbe0c6412c8709163e2b742f4836b0be220045908251051a1c940e7865305c5155e1ae8aeb06f20fd62ab839e874705b41b8807487031da41c089f901662afc1d18af507220fd454a86d102de06947a58a7715c61f7c82143f581662afc2b9835d06fa10a4571829107ea3d24568871f070e1d7c15f8a770b361bd459d81311e6e2d021fac16d07e90e8e1d1866515291b46568871f0d9b069453b466586f206941fad04914ed0e8e1bc857306ba0c648c38ddf0da2207c59d86f50dfe1f84571814516823cdc058813114ed0e061ae86d9114a229c1d187b71f7e1b341fa866507022a044f290430ddb0694533466586ba1b6445283a30cca277c4f188b1034a2772332c35d0db222941d1904301662994313c1a514fd0e06366835d0db2229c3db8381057627821c0c21d06ba1b6445387b7114a0e8c3b4904307420e0437c836b1c4605b453043f58c4e0d7436c88a5074619942b981a507ea0de44f4904314d1189e3138a848d9b19942b9837d07e915365838afd092a27aa1c1c3830a9a2d2c5858b29169e2d4400d837d0cfb069454c454d870619f42a68b490d9a069454b46cd93f61b064318b328a9b19f41c181750a9a2c147ca89eb10c62bfa2a6c54d0cf91ab60d28a8a8cfb0e0c5928b4713f219f40d28a948cfb2d345838927089a198a1c1c67d165229ec5a78b51070627f233ec6c10cfa2c9c5848a7906fe41244fd467d8a9a19f457e454d86ba1ab42a646c1964a2c1c53b837f209227e2356c6650ae60dfc1fa4693a09229e233ec9eb070629aa0e8c29101720dac0e841e583ca063233bc36b1c4519ce007800d0186119a330c21f0df22faa329c13f019d074644e87d920d902e63b4836b1c46087c1c8829102de3bf40e881cf037e053c73e80b9197919461ec813a8aaf207c3f08fcf163915367958b1c873b155c2a6422f86ba0dfc2c9874b045e0e744108f2d113a1bdc8a7464d84f21e8a322caff090227aa313c379003518662408b328b930e3480545b18286) (ReplayFast.packedGroup 6 0x2c3a02fc13900560dbc10f804b073a20c4117848b104e20742c9882300bd08be1bf907322022ac2010c04b004220c414541b99f7a27c209cc139051e27f44fd856b045e27aa09cc31d02720b940dc82c913ea27ac4f889e3073a3ef44fc8125090627b209cc2e513d627cc2958357063e159c09c41b987060b92025c04b1596122c4f2804b86de0ddc24583890b26372c025829f057e2bfc1af81b9103e209c796881d0f021c6c8c48b2b07762ccc1dec56b045d0eee6e5804b02de0a3c2d7876709ce109c35185ab1f7204945e98159087e03dc03b885686ef0dbc1dd82c906ed0eee1b78dcb00960e0e21389ea86ef278c4f5877113e10dbe1478b35091627f21afcb3109ae2b7a172c9fd051f00ac172828f13cd0d4e05b851881b7103406d42e585ca1e4424843478f961cec12742e5857a1e2c45387b705ca087a19ec10d08c90c7601589e685d31f848bc40db81b628b20afc06d02bd0b9618f83a0835306a454342e38aca2cd20f8c72b03e1084e0e2821285bb15bc171402187ae0082169c0390cd106e61ab81b8857f0e7401042b782e2100a12ec11b04b9039e06080e6850f21b409d426b8ade0afa12bc3210c6d094e77a8e0b09923c5209cc5930271084e190821282730dfc09c424f87220c3211ccfe508c61ddc733422b8c524382113c5c1044d07860f0865c83e30b9411541c38b5a180a0cdc6d304fd00ae0158dca82c70e340f683d4825707bc1ea4109896204aa074c1e70a0e10e2058cf250d6d02263908b8c810b0ffc78040678a9611ba01ecc95179900ae1ce85af00ce00ac01e81ae805716bc033802b053e0adc04285ad0daa0a0411c84f1065606bc1c9836d078a43740e190db0382033c3b0827e810b02c43ce4067853e0adc1c985af010a03bc07882690e86019c0d740859eb208e42788b37053e0adc01585af0db61b5436e90c1078a0db4278853b05020e4c1298163197a068c3ce84c7094635340fd84c1105604241f880e906560ba416987cb00fe0b740028085154e02241bb82031e0102267558dd91d623acc8648841011103a60c080e9067a07c415041638daa1b7414083930336053c19581630f22175c2528ee504fe3e0c1a38fdc82c70cac3ce873f1a9a07ec385810903ae41740b18fd51451019e1e28286805716bc033829f056e0e4c01580ef01e209a47ac82870f4619cc145402b84ae16bc033823909e20a7c15b839302de0c742d68cbd094a1e8c1b7826b1eb2162c1459123043a093c015827f077a1acc221426b82de11fc82f826b1cf90c762d787a084af08e4278829f056e16bc3d1836f0f42019c0b7825704d211fc18e42578b0e0dbc1c98cbd094a0d4c38685830bda177c220825704fe0cac1a38d5c86a732f425285ad072605bc8918587068e0a541de827f087a1ad41ee81c8863b03c407781af078a0b1423382a101d10bde77c84f91c6d049e256816f0b020eec21e812685c301ec11a4239853e0adc2d786a3073a08e40d742cb895a04ca11cc39304720f140e090c10c7d03f61c180fc857b17544fd41fd9e8e2df2005c00b032505f60868f2481cb3e140fe40db81ca036c52d405f85ee2caa005c05f001605f215bc04b1b950a762e68bda84bb1bc414e42358e9a467c73e42338cbe0c720eec72503b9089e31e9000805700ac330421f846627aa0f1c72514750776407880306360774170825c8097012c0f1848b13d5078e0258afe827b179c337412787920f1c3a940b186de02c2073c21f197102c63868d4d0f41012e058804b13c902c6025848b1595012e02589e7051e012e058804b024e3d6407382c507ad039e01585af228214ec0738864824f0dec7ac813d03c61a8c2c781270ace27cc2c18e7b0cbe02b411a89e283c718340f1856713e5078e1bd81270b2227c209ec52b0c1a463a093c513027902c6058804b05120b243c8914103c6089c29140e78b161614385870722821a04339836f0ece05bc0648e5f024e153c40286dd0686039c3d7880b05960f8c21b910d1cf1089e1bd885910c23cb43db8449042f0aec5574135808240b2058c39d0922012c7ac80b10f2204d42b381e389162caa09ac13509162ae209ac53f104e207424588231be62cd2058c36f0e1a160c73d8d4d0cbe02b411a85ce8097012c7ac813500560adc2c7837b13f600ac8c780b0826b28944fd837b0ad608bc0b785af073e1a3c15f89fd104e1bd42d6881d22ce1a8c1ce81e313e502c62b4832313c1012e7ac804b0592163c1bd80b080970dec2d7804b0f4a163c058c5d50ad60d74293813c809702c41b6837b02de16bc1ce85ab0b1217543b1856b06ba3efc09a868f103e2084413865f0dea1ffc40e848b03c6208c3558545057e30cc5e58769072e085c40a828d06a6089c23280ad0302012a0f1c4ad203639ec8738001223902c61bd848b03c60b2401580b11c3e1522058c86f045e02c415e41e389160d7c24981e30a91124e437822f09262c9a0f1c03d03c615ac1ae8fbf0e962084290852f113a171a0f1cac103c62bda1afc48b073a0d7c2a4c8230e962cca1afc5ab09160dec0b785af095a406c01e8e7b21ce000488e86f50d1e2fe40f18bd0854f1cac3e1428f89162b7a116c28f06be2084116880d054d08b63b1881f1042205444e822c841308246e143358aee45ba070c65f066900d6070805f0069)))) (q (q (q (ReplayFast.packedGroup 6 0x5143c98bc6828b076c5b1401b93da05341e281f70f2a05745368a89162e0f143c98b1906fa0d7400d839f103e20843f0880d1f9e30241d1837102da0f141ca85a5043a397c06482191dfe153c0a28411057a1a8a10cc11f051a3d0410c86ff17c508661548be282bb053454483c503ee1e4c4f6814d0432092440f87e11f9e057460b4185984206145f34145828a153210cc3c50492207c41082330fc217a47e7821884670f1440f88210fc222747e782191ba6304a10cc793182d076e18381db103d00d62cf837d006a39620a6c16f071629b455a800103ee0cdc0a68f4b15b5053653681f7066e2ba41bc83190432208444e881f101e0f141c987930002169c11986a3057a053440083ed038218fc07382be87db00041f6414d8fb20f145f485e902990fb610e8adb057e17c414a84348467000410e872515b60fb458c82bf046634c21f6c393100217c474280ce866f0f143c983a5163107de58d81f183ee2a244f681f105cf1d6458741f183e22ad20fbc9ed03e22ad41e281f706fe41cc41087d91c3603920f8c1f103ef0b9c58c41f186ba0f140fb8a6d034a07c20fbc33715d215dc1ae837f078a0c640fb8bc307da377c87685990dea047c3518f3718250cde1bf83c5066e0dac148844f103e208479687d9113a11246e88f471a623cfc35180ad023e197c37a85e9059e0afc23c8462889f0aec551433786ba0dfc1cf837f078a207c4108f2d113a112479f86a30bd20cda1c3c46d104107c64f681f1162e2a2414085a1070e2b1a173c3c50f2e2c5c0f8c37f03e20b9a175c3c902910b9e536874f103e3cb42278b0e83e30afc2b387e905ce0bac43181f117810bae1c587e905d62d8a173c7e905ce288a2b3c9ed0ace0e2c5b78863182d159e1ae8f2b161d0e2e0d283c4827f16841c587e11e5a30c43c0916b027e1c6c2f086a28a9b087457480010cee36dc7a5446d983e30742f48c2085d73ef45b542e79f7a291a0f8cfbd161d048e1ee8441024611ba0edc7e114463f3c5e0415d95121a8c2cd835d13da3cd406e8b0e811b02347e9414d82ea0b9c7a38be881cb0694536408d81ca02340ed907505e601e418790eb0c5a18ac042814d078a06945748b1b15f629b4587835b21d905360ae81190a2a168c1e240e581323df483a814c811b076c17981f10b5201e404680e5023205720f8c1db0b520af47e941dba136076c1798079219a3e7473e82ea83b741d42a6843708da0bcc0ed813f061e2c4c57481f11635155e1ca864e8a9b0bcc882446da0ea0bcc1f8846d01091206048809900e210ba199cf3d0c0206f4269843d079d03ae37a811f0171029e3b786c30a861d9c2d5816f0b160dd436a86dd0902153421984fd0a0e03ac05480f7050209bc19980a7065915361ba858b211d12060358480877b1534571436786ba0d9c1de454388060d7c1eb80230a63119c220842306f21e4420683110e46207c79687810b3a0d4a199c38f06660c22042c531010a150c6bc454d8dfe1c0461d432188820c841dd4327864e1a5400480bd1466381a2a5c371225d152604183ba8147028c01445458a8a3afc2098ec08a8b101c2048ed2881f0d6c20783f8876719041d986468a7f14fc77086c91db514fe36286c71db1083e5a78ad116620eb454a41d19662074456542098d1214fa101c2031a8e376c1008dcc840708246a182031a81082610782088a8714c41fe8d7c8a7f0f044514531810a104c1fd8d7a810b105c20a808485b70b6c13e452f9db6080c752452b872206fc293c3d50ee9148e167829106550fde1fb8ed08a430e44329451389e613d472344fb9d4e080c1c444e78672411226bc57d0a9912ee26b840909750226392808889bb424c03d882e88a715bc22944d789ae102c1f98d7a89af35d41ff8eee899f0dfc3e240b98ed202e47af8676899312b425a813a8017166c00544c586fa2fd2260c5330d4d029e0b78e230ac609a432d80a6897f008c1af44a58326158a058cfa30161128e1be826a89430d74250449f898a00ea095c38d0e7204aa010c021170d0ac601082b0862700841894499804240ba249c021152512460108abc891700845674483804214c2237c0211671119e0108b0488830084570442380422bca206c0211695100e0108b4687bb008453a43d780422d221e2c02116290ef60108bbe87770084554439d8042127a1afc02113ed0d4e0108b2e82f70d940bd431d863a0d4c1af82031c5e13d4764439b841a081c72d43899d723a4c0ff8edc870732ac68984f51a0d0dde29c84ea86df3a1c1f0842e86bf3a7427a8e2686a73b4c1018e9e863b398c30a8e6085cb03bc0a742c98e6e0d4a15ec73320a50a3e1df90e702223e5c84b87f883271dac3b68086806b00d40c9425f84be2d9c37e8b6884bf1bfc26e425784ae13ec7018edd0ea23c7a12bc6f510be380c78987571dbd093626784bf082e102c779422d86f208b2117c7630ade0932116c3630736108c2a1822c842714a410982570ff6225210fc5251ffa0b72011c0210045022e1f8808a83c71c840f141d38b360e1a09ccfbd14e100860108f58824b0e4c0a781ef0f961e64186408f81de430202fc375011d012e12f87be80430dbc10f83bd00420af2015c6c1152d00860258139073a20c410f836f00560084117881f1e5a122c24c805f024a074c3514125824a) (ReplayFast.packedGroup 6 0x11cc6f143ab8b021a321d3c4d31fa10e7672f82be87170e2c1ce84f709f2379a1cecdbf1b790e2e6f48def09ea37021c3c5f1034d0dd606481a686cf2e4437e8b9483130e4c2d3818886cb34ec0fd8d3c8447088c10e80ca815315e425684470152158a1abc78719d50c36261830c867f01c485c43378b463ee219ac18120c50bbe00683d085730bbc15c413f827e207a18dc33f06363b1c27c8ed6863713d41fb41db8636076a197c481014d087e10f82588653132c6e9431b8636106478c432186e61aa470940bb8af202ea18dc4f509e6392a17bc2f71dd90c361f8848285cf0fc41ed408187e20e7200dc08100350b76243801a8593121400d42c18a5a006a15ec49b00350ac6205801a855b102400d42a9882a006a146c529003509361ff801a84770ff400d423387f6006a10cc3f30035084e20b801a83f7104c00d41dd8c66006a0ecc1dd03b10076292801c833705b40cd41f38b520b22026c04d03e507de3cb84be83e301348a840b38aee02ca0f2d00922da029a0f1c407003507762898e4109f23c4a0edcf0b1e0a38fc28d84f70d45076671e8f0109ee3c1a00ec01d05ba1bf42b7832f109622843b941d580a6369c32441d380ce131c2328519087a11820cdc36d058206320aec15d055a36420c2c52f1cd104d62ae85590a22143c186412f907e3e9a074c3b3014f093421c801a809b15f425f40218dba0212003c6db01d2013400d8393000e169c01080a7034603c4140902d0b6e04d43aa40a78502029a010c1a5000f001c0748021033503a6026801b000e03a41f090b9025e1b740c2819b8d86074a0c2c3df0b5605bc2bd85370a3a059c21c80cf0782115c28784a4825f013400d800707c242e407485ab02de22cc2868d99213a1b7421c40e987be0f842d5816f0ed2175c379872d0a1a42e436e909d01d100862d6874d0bad001e003804d003600843ca86dd025e3e6a010c007050201343618021034a012c3ce40218e7e054419586a30726029c0d785a70346300c79c827715f2000c7688e6d1dd23b1423882b0800f0754026801b030a1b0c00383c3018a012421890e70a6e0d7c2a180230ede0ca434a80210642048c7034007803618f431d86c30726001c3f681570292137c111819a800f006c0c285ab09e20e4c0c781a3019e3c8c25a85170a6e14d41af854300461dbc194918d0d2a008419081d91ada39ac7038e3101ca001a0eac04d003606142d586c302de021404784e90a6e14d422b845b06be150c3b7802306521a54010832119ea14140a180ce830b16ac1c98041222232540d140a797d619640654083891e0432026c0a707e2020c1688629030a16ac15e80f11f5e0cac0a886c30db601340e9c79d0ede150a026c5ab0b6e14742a281c1032e01340338518814f0cac0a883f10132029a0c2c3f10132020c07883e902a20cac05340e59d4e08046b640a78dba029a05fca211436287c0e78a12814f03942024083817e1a8c361828102a2020c2d385ad0a86119c211840d06ce0eaa041c0bf0d460a041f8809902a20cac0c280830046029c2484083817e0e4c0d1865917d60fc404c8185034a020c065815c830b02fc1f8839306be1e542d3873f03c6068c6b7810f07fe3b4205fc151017e0d7c3ca8184838b284c1a78a20830b27ac4f889fd069e27a20a8ca9f06460c6c57340bf87260cac1408bfd02a2055c05f81af0f2a121c5768ab915fe2cd4538872306ca133c2a083a6810735140418487154d0576081815c817f0fc404c81a5017e15246a2815d820234e2042c437010a006a053c0a7057e119c3d184990d8605742a184410dfe05fe116842282bb11041af83d709321a8c11487a303aa0cb437f879d0b5a1ac439481c30e6a1d3408686f3077604340e282130dba39ac00d869503ce3eec097c041192a3a62053c04b035d023e21984bb0035017e06280bf029e06048b2404b86ea05bc25f8441057e119c1ab815d09160e4c047817f0f2214c46a6840d09320d4c213859d0f8e1a8c267869717a6056438d81fb01e2012c053812f00bd029e2d583751a9a20fc38b80a70c95012e375804a814f19fc1ba8d4d0c0244dc053855482ff05fc1af415d86be05740bfc403091a0d4a0aec467097e11041ab8791081a12647fa881f1e5a09ec1a940a981521f8a097c12f024905161b681e481cb105c1ff8ec881c316042bb83690fb22274059817f1a62156407040b982b22f4c11d84d12261006e00d8afa806b0df419a881f10421f8401a401b83e22c6c0a28b19003605741bd814501722d6c1cf8821113a29b479f826b0fb237440568f47023e34c41e282bf01ca16dc23a40e59492123460940b9878a06940a2815d030a2c6200dc01b158e0f1405c80e5034a061658785651511039658b81f70f222c6205cc0e5163205741bd80b909e2039453683c5030a09ac1c38fbe830b07dc3ca83c4817302e40aec01b158d02e61e281f70d461e541bd80e514da0d6c0fb8a4b030a30842bb8fbf03a61ed43af840f103e2db45e286f5023e02e460a8ae901be07745d040e5828a07da005c39f103e1d8c0b481b70aee0e9441087d90fc2002c262401b93da0394173801a81cb07c458d8a89078a03941e28795162e051400d89ed1c322c620a6c16f0b4a1da42998fb902a2055c16583f4828b1e4c1e2401b829a07c41e2801b1792)) (q (ReplayFast.packedGroup 6 0x3dcc140826d1fb206bc0a9812709120a6417c81ef0bc204ec02783210f35049e10e812682a7087431584df071a0bec39b81278356054a089c015003212d408981110746049c26f82b702a70a043cd4127835e168c315862d0a3d005609382810f3606bc15f8281032a054c00a837102da1da42d280750f7a0974344833101d108ae35c8074832b16dc0d74153835e054c04c853921760e720a9c1af024e00541b881a50afe05b40a9822b0d460a0419289bd211e01c407f831b032a0c94351831b00571c6c075821707721f0c015425180e2467a115c1af002a054c1b8857f0b460e7402184c90a2e01c48474153835e069482041298d46058439f831a802b049c00a839c81eb03240a940c3863a08340ff8e288153138c3718c5c802b06bc10e838d06e206941968015001e0034061804f0502094415f868901ea09fc151879a802b0cb41c6837102da0054171902306960c0a00ac1af065a0afc0b683710502032400a827701520694094822b0612444c24a82e10c8e0a5e18081ae845703240b6821d071a0dc43df862302a7104427f40a9835e0a042bf816d0b461324445815308fa0abc35b4015835e0cb41c6821d04fe21a4054811120460054013843f066e3f9400040a9835e0e34184830306960a5c17180a904560b8432383018b6e0212170c7eb035d02a60d785a30a6602a216bc00d22e90b2e073863e835f43d40d78492857b029c2f980e884f301dc7d4404b80960e6c1c44269855208cc0f18d7084c7029c19981e783ce0aa40fd8c5a83cf079c62b407f88ca019c2318555087a01fc1a8422d86f2174209fc13f220103be0778f6c835f008c0d741cf8b320dfc7948502831b2a5c54781cf150d007654b801d151d012e27d8e6a8047069425f82bf034a008c145804b05060634116879d000e193415f8007018a069436e86e1021232547cd418d857e06942c4822d0046098c0c6833b067209a436d828a84d34454263806708c60f0c1418269032e04740e0426986be068c0a7911104f1098e011828b057e08b413183bf0786408c09d81830046162436d84c708ca157c141839307b209a40d1427986260c940ae4263857e118c36d828b0047069401142358ed216b42b140238096119c1eb8023042e1e7c140848b0f720d4a116c1a506be0b741a9421f8af64452099c31f14ae10a440f85411cb9005e2e08133002e3e9a107c5230659079e1098d1083870d7430941bf84fa451c08787ca834338746a482011c5105fe8a3827d0f1d053615882a91de904ce2e183c70885049e41882be82130b843a2823480bf008c17482bf00be069408483bb0a72068424689dc82132bfc53883a515bd017e15f8023034a0ba4093805f034227742468a7080bf049c08482bf0046017c36185ad072e083c09980850f4e17bc1e3918282673a2c85b90ad008e43148b141278b6e008a084c023057e1b0c0844123857a27c2084c5b70ab204cc2ac82d7087e017c2d68397024e0b840a78123021242b42f7808482470b842d683971022048a093c55905ae10fc2d68397197a40d40148e8b00ee048e04287eb0bdd017e2d6876902de14cc7dc814d059640d433340238f460afc01184bf0882017c2808423062a05bc3b485ad1f7210fc09382e90dfe0d7c233817f08c606fc116849080bf12fc237802305d211041b1849908ce374c45387b71fea122c13c83110845008e1af835305d21d8c15f87a508ce008c2cb835d08821bfc0bf805f08de14ec34a8dd3095215bc292821f0652345c44d881702460ed421d908a80bf0d7c1a982dd057e1604174835f02fe0efc792845f05fa3eec15f843f06be119c011844109320d4c17481bf0922017c0e18e7d09161a5c131405f85d20d7c0118441037e1d3402f41bf88ce0afc06483a507b9017e1af84670046110437f8499057e124411684230e5e06fc39a863d03ce3a2c020805f019505fe233802308821bfc24c82bf0d0619c433d83b7092206fc0bf42e987ae27ec5998795091a03aa107c74d228e39f202bc43d00ad03ae201820f01d5098e06f8262841f083c57a8b07069e2cc2107c20f08061b34583837f06b60ba45a08f290b710ba64fc82e916621674583837f041e05bc4938403057e11140ac8301103e2084796889d0a061e0c13d871b0c1e1c7434f8ad10bc204f459d8b4d06c237dc3b38ae31e962afa180c74f160d0ba658387d9078904f679f8d311c3604f2107c403041e03ae10b879301d5083e3bd8a9516622c1c15f820f13f2069c18087590fc22afc40f88311aca2d32075cb4d160e0ba40758a9485d32d34583837d06ba27e451582e9103d03ae3b4840302de06944fc8a77074a2b8c0758b3b0dfa09ac083837906f62afc57a8f4b15a103ae20181a514ee0e9457189f906322bd407583c590420aec55540eb8aee1f6444e8e1b1e8e41640758abe8633100c0d28a770aee27e41ae82bf06f20c645f890f310422cc405687d91e8e047c2ba82dc85c708741c68f4b0ca100ae01589fa842f27f410b83c5169d085e20685b716160b8c54c81a514f61e5c5a883db1042085a1edcb0b057e22740708dd316790f463bb82fc85c70b8c5a789fd078b123459a42e3878a2b0c171828115a90b8e585840d0f2e0b8a1e2c3c516150b8e1718b50878b27f43ac8b34827304e453543bb857a0b244f843b388e2) (ReplayFast.packedGroup 6 0xf8c0ca88ab014d00e60098039012e021c2ff8463032a0dbc09f4039816200e204bc0b10c3e10742fc8087007310f47928caf05c500be25581950072004c05880a703aa0f041e185531056312c66386e5046e019c88a84c710ba021c1ef83e3028a0a840178387051100be05881450d4608ac12e8281034e03dc33b802e80a7090c1208462805b397c0d34013832a42440098099014d004e849802d0026014c0588465225601ec8a386d5032a02ea029d12b00f6003400c9147056e441c36a828b019e0dd2016c0fb01620684000802d0c0a014c2a981d708f2331c11b85df1cf6065427f84650c52025c04e86a28203028c3cd409d821e0d340d3809d0cee0cac017c15102ba00ba04bc097006f14740d3402d83420654001c0fb20a200046a881fb0552361409780fb076a000c82886c51aa20aa40fd8d530f0a311c15b802d006e1434314909d05a2080c0808477011627e201bcd51056e079c827851900ce17643a48210805b0adc2f582a903f603ec287909d1a7a08c401b845110f61ec401681cc83431b6c071412f84fa043c09786a2802717f4009405d80ba0e0a0b5c1930782000209fd0b9014d0396218821881c302c40c98f89010e006421e908881a735440d084f71b123aec1008e948173077414681ea8167174c88f409b8b8a1aba045c08b04ba08ac3518aff16662cd41ae816b154d022e093819504562bfc045809b034e12b415f8a8d166a0df46ff813f103e2b7c8398e1f1571026e045825d0046026c15f8a71038e2cca04dc195004604ec04584ad15fe08ac12e80b901a6026c15f8a7116660384304409b986e06b45ae8bfb01661b3a045caff045609745958b33166a15bc37e913a80b712cc0f0403f88020caa007c0a7001e0212019c5f30bea17dc2fc8e6b1d863b8c2258b89106620dc42787c1057e026c6b6803f13f200cc3628ea71dce09c403c403f9ada00fc0818de5214a0394753805b0115026e2fa85f3063217dc2318ec3085a109476a8ecf228a026c7188e0709ea0c320e5c6472222137424b4117887e158414c80bb228a0a2c24b9061018e0f8408b8028837711dc6ee41b58d060a0a0a6c153034d052e08681e080170df4135800a825f0aa40f381fb09ee3522080c1010405048e058846482030404081836482172a3c50683211415038e164812301d5027e0a981a2812f10f421f808707ca00a2032cb891ef216fa01dc28b07620a22017c9e9042e27ec15389ea805b0a7c196401b8782118a001c2bf012e084c0979051005e00ec75b81b500b600b400d80d7040a11e40dd866d22fe0bec7078db507ce043c1a6914704fa181c7228df10466000c16f810b013e078a016d0511d6e1fcc071853d20ce391400182df00ca1fc43fa87e72076053427882b709fa0abc0a5909d08f2383c6da8e8f0faa00b42ee85c103963e9c14f87ba829b038c833800320a23adc29e8e4500ca1fdc1858269069a136c6f88e0f02062bc2071c2a91e1900ee849802fa0a2025c0978efb1d5231a471c814d1c1200bc08586430bba17d42fc80e31cea0a94100803b0396127c12987e520ce1afc0328002829b025c77d8faf22da0afc0978463029a0abc19a42139a3a33fc2fb8254825f025c6bb90931b05025e1098d77012e07ec6bf4097812e0abc1d48097055e11e46aa85e50a12352c283800309fa0adc62f86310fe6427469f9051006e357c06b80650fe21f9c0e5829f0e8e362c832812e812f09a426c8d8b20ce025a134c3e907ce170417741e783f60aa46c441af865a0f54195405181623e342358111005100c62e585c11cfa14847cb401785ee005c27984f51c75005e3508e34801f003c16b8fae801f00c42a38001095a0adc13b81e70ac6005c1e78051001a003a018cfd7079600c41e685c119b2021202cc059035d096e07e838a849b1b5c231421984d209346b982191af1093612682b11dd908ce75b8df104b63c6a0f5ceaf1e1e096c6f541e1810e05940f041e38f521fc40f540bb856e15642aa865706ae145a02cc1fb0466078c777400f84ee02ec0f3800f00b10b2616482dd13f10ca65008a050946280a0b9c0b102e63d8a190c22d14110ab615b9030847718a46d08256835f06bc776823b1de506be10c82ad1e0104fe09f81ae863f13040d7407f80fe06ba18cc7c9035d087e10f81ae862b135c0d74189831206ba189c351035d02ee05d81ae8623460c0d74209841206ba181c377035d0c0634881ae85db0bb40d742ff897a06ba17dcf37035d0be68b881ae85c73e040d742b99f2a06ba15bc5a3035d0abe29981ae854714e40d742998a6e06ba13bc579035d09763cb81ae84571e540d741cf8b4a06ba0d2c793035d054e2d381ae827716d40d741278b6606ba089c57f035d02c62bd81ae8147155c0d7408f8e42073a03cc1af0af6186c6958f250d7501ce0d7857b0c3602c2027c111057201240514015873a06bc039804f002a0dc40d2816d204a0cb40ca807909de03fc0894079835e01e4039801506e208740b682ff1ee6155c14082bf10621e6a03cc16d06961da41a2812680e706bc027801506e206940b6801900fa07b403c806f073a1eec15f828105c203fc19281130c8e01cc04741138d4604a4115831a809f0e740d78015009e003403e80790f7613242998350809f06bc08985a3002a06940b687cf02a6))) (q (q (ReplayFast.packedGroup 6 0x92c012402b82a233c4002801305c20ecc246826f04e627ac4f989e9004a0de4029824305a6114c2a982b303e227ea013c28b000a004c170815108e2368c5768aff16560e84116882116661f6416280a514e1005e1458289088a35ac2388611002e0b9c41e884701021b1c3628d671ad217cc34590bf0201005e03480631ab209bc6a24005832a001400b910d02a600bc0d1838f03ea0ce41a089bd0132008c0098027011609740158151065610bc1df9007104a154c37786d508ee0612017c005013244441e1914508c606d40134017832a005c01386a3137a057c002910d0456004c017828504b500be0028283004e097400b809900561a8c00983af220610bc1df8227000a08ac2b680870c5e1c6c07e821705aa0632015c0a90055009e0028288802f004c00b80a9004e0264015802f0be6006c17e9145062500be01990bf228a42f4171402b8c7618f406b4027a072005e00b82990131005e04c800500260ebc00b82890506444434180670625005e00290a7034e397c1414005802602c404c8005002e0adc14c802b034e05b46eb802f2206024488884690a360c4c2ac855b004e10bc1e0804108ca45fc85380c90516022c12e814b074e11f402582cd01fe28cc12f80dd0ddd010662786db18fe41fc145803b22960052013c0a9004e0b8a017c043078601041d782f50a16397c02b84628057026414c82b7005621a40cb803d075e1b6c2f9803280570e4c0c481a322220f0c02e83ae802f0264009801702a60e4c0178189034644441e1802b00bb118c12680cd210200ea017c0170726054c04c8c9510d20f0c01e802f049a17cc84a811d051500be04c88690786004c015c195085d005e6eb8195002e02a4013824d08c60a2c208868b019a1884069879a804f1b741ba828a802f004c00289bd02be026421783af2206005c04883c101621a8c145802f00ba08742a98459198e08fc2dd809708ca069c2b082c51cbe066c3de854f0056028a00bc281105600bc3514005937a0264009830f032a0014145822b0dba097436a842f075e0cac19683bf078220ac8818869012244441c687cb0e2209fc38d82251ebe085408f8db90d46008c009842f077e00740454005832a02640098281000a054c1c9802700ca068c0c49111011a005a032c09910d232540cb83af04120e62013c393050226f404c806510d23254013826f075e082485f81ae80cb0e4c0a982810132068c0c4910522220bcc00bc209075e0f0c039803a800b375c0028099034e005472f80c92226082404b812b065500164de815f032a004c002827522be43a40d740058d460a041148099088a15b406180a900a60cac1968005071a0a7c032803b2236005a061c099085e0ebc1e09103010e034c01d862f071a1cfa055c71b023e007610b801d05aa03744f589fb0d9627ca054c42b013101ce0b281c900e5028e13a8fab0c5d00ce85f851a805f0c74017820d040e394c06c8e50805f00bc06181ff1d5e13d4756402f9d1239fc27a8e1c8027004c05183c1006602a40178097051500be05180fb002600cc05480ab005e18b43c286250b960f0408681cf022d043600980a3006602a405580fb005e18b41f183c30c521894086812f0d160a2a097c0b1222a00a4097828b0f0a01842738289034e04944008324825f0a2c1b88e12821b02a43cd40a3806602a4231810d0c4a18a4144828b01460476345879a822f1484195410d8066118c0548411051502ae30f841d0c2e118a054c033002602a420e824c815300cc00980a9078203dc1ef862d015503de0588087087a0cf2055c013015203ec0178785065a0cac62383bf078200cc12e8711078602c405584c7222a038431483e30416069c1c7814f035d02ae00980a901f600bc3c2832b065a0a440308c47077e0f04019825d0e220f0c22a810d0c520f8c07b801f09720cc40a98495035e06c41a180f9015503de3c2832d00c2311c014820b01ee053419840f78656046408a84cd041d02a6019804f8db6118a019c33f002603dc0548033005e0a0c0ca80a7077e0f0422b845d02ca052c2a886290c5a0f8c12e878500c21c44195832d071a06bc027820f1ebe0db4601827e81ef00cc14540d78162021c0be86408153004c20e861f006602c405480871e4a19c414540a98c7a0a2a04ed1570302061c1074033805e004c05880c701820274054861f0842104417e8f25010e18f418a8033213613bc0f9879a8067108417e831107d6030406380d707c200a42fa8319062a18f42af85610182031c3cd81f30656395c122828900ea0e541498117070218f401983bd0d8a009206bc63d01920c543cd8109034d034e1448395007502a619f809d032a029a04ec0c1018e004c05880fb08360f0420e84570072426c04e80618152018423d820119b5027607d802f0026107405880c70182106c1e084570072426c62383bf013a0f8c09380e0813b03240a680b10026031c06080fb08360f0420e845700723e2c014802f08ba426c06b8785188e1a8c1df85630232045408d80d3065a1b24017836b059e1c440fb80ea80730adc87583e1032616c2017c03922fe00e441580130782025c1ef83e3005d025e058808708224602017c0390026025c01783c31f1230d4336882b1cbe154c15583c30162313c0339115005204740d3819905a500e600980970072) (ReplayFast.packedGroup 6 0x24124406b8212070416540698002049c02d81950f1a0f0c0278da503821aec0fc88690109013e02d81950f1a1e1c1e183c1025a013c037806d0a5605440d7851b063627d202dc00100b627e44f5821700d601a44ef89f10f663cc445a80fd0f6e20c418389fa80d727ac00089f90372278a034c1a700b727ac01189dd00020d6c4fc805b042d01963b38f6106e63d2c10e87bf107e44a438b83151d0d017614c815b1f99016e79589f080b31d9c16c405780d601b404f4007800e0582028c06d00a1014e058807e809f000424b404d80020af2025c00101d1011e04581d0808700046e44041885e016201ec16f046900ee15190e2806b09dc44f40338002026a017c00105150076089854a801f0004144400d84ee1392004c7030069001e151828e8007139418184b117bd000600181a7009a0a0415f8009032a01341c9825d000e000404f80f1001e426c7c585268003065436e8001009a0554007909b0019003e36e8001224e0212006c15507260fbc8cf8f8901de049436d8167179a2202003c001044e1a8c36e804d06560544003800d032e441432c8085014e075c27783bf003900360268001000e08ac39f815106561a8c1c986dd0d86027c18d90e10c0e173400280891dbe36bc1788ec5077e08ea004c04d0726054c0018009137a430c15f800d013e033c36d803c801b4444023804e80130afc36e8195014e20ac000808507c243ac09d815302de0974001804d078205ac1e183bf010600340b9909d029200a4021807f01ee0a6c04a832b02a213bc08f80090f0a3f741aa800f005e20841d08b5306ce2e540838b76805f1f6444e802f16b209645ab402f82f607f2007c08b0456071450840018dba065400181a704ba01341c98099010a4144017800105a2065c314913100a608ea000c003034e01341c98099032a0214017800f0002029c12e809f17a6055c2878057065608ec7d3402f821e0d3404f400380060afa006c55900b5000e0938195009a0194860825d02261b6c36a804100ce118c0018145065a0e0401d80fb02ba003434a8a331dce00bc6f2400d877e03cc7d3829d21ad000e026828100461b6c020846310561b5436e8065001a01ec03e838500660efc73d8003065a16f4040403380f6019436a804d00fa0e1402e86db08c60a0441586dd0046012c35183e1000600ca025c07b00ca013403e838500ba03ec140882b00950176026830f0b7a0542025c06504ba0134011808b0456007419587db0156012a00ec22b0f0a057405f400d801a008c36d804108c6044c232843d00ce1b5436e825d0456021404c806d22060efc28b86a300ba0074180804b065a0e04094401d80ca0134006808522060e14231809907820efc036801904ba0a04011808b0456047c14381831fba0c3c19587db0e36007202ec06d0046013411586951b4206f4180816321620172020c0230daa1b74089806504ba0134140816d018a429c197882b08ae01a4039808501320efc825809d059a0102039c06900461b74062832f08ae0134140882b0daa1b6c032811302da01f41c280730b2a00040018081071a04d40df408182a200ca039c0690dba0314197801908ae0134140882b022605b41df83e107820f8c0b5814b213a1ba435e809d04ad01a601186dd018a0cbc22b804d050220ac08980652182097401490b9010a01a41df83c100723e242e68da1000a082c1c0803280d3044c0b68595096a0fa2032c0230226375c36d81950dba021413c8077202a1192031c113028901760a8812880a70cac1c781ae809b0afc1158217009a111412e80530046063c361806300ba2a8447e82b91612001404586df0b3a09ec06f86a5115a09840a087d9113a077c10d813c80bb01745318a790646070c045405d86b601741fc4063857e08ac10b8765088a013412e805300461b0c54d8a6715a62b14002832302d215dc1b482bb06fe128404586df17861ed440f86fb1e5a0dfc2ce8783036e02d202ec81f1e5a0172030c277095a13b202ec27b0115015e0a9817305d5014e026802313d627844ee89e506b6022c1918ff5103e3cb413d822b042d013607e825d0456022c10b81a9009a0c8c1328a970f722a02026c21714fa0eb454d404b85f20c04196844c80930264042402581a200941e98898808702c488a8465016e074c39c855480830e0401dc08b076606ec766403395422784553831714f900be23b808a804f029c128842e804b012409b80ca8043065402c401b80360014144828b04da099c015836b0fe63bfa00dc00501361dac2e985cd05120a2c00d8053189e154c02681a7052a0e8c3cd401b843a311c3c281a706e211fa00bc11b20c1004e0648096800b004c002801680270014323801a800b065400280130041006e0028013052d005e00b832b065a1fcc144828b043a0e3414881ab0df21e6a00bc005002e0a24145801b004a0f0c1e0802f1896009a017c289071a0a2c8d28641007618741848fc305ca00ae00a81a6804f1e140308f4b0aa500960028013032a039200dc38d04e209bc0f781ed0ada039c208808700360f0406387f3062200a42af87d0802f00140098017032a125a00bc28b02a2001400980171ac63b3407586c70d8a3b247658243210239841008e9c802f0a2c1448151000a005c0758027005627c408281030c6a36ac6f18edb1e8a)) (q (ReplayFast.packedGroup 6 0x14c10f8148802f0a6400b4027877e0a8c11c40218e1a07c432a82a3077e177c0c883ab0446051a00ac015000d00760058006802b002c00a4017877e17b400e804a802b001c15f8aff0c160054013818f06fa0d74515826b1042227459583bb0ede0efc1518021214e04c41d5801708c5008615183bf007613ac17e86f50cbe3fca00ac02114e2009c0c78aff057e0df41ae826b1656387c00a8adf01fa04ca013cb33004e0084538818f057e2ae441881a5008e03f41618216804f08a4017401195720044003402182ea182a00fc7690ece002200ec12700c1000600080e28037049c06740038f6a000a00cc1272139005e0008cb4802737dc00140119c32000a006c0af0005002e2468002801300043cd4007800203aa001c2bf005e049c008800300b6002400381a50016004c24e800d226601c40c58da10f1e024c8628179008a00747408326801b0004005819500060032009c009000606540f2400b8012001c00182690022016c24e800700150046093819500b6000c00489eb034a001c3c39147225601ec1568519000a129c00883b51436287c16084d4802300040048195000644ac038800d8c8e029a004c0032122065404280030131001e0019091024e27ac0ca805b0006001c004800d010a41441a6810902fe451c1c8839500221f8440f81790741004600089f5032a27e405c8a06801b00044fa819513f2402401083c91fd207740ec4009824e0bb482782c71f4e44ac0188e7d0059001e093800300b61da40ca80070dce424400687330822088407a800904c5003602d81a50006001c848827d00420f248148e1f00b606540048084800f0004001805b032a191c3c487870ada001c1e382db0091002685681a6800f049c17f817f0081000e093805b032a00241df8007000600443c487ad03f23ecc3a084af0019004600483bf032a016c0088319001a13ac1d58689095e015473e90a68023001c00483bf032a016c0d280111cfa004c74380170539004e0ca805b002239f400483bf000e004c0d280330e26005e70f81a68023065400483bf000e469c013400380060042009c5c10bea3a1a008c12707220efc2b6878f0e52148439a87ad082217d418c400380021fcc1df81a50ed202c400881a702120b8421780791e96010c00140118002032473d83ab002a0a7405986ba800f049c004805b0ed212b48738173000e1cdc280805d01e6069a003c1270012434487384ad077e065400881a7214e001c73d846302421462008c1270002016c004817921a2439c1828769032a1fcc7dc84ad02e60efc4fc80110f0e02ec31c8051009a0882008c4ad1cfa0ad401a85f50a7d002602d801100121274005c00b00b50026004812700b600442b682090a42002e0d2801a8013049c004801902e2016c3b481950016173425b8f89213a00cc020400b824e27ac02d81a5019206744fa800902e21da405880050016158c21d89ff1432286c50f81690b2e08ba005c127019227d4008856d0012016c0d2811b002617042908017072a0e5c005810a802f00240b8805b0ed24182009c08708220f0417e4011801205c402d87690f1a004c00b81270002002400c819500b61da43c38013019200dc8cf81a50f1a05c484e804103f201e44008fc91466049c000805b032a1e1c00c801102e21da44fa919f03b6046484e81cb0081004e093805b0ed2069400481950f0e1e3400982090e22025c0e481f90c4a448421780850056019c28a89f5003e28cc0ed811101da397c05e8e0c803f0064008801f00c6444465e81a68057049c0b8805b034a1da40ca80b108aa0cc40a181150232046c4fa81db047a433c5194013800205dc27088010d290026000819500b600240098039007a118c1048fef00aa05dc0f4802a807b0dd401cc05b032a004c3c6800900720424072842f00ae00f406380d4807b0334231403980020654011816f00b6004c3c687870012069401c802908c60b8c02a80bb02ee05640f48179064d00a606380c1005205247e640398002082480880c70182070431f4013824e00240ca805b0ed200e40b9803d034e39f402782b504121a24063801302921fba027c127072e1eb408481f901ca015c83c90b9041100f62b6805b034a032410480688073002402d855905fa0b8c34480c90071002602d83c100d6013c0048039807239f40d3400980d6002422a805b016200f2027c05b00d6002422a80b1009e00f601e81a6809f0f0402d804f039200242ae86f1048e01d2027c00100b606543c3800908aa19e405886bb02ee18940278fb501f2146c25c803c80d7000400486790782016c0d2816d0046397c7e0806903d21aec07c8625009d01a6093805b0a42006e00d89ea80730ad435e4009824e0f0402d81a513d600242b68521003727cc4fd822d13d1004e014812d0142087a005c05b034a002a004c3c30782065402d80b10f0e00242e985cb0cae1bcc04b8013018200a400d81a7007a41a425c400b93d60674005401b8002049c4f5805b034a0f04009819d012e03041e181950162107c869803900f601f44fa810901c20d24127810b00171314194800b01b50026000805b0f1a0f0c03486250d7601ac004827900ee40540914009800201a420f89eb00b60f0c3c686250d7601ac00d8787078206944fc812d00f601f41a3810b0f7a27fc50c88c3143e) (ReplayFast.packedGroup 4 0x57e065400a80030e36001c011800b042e00140008009157216345594009800e04e4006801d15fe2c043bf88870025000600a80050016002401180030002009c00d80251cee1cfc0108058800b002c004800300023d841b98005002e0efc86587ac800b00543f980030016002400080050e7e0e3c032800e800b0054001800b00123d84373868b003e0004002873d0c3a18a400c842e800b00540088003001600247b086e7000a1a2c10b815900a602b4550801d800e0dfc1ad839f1e5620843eb8b2a80230054001800b00123d8437380050046298a005c01f000e002c00a81a505d2008c538801d0021000e003800b002a000457f8003004629c41ad8195003e007400480290d160f0c0d9401d802a1fcc0038aff034a017c1748b2b045a0e941358aed15be0dec7a58aca8007005455c8aff003a008c53880111666069410b872106fe1c8c351800315da15c418f8b2a803b0054015801d15fe2ae41ac802314e2004459981a5042e0dfc603819f000500ae3f98007003e002c5538aff064618d400280331dbe00fc0074029802a000410b8009011e1a2c7b086a3005614740144015802a0074546401b85460efc01d83d109d500663f98299078600ac0608019029212d400d800e8057))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28131 : (runProg 6 (evenMask 217) (s28131,get4 s28131 0) p28131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h60 h64 h72 h76 h80 h84 h88 h103 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R (R Z4757 u72 72) u96 96),Z992,Z992⟩,⟨Z1826,(R (R Z5717 u96 96) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z7209,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z157,Z3823,Z157,Z157⟩,⟨(R u88 Z1231 88),(R (R Z4923 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u40 Z2034 40),Z6116,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2775,Z7534,Z2775,Z2775⟩⟩,⟨⟨(R u40 Z357 40),(R (R (R Z4079 u12 12) u76 76) u96 96),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1406,(R (R (R Z5005 u12 12) u76 76) u96 96),Z1406,Z1406⟩,⟨Z2219,Z6556,Z2219,Z2219⟩,⟨(R u60 Z2962 60),Z7776,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4386,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6866,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R (R Z4798 u72 72) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z5784,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z7316,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,(R (R (R (R Z4941 u12 12) u76 76) u84 84) u96 96),Z1321,Z1321⟩,⟨(R u40 Z2052 40),Z6216,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2802,Z7582,Z2802,Z2802⟩⟩,⟨⟨Z466,(R (R Z4102 u12 12) u76 76),Z466,Z466⟩,⟨(R u60 Z1428 60),(R (R Z5023 u12 12) u76 76),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2242,Z6662,Z2242,Z2242⟩,⟨(R u60 Z3005 60),Z7844,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z767,Z4510,Z767,Z767⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5378 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2398 45),Z6953,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1133 88),(R (R Z4852 u72 72) u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1917 109),Z5960,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7377,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z283,(R Z3984 u72 72),Z283,Z283⟩,⟨Z1350,(R (R Z4964 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2150,Z6378,Z2150,Z2150⟩,⟨(R Z2839 u103 103),Z7691,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z525,(R Z4158 u103 103),Z525,Z525⟩,⟨(R u93 Z1489 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6734,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4618,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,(R Z5465 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2506 113),Z7066,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1171 u24 24),(R (R Z4904 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1972 u104 104),Z6016,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2736,Z7513,Z2736,Z2736⟩⟩,⟨⟨Z315,(R (R Z4055 u12 12) u76 76),Z315,Z315⟩,⟨Z1382,(R (R Z4986 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2180,Z6440,Z2180,Z2180⟩,⟨(R u49 Z2895 49),Z7723,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4280 u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1506 29),(R Z5198 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6815,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3105⟩,⟨⟨Z953,(R (R (R (R Z4735 u12 12) u72 72) u76 76) u84 84),Z953,Z953⟩,⟨Z1800,(R Z5606 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2524 49),Z7122,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z999,(R Z4772 u72 72),Z999,Z999⟩,⟨(R u40 Z1830 40),(R Z5753 u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2576 49),Z7252,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z164,Z3854,Z164,Z164⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R Z4927 u12 12) u76 76),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96)⟩,⟨(R u40 Z2038 40),Z6148,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2779,Z7546,Z2779,Z2779⟩⟩,⟨⟨Z406,(R (R Z4086 u12 12) u76 76),Z406,Z406⟩,⟨Z1410,(R (R (R Z5010 u12 12) u76 76) u96 96),Z1410,Z1410⟩,⟨Z2224,Z6584,Z2224,Z2224⟩,⟨Z2989,Z7789,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z712 80),Z4418,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1568 29),(R Z5353 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6872,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R Z4814 u72 72),Z1095,Z1095⟩,⟨Z1859,(R Z5794 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2615 113),Z7326,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z6244,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2810,Z7592,Z2810,Z2810⟩⟩,⟨⟨Z492,(R (R Z4106 u12 12) u76 76),Z492,Z492⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5028 u12 12) u76 76),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2250 60),Z6680,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3012⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4526 u96 96),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5383 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2420 109),Z6985,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1137 88),(R Z4861 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u40 Z1928 40),Z5976,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7390,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z293,(R (R Z4018 u72 72) u103 103),Z293,Z293⟩,⟨Z1355,(R (R Z4970 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2156,Z6388,Z2156,Z2156⟩,⟨(R u40 Z2852 40),Z7699,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z534 u12 12),Z4183,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1494 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z6773,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u60 Z3055 60)⟩,⟨⟨Z906,(R Z4630 u103 103),Z906,Z906⟩,⟨Z1756,Z5472,Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z7086,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1177 88),(R (R Z4909 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1976 u104 104),Z6046,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2751,Z7518,Z2751,Z2751⟩⟩,⟨⟨Z322,(R (R Z4062 u12 12) u76 76),Z322,Z322⟩,⟨Z1388,(R (R Z4992 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2185,Z6508,Z2185,Z2185⟩,⟨(R u113 Z2927 113),Z7728,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4300 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z5245,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6834,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z960,(R (R (R Z4739 u12 12) u72 72) u76 76),Z960,Z960⟩,⟨(R Z1813 u103 103),Z5615,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),Z7143,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,(R (R Z4787 u72 72) u84 84),Z1009,Z1009⟩,⟨Z1834,Z5760,Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z7285,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3861,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1281 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2044 40),Z6160,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2784,Z7553,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R (R Z5014 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2232,Z6630,Z2232,Z2232⟩,⟨(R Z2993 u124 124),Z7820,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4446,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5366 u84 84) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2384 45),Z6890,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R Z4830 u72 72) u103 103),Z1114,Z1114⟩,⟨(R Z1866 u104 104),(R Z5818 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2628,Z7350,Z2628,Z2628⟩⟩,⟨⟨Z262,Z3884,Z262,Z262⟩,⟨Z1341,(R (R Z4953 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6352,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2822,Z7613,Z2822,Z2822⟩⟩,⟨⟨Z504,(R (R Z4116 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1473 29),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2264 u12 12),Z6684,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3041⟩,⟨⟨Z830,(R Z4546 u96 96),Z830,Z830⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5388 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6994,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R Z4869 u72 72),Z1146,Z1146⟩,⟨(R u40 Z1940 40),Z5988,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2708 113),Z7492,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4036 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1359,(R (R Z4975 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2166,Z6408,Z2166,Z2166⟩,⟨(R u128 Z2871 128),Z7703,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z551,Z4246,Z551,Z551⟩,⟨(R u93 Z1498 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z6799,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u60 Z3062 60)⟩,⟨⟨Z927,Z4654,Z927,Z927⟩,⟨Z1762,(R Z5486 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2514 113),Z7091,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1181 88),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u40 Z1983 40),Z6064,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2763,Z7524,Z2763,Z2763⟩⟩,⟨⟨Z343,(R (R Z4067 u12 12) u76 76),Z343,Z343⟩,⟨Z1393,(R (R Z4996 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z7739,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4322,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z5279,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6839,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z981,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),Z981,Z981⟩,⟨Z1818,(R Z5658 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z7158,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4791 u72 72) u84 84) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1838,(R Z5767 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z7311,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3868,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1293 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2048 40),Z6184,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2795,Z7561,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4096 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1420 60),(R (R Z5019 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2238,Z6644,Z2238,Z2238⟩,⟨(R Z2998 u124 124),Z7830,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4490,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5374 u84 84) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2394 45),Z6948,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1124 88),(R (R Z4841 u72 72) u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1870 u104 104),Z5845,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2651,Z7357,Z2651,Z2651⟩⟩,⟨⟨Z269,(R (R (R Z3974 u12 12) u72 72) u76 76),Z269,Z269⟩,⟨Z1345,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1345,Z1345⟩,⟨Z2133,Z6365,Z2133,Z2133⟩,⟨Z2835,Z7620,Z2835,Z2835⟩⟩,⟨⟨(R Z508 u76 76),Z4130,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2279,Z6720,Z2279,Z2279⟩,Z3045⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4589 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,(R (R Z5396 u84 84) u103 103),Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z7039,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1165,(R (R Z4879 u72 72) u103 103),Z1165,Z1165⟩,⟨Z1967,Z6004,Z1967,Z1967⟩,⟨(R u113 Z2720 113),Z7497,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z303,(R (R Z4050 u12 12) u76 76),Z303,Z303⟩,⟨Z1369,(R (R (R Z4980 u12 12) u76 76) u96 96),Z1369,Z1369⟩,⟨Z2176,Z6426,Z2176,Z2176⟩,⟨(R u88 Z2879 88),Z7718,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z557,(R (R Z4270 u84 84) u96 96),Z557,Z557⟩,⟨(R u29 Z1502 29),(R Z5086 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6807,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z933 u84 84),Z4706,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1787,(R Z5564 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2519 113),Z7100,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R (R Z4919 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1995,Z6088,Z1995,Z1995⟩,⟨Z2770,Z7528,Z2770,Z2770⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4074 u12 12) u76 76),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1400,(R (R Z5001 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2209,Z6536,Z2209,Z2209⟩,⟨Z2952,Z7752,Z2952,Z2952⟩⟩,⟨⟨Z689,Z4342,Z689,Z689⟩,⟨(R u29 Z1554 29),(R Z5317 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6849,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3209⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4747 u12 12) u72 72) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1822,(R Z5685 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z7204,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,(R Z4761 u72 72),Z993,Z993⟩,⟨Z1827,(R (R Z5727 u96 96) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z7211,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z160,Z3824,Z160,Z160⟩,⟨(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R Z4924 u12 12) u76 76),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96)⟩,⟨(R u40 Z2035 40),Z6120,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2776,Z7535,Z2776,Z2776⟩⟩,⟨⟨(R u40 Z360 40),(R (R (R Z4080 u12 12) u76 76) u96 96),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1407,(R (R (R Z5006 u12 12) u76 76) u96 96),Z1407,Z1407⟩,⟨Z2220,Z6560,Z2220,Z2220⟩,⟨Z2965,Z7778,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z709 80),Z4402,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1565 29),(R Z5342 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z6869,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R Z4803 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5785,Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z7317,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3877,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1322,Z1322⟩,⟨(R u40 Z2053 40),Z6220,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2804,Z7583,Z2804,Z2804⟩⟩,⟨⟨Z478,(R (R Z4103 u12 12) u76 76),Z478,Z478⟩,⟨(R u60 Z1431 60),(R (R Z5024 u12 12) u76 76),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2243,Z6664,Z2243,Z2243⟩,⟨(R u60 Z3006 60),Z7846,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z776,(R Z4514 u96 96),Z776,Z776⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5380 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z6954,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1134 88),(R (R Z4857 u72 72) u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1920 u103 103),Z5964,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2677 u84 84),Z7380,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z290,(R (R Z3985 u72 72) u84 84),Z290,Z290⟩,⟨Z1351,(R (R Z4965 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2151,Z6380,Z2151,Z2151⟩,⟨Z2840,Z7694,Z2840,Z2840⟩⟩,⟨⟨Z530,(R Z4159 u103 103),Z530,Z530⟩,⟨(R u93 Z1490 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z6735,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3050 u124 124)⟩,⟨⟨Z883,(R Z4624 u103 103),Z883,Z883⟩,⟨Z1751,Z5468,Z1751,Z1751⟩,⟨(R u113 Z2507 113),Z7082,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z4905 u12 12) u76 76) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1973 u104 104),Z6020,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2742,Z7515,Z2742,Z2742⟩⟩,⟨⟨Z316,(R (R Z4056 u12 12) u76 76),Z316,Z316⟩,⟨Z1383,(R (R Z4987 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2182,Z6444,Z2182,Z2182⟩,⟨(R u49 Z2908 49),Z7724,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4284 u84 84) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1507 29),Z5212,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6830,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z957,(R (R (R Z4736 u12 12) u72 72) u76 76),Z957,Z957⟩,⟨Z1801,(R Z5609 u103 103),Z1801,Z1801⟩,⟨(R u49 Z2525 49),Z7124,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R (R Z4773 u72 72) u96 96),Z1003,Z1003⟩,⟨(R u40 Z1831 40),Z5756,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2578 49),Z7273,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3858,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R Z4928 u12 12) u76 76),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96)⟩,⟨(R u40 Z2039 40),Z6152,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2780,Z7547,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4087 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,(R (R (R Z5011 u12 12) u76 76) u96 96),Z1411,Z1411⟩,⟨Z2225,Z6588,Z2225,Z2225⟩,⟨Z2990,Z7794,Z2990,Z2990⟩⟩,⟨⟨Z715,Z4434,Z715,Z715⟩,⟨(R u29 Z1569 29),(R Z5358 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2365 109),Z6875,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1101,(R Z4820 u72 72),Z1101,Z1101⟩,⟨Z1860,(R Z5795 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z7344,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨Z1335,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1335,Z1335⟩,⟨(R u45 Z2095 45),Z6272,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2812,Z7598,Z2812,Z2812⟩⟩,⟨⟨Z495,(R (R Z4107 u12 12) u76 76),Z495,Z495⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R Z5029 u12 12) u76 76) u103 103),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2254 60),Z6681,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3018⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4534 u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5384 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),Z6988,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R Z4864 u72 72),Z1138,Z1138⟩,⟨(R u40 Z1936 40),Z5978,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2682 49),Z7395,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4020 u72 72) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1356,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1356,Z1356⟩,⟨Z2157,Z6392,Z2157,Z2157⟩,⟨Z2867,Z7700,Z2867,Z2867⟩⟩,⟨⟨(R Z536 u12 12),(R Z4222 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6774,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u60 Z3056 60)⟩,⟨⟨Z907,(R Z4636 u103 103),Z907,Z907⟩,⟨Z1759,(R Z5481 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2511 113),Z7088,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1178 88),(R (R (R Z4910 u12 12) u76 76) u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u40 Z1978 40),Z6048,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2754,Z7519,Z2754,Z2754⟩⟩,⟨⟨Z323,(R (R Z4063 u12 12) u76 76),Z323,Z323⟩,⟨Z1390,(R (R Z4993 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2186,Z6510,Z2186,Z2186⟩,⟨(R u113 Z2928 113),Z7730,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4306 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5269 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6835,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z962,(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96),Z962,Z962⟩,⟨(R Z1814 u103 103),Z5633,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),Z7152,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1015 u24 24),(R (R (R Z4788 u72 72) u84 84) u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u40 Z1835 40),(R Z5761 u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2588 49),Z7307,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3863,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2045 40),Z6164,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2785,Z7554,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1415,(R (R Z5015 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2235,Z6632,Z2235,Z2235⟩,⟨(R Z2994 u124 124),Z7821,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4450,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5368 u84 84) u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z6903,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1116 u24 24),(R Z4831 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1867 u104 104),(R Z5822 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u60 Z2645 60),Z7351,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z263,Z3885,Z263,Z263⟩,⟨Z1342,(R (R (R Z4955 u12 12) u76 76) u96 96),Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6360,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2828,Z7614,Z2828,Z2828⟩⟩,⟨⟨Z505,(R (R Z4118 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1474 29),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2269,Z6692,Z2269,Z2269⟩,Z3042⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4550 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5389 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7017,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R Z4874 u72 72),Z1148,Z1148⟩,⟨Z1943,Z5992,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z7494,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4042 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1360,(R (R Z4977 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2170,Z6412,Z2170,Z2170⟩,⟨(R u88 Z2873 88),Z7712,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z554,Z4247,Z554,Z554⟩,⟨(R u93 Z1499 93),(R (R Z5077 u84 84) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z6800,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z930 u84 84),Z4674,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1763,Z5527,Z1763,Z1763⟩,⟨(R u113 Z2515 113),Z7092,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1182 88),(R (R Z4915 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u40 Z1984 40),Z6068,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2764,Z7525,Z2764,Z2764⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4070 u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1394,(R (R Z4997 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2197,Z6520,Z2197,Z2197⟩,⟨Z2942,Z7748,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4326 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5286 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6841,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z982,(R (R (R Z4744 u12 12) u72 72) u76 76),Z982,Z982⟩,⟨(R u40 Z1819 40),Z5671,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2549 113),Z7165,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),(R (R Z4792 u72 72) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1846,Z5769,Z1846,Z1846⟩,⟨(R u113 Z2602 113),Z7313,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3873,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1299 93),(R (R (R Z4938 u12 12) u76 76) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2049 40),Z6192,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2796,Z7562,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4097 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1422 60),(R (R Z5020 u12 12) u76 76),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2239,Z6648,Z2239,Z2239⟩,⟨Z2999,Z7833,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z757 80),Z4494,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5375 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2395 45),Z6949,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R Z4848 u72 72),Z1127,Z1127⟩,⟨Z1871,Z5848,Z1871,Z1871⟩,⟨Z2660,Z7360,Z2660,Z2660⟩⟩,⟨⟨Z270,(R (R (R Z3975 u12 12) u72 72) u76 76),Z270,Z270⟩,⟨Z1347,(R (R Z4960 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2136,Z6366,Z2136,Z2136⟩,⟨(R Z2836 u103 103),Z7621,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z509 u76 76),Z4134,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6724,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R Z5403 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2491 49),Z7054,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z4881 u72 72) u103 103),Z1167,Z1167⟩,⟨Z1968,Z6006,Z1968,Z1968⟩,⟨(R u113 Z2726 113),Z7498,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z308,(R (R Z4051 u12 12) u76 76),Z308,Z308⟩,⟨Z1374,(R (R Z4981 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2177,Z6428,Z2177,Z2177⟩,⟨(R u128 (R u88 Z2881 88) 128),Z7719,(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨Z558,(R Z4276 u84 84),Z558,Z558⟩,⟨(R u29 Z1503 29),Z5155,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z6811,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z936,Z4730,Z936,Z936⟩,⟨Z1788,Z5593,Z1788,Z1788⟩,⟨(R u113 Z2521 113),Z7101,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R (R Z4920 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1996,Z6092,Z1996,Z1996⟩,⟨Z2772,Z7529,Z2772,Z2772⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4075 u12 12) u76 76),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1401,(R (R (R Z5002 u12 12) u76 76) u96 96),Z1401,Z1401⟩,⟨Z2212,Z6544,Z2212,Z2212⟩,⟨(R u60 Z2957 60),Z7754,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4346,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5322 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6850,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3211⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4749 u12 12) u72 72) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z1823 40),(R Z5686 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2553 113),Z7205,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,(R Z4766 u72 72),Z997,Z997⟩,⟨Z1828,(R Z5736 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z7213,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3830,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R Z4925 u12 12) u76 76),(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96)⟩,⟨(R u40 Z2036 40),Z6132,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2777,Z7536,Z2777,Z2777⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4083 u12 12) u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1408,(R (R (R Z5007 u12 12) u76 76) u96 96),Z1408,Z1408⟩,⟨Z2222,Z6564,Z2222,Z2222⟩,⟨Z2978,Z7779,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z710 80),Z4406,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1566 29),(R Z5343 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),Z6870,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R Z4811 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R Z5790 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z7318,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1327,Z1327⟩,⟨(R u40 Z2055 40),Z6224,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2807,Z7584,Z2807,Z2807⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4104 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R Z5025 u12 12) u76 76),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u60 Z2245 60),Z6668,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u80 Z807 80),(R Z4518 u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5381 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2411 109),Z6955,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1135 88),(R Z4859 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨(R (R Z2678 u84 84) u124 124),Z7383,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z291,(R Z3994 u72 72),Z291,Z291⟩,⟨Z1353,(R (R (R Z4968 u12 12) u76 76) u96 96),Z1353,Z1353⟩,⟨Z2152,Z6384,Z2152,Z2152⟩,⟨(R u40 Z2843 40),Z7695,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z531,Z4170,Z531,Z531⟩,⟨(R u93 Z1492 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2305 45),Z6737,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3051⟩,⟨⟨Z894,(R Z4626 u103 103),Z894,Z894⟩,⟨Z1752,Z5469,Z1752,Z1752⟩,⟨(R u113 Z2508 113),Z7084,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1173 u24 24),(R (R Z4906 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1974 u104 104),Z6024,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2748,Z7516,Z2748,Z2748⟩⟩,⟨⟨Z320,(R (R (R Z4058 u12 12) u76 76) u84 84),Z320,Z320⟩,⟨Z1384,(R (R Z4990 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2183,Z6496,Z2183,Z2183⟩,⟨Z2916,Z7725,Z2916,Z2916⟩⟩,⟨⟨(R Z563 u76 76),(R Z4288 u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1508 29),Z5216,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6832,Z2329,Z2329⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z958,(R (R (R Z4737 u12 12) u72 72) u76 76),Z958,Z958⟩,⟨Z1811,Z5610,Z1811,Z1811⟩,⟨(R u49 Z2526 49),Z7125,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R Z4782 u72 72),Z1004,Z1004⟩,⟨Z1832,Z5757,Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z7275,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3859,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1254,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1254,Z1254⟩,⟨(R u40 Z2040 40),Z6154,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2781,Z7548,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4088 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,(R (R Z5012 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2229,Z6592,Z2229,Z2229⟩,⟨Z2991,Z7818,Z2991,Z2991⟩⟩,⟨⟨Z722,(R Z4440 u103 103),Z722,Z722⟩,⟨(R u93 Z1590 93),(R Z5362 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z6876,Z2382,Z2382⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,(R Z4824 u72 72),Z1102,Z1102⟩,⟨Z1864,Z5797,Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z7346,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1336,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1336,Z1336⟩,⟨(R u109 Z2110 109),Z6276,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,Z7599,Z2817,Z2817⟩⟩,⟨⟨Z502,(R (R Z4114 u12 12) u76 76),Z502,Z502⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R Z5030 u12 12) u76 76) u103 103),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2256 60),Z6682,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3037⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z4538 u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5385 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2424 109),Z6989,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,(R Z4866 u72 72),Z1139,Z1139⟩,⟨(R u40 Z1937 40),Z5980,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u49 Z2694 49),Z7490,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4026 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1357,(R (R Z4973 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2159,Z6396,Z2159,Z2159⟩,⟨(R u128 Z2868 128),Z7701,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4224 u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1496 93),(R (R Z5052 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z6793,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u60 Z3060 60)⟩,⟨⟨Z908,(R Z4644 u103 103),Z908,Z908⟩,⟨Z1760,(R Z5483 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2512 113),Z7089,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1179 88),(R (R Z4911 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u40 Z1981 40),Z6052,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2755,Z7520,Z2755,Z2755⟩⟩,⟨⟨Z325,(R (R Z4065 u12 12) u76 76),Z325,Z325⟩,⟨Z1391,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1391,Z1391⟩,⟨Z2187,Z6512,Z2187,Z2187⟩,⟨(R u113 Z2933 113),Z7734,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4308 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5273,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6836,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z979,(R (R (R Z4741 u12 12) u72 72) u76 76),Z979,Z979⟩,⟨Z1815,Z5645,Z1815,Z1815⟩,⟨(R u49 Z2530 49),Z7154,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R (R Z4789 u72 72) u84 84),Z1042,Z1042⟩,⟨(R u40 Z1836 40),(R Z5764 u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2589 49),Z7309,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3864,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1287 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2046 40),Z6178,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2786,Z7555,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4094 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),(R (R Z5016 u12 12) u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2236,Z6636,Z2236,Z2236⟩,⟨(R Z2995 u124 124),Z7824,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4466,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5371 u84 84) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),Z6918,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),(R Z4836 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1868,(R Z5824 u103 103),Z1868,Z1868⟩,⟨(R u60 Z2646 60),Z7353,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z267,Z3886,Z267,Z267⟩,⟨Z1343,(R (R Z4956 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z6362,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,Z7615,Z2831,Z2831⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4119 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1477 29),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2270,Z6696,Z2270,Z2270⟩,Z3043⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4553,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R (R Z5390 u84 84) u103 103),Z1712,Z1712⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7022,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3337⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨Z1160,(R Z4875 u72 72),Z1160,Z1160⟩,⟨Z1956,Z5996,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z7495,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,(R Z4044 u72 72),Z300,Z300⟩,⟨Z1362,(R (R Z4978 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2171,Z6416,Z2171,Z2171⟩,⟨(R u128 (R u88 Z2875 88) 128),Z7715,(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨Z555,Z4250,Z555,Z555⟩,⟨Z1500,(R Z5078 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6801,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z931 u84 84),Z4686,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,(R Z5537 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z7093,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3801,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1183 88),(R (R Z4916 u12 12) u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u40 Z1986 40),Z6080,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨Z2768,Z7526,Z2768,Z2768⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4071 u12 12) u76 76),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1395,(R (R Z4998 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨Z2946,Z7749,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4334,Z671,Z671⟩,⟨(R u93 Z1536 93),Z5296,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),Z6842,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4745 u12 12) u72 72) u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1820,Z5675,Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z7174,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R (R Z4794 u72 72) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5770,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z7314,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1304,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1304,Z1304⟩,⟨(R u40 Z2050 40),Z6196,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2797,Z7579,Z2797,Z2797⟩⟩,⟨⟨Z455,(R (R Z4098 u12 12) u76 76),Z455,Z455⟩,⟨Z1424,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1424,Z1424⟩,⟨Z2240,Z6656,Z2240,Z2240⟩,⟨(R u60 Z3000 60),Z7835,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4498,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5376 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2396 45),Z6950,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R (R Z4850 u72 72) u96 96),Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z5874,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2666,Z7364,Z2666,Z2666⟩⟩,⟨⟨Z281,(R Z3979 u72 72),Z281,Z281⟩,⟨Z1348,(R (R Z4961 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2145,Z6367,Z2145,Z2145⟩,⟨(R Z2837 u103 103),Z7625,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4146 u96 96),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6725,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z5411 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2493 49),Z7059,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1169 u24 24),(R Z4887 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,Z6008,Z1969,Z1969⟩,⟨Z2731,Z7499,Z2731,Z2731⟩⟩,⟨⟨Z309,(R (R Z4052 u12 12) u76 76),Z309,Z309⟩,⟨Z1378,(R (R Z4982 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2178,Z6432,Z2178,Z2178⟩,⟨(R u128 (R u88 Z2884 88) 128),Z7720,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4277 u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1504 29),(R Z5171 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z6812,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z941,(R (R (R Z4733 u12 12) u72 72) u76 76),Z941,Z941⟩,⟨Z1789,(R Z5601 u96 96),Z1789,Z1789⟩,⟨Z2522,Z7119,Z2522,Z2522⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1194,Z1194⟩,⟨(R u40 Z2032 40),Z6096,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2773,Z7532,Z2773,Z2773⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4077 u12 12) u76 76) u96 96),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1402,(R (R (R Z5003 u12 12) u76 76) u96 96),Z1402,Z1402⟩,⟨Z2217,Z6548,Z2217,Z2217⟩,⟨(R u60 Z2958 60),Z7760,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4350,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5325 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),Z6863,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3229⟩,⟨⟨Z988,(R (R (R Z4750 u12 12) u72 72) u76 76),Z988,Z988⟩,⟨(R u40 Z1824 40),Z5701,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2554 113),Z7206,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z998,(R Z4770 u72 72),Z998,Z998⟩,⟨(R u40 Z1829 40),(R Z5746 u96 96),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2575,Z7245,Z2575,Z2575⟩⟩,⟨⟨(R Z163 u12 12),Z3833,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R (R Z4926 u12 12) u76 76) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u40 Z2037 40),Z6136,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2778,Z7537,Z2778,Z2778⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4084 u12 12) u76 76),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1409,(R (R (R Z5008 u12 12) u76 76) u96 96),Z1409,Z1409⟩,⟨Z2223,Z6580,Z2223,Z2223⟩,⟨Z2979,Z7785,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z711 80),Z4414,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1567 29),(R Z5347 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z6871,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1091,(R Z4813 u72 72),Z1091,Z1091⟩,⟨Z1858,(R Z5792 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z7321,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1329,(R (R (R (R Z4944 u12 12) u76 76) u84 84) u103 103),Z1329,Z1329⟩,⟨Z2083,Z6228,Z2083,Z2083⟩,⟨Z2809,Z7585,Z2809,Z2809⟩⟩,⟨⟨Z491,(R (R Z4105 u12 12) u76 76),Z491,Z491⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z5027 u12 12) u76 76),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u60 Z2248 60),Z6676,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3011⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R Z4522 u96 96) u103 103),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5382 u84 84) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2412 109),Z6956,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1136 88),(R (R Z4860 u72 72) u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u40 Z1925 40),Z5974,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7386,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z292,(R (R Z4006 u72 72) u96 96),Z292,Z292⟩,⟨Z1354,(R (R Z4969 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2155,Z6386,Z2155,Z2155⟩,⟨(R u40 Z2846 40),Z7698,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z533 u12 12),Z4175,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z6742,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u60 Z3054 60)⟩,⟨⟨Z904,(R Z4628 u103 103),Z904,Z904⟩,⟨Z1755,Z5471,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z7085,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1175 88),(R (R Z4907 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1975,Z6036,Z1975,Z1975⟩,⟨Z2749,Z7517,Z2749,Z2749⟩⟩,⟨⟨Z321,(R (R Z4061 u12 12) u76 76),Z321,Z321⟩,⟨Z1385,(R (R (R Z4991 u12 12) u76 76) u96 96),Z1385,Z1385⟩,⟨Z2184,Z6500,Z2184,Z2184⟩,⟨(R u113 Z2921 113),Z7727,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z564,(R Z4299 u84 84),Z564,Z564⟩,⟨(R u29 Z1509 29),Z5240,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6833,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z959,(R (R (R Z4738 u12 12) u72 72) u76 76),Z959,Z959⟩,⟨(R Z1812 u103 103),Z5613,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2527 49),Z7138,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R (R Z4785 u72 72) u84 84),Z1005,Z1005⟩,⟨Z1833,Z5759,Z1833,Z1833⟩,⟨(R u49 Z2586 49),Z7278,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3860,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2041 40),Z6156,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2782,Z7552,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4090 u12 12) u76 76) u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1413,Z1413⟩,⟨Z2230,Z6596,Z2230,Z2230⟩,⟨Z2992,Z7819,Z2992,Z2992⟩⟩,⟨⟨Z724,Z4442,Z724,Z724⟩,⟨(R u93 Z1591 93),(R (R Z5363 u84 84) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),Z6887,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1112,(R (R Z4827 u72 72) u96 96),Z1112,Z1112⟩,⟨(R Z1865 u104 104),Z5806,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2626,Z7347,Z2626,Z2626⟩⟩,⟨⟨Z261,Z3883,Z261,Z261⟩,⟨Z1337,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z6350,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,Z7612,Z2820,Z2820⟩⟩,⟨⟨Z503,(R (R Z4115 u12 12) u76 76),Z503,Z503⟩,⟨(R u29 Z1468 29),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),Z6683,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3038⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4539 u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5386 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6990,Z2435,Z2435⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z4868 u72 72) u103 103),Z1140,Z1140⟩,⟨(R u40 Z1939 40),Z5986,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2705,Z7491,Z2705,Z2705⟩⟩,⟨⟨(R Z296 u72 72),(R Z4028 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1358,(R (R Z4974 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2164,Z6406,Z2164,Z2164⟩,⟨(R u88 Z2870 88),Z7702,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z550,Z4234,Z550,Z550⟩,⟨(R u93 Z1497 93),(R (R Z5053 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6795,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u60 Z3061 60)⟩,⟨⟨Z926,(R Z4646 u103 103),Z926,Z926⟩,⟨Z1761,(R Z5484 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2513 113),Z7090,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1180 88),(R (R Z4912 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u40 Z1982 40),Z6060,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2757,Z7522,Z2757,Z2757⟩⟩,⟨⟨Z340,(R (R Z4066 u12 12) u76 76),Z340,Z340⟩,⟨Z1392,(R (R Z4995 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2188,Z6516,Z2188,Z2188⟩,⟨(R u113 Z2934 113),Z7735,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4318,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z5275,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),Z6837,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩,⟨⟨Z980,(R (R (R Z4742 u12 12) u72 72) u76 76),Z980,Z980⟩,⟨(R Z1817 u103 103),(R Z5653 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),Z7156,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R (R Z4790 u72 72) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1837 40),(R Z5766 u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2590 49),Z7310,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3866,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1292 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2047 40),Z6180,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2787,Z7559,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4095 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,(R (R Z5017 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2237,Z6641,Z2237,Z2237⟩,⟨(R Z2996 u124 124),Z7825,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4484 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1595 93),(R Z5373 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2393 45),Z6946,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1122 88),(R Z4840 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1869 u104 104),(R Z5837 u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u60 Z2648 60),Z7355,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z268,(R (R Z3899 u12 12) u76 76),Z268,Z268⟩,⟨Z1344,(R (R Z4957 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6364,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2834 u103 103),Z7618,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4120 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2273,Z6704,Z2273,Z2273⟩,Z3044⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4557 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1733,(R (R Z5391 u84 84) u103 103),Z1733,Z1733⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7029,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,(R (R Z4877 u72 72) u103 103),Z1161,Z1161⟩,⟨Z1957,Z6002,Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z7496,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z302,(R Z4046 u72 72),Z302,Z302⟩,⟨Z1368,(R (R Z4979 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2175,Z6424,Z2175,Z2175⟩,⟨(R u128 Z2877 128),Z7716,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z556,(R Z4254 u84 84),Z556,Z556⟩,⟨(R u29 Z1501 29),(R Z5081 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z6803,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z932 u84 84),Z4702,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1786,(R Z5551 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2518 113),Z7096,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1184 88),(R (R Z4917 u12 12) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u40 Z1987 40),Z6084,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2769,Z7527,Z2769,Z2769⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4072 u12 12) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1396,(R (R Z5000 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2199,Z6528,Z2199,Z2199⟩,⟨(R u60 Z2947 60),Z7751,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z688,(R Z4338 u103 103),Z688,Z688⟩,⟨Z1553,(R (R Z5316 u84 84) u96 96),Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z6843,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4746 u12 12) u72 72) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1821,(R Z5682 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z7202,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R (R Z4797 u72 72) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5775,Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z7315,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1307,Z1307⟩,⟨(R u40 Z2051 40),Z6212,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2801,Z7581,Z2801,Z2801⟩⟩,⟨⟨Z459,(R (R Z4100 u12 12) u76 76),Z459,Z459⟩,⟨(R u60 Z1426 60),(R (R Z5022 u12 12) u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,Z6660,Z2241,Z2241⟩,⟨(R u60 Z3003 60),Z7840,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u80 Z759 80),Z4506,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5377 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2397 45),Z6952,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1132 88),(R (R (R Z4851 u72 72) u96 96) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1906 109),Z5956,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2675 u124 124),Z7367,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z282,(R Z3982 u72 72),Z282,Z282⟩,⟨Z1349,(R (R Z4962 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2146,Z6368,Z2146,Z2146⟩,⟨(R Z2838 u103 103),Z7690,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,⟨(R u93 Z1488 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6726,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4608,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R Z5459 u96 96),Z1749,Z1749⟩,⟨(R u49 Z2505 49),Z7061,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1170 u24 24),(R Z4896 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1971 u104 104),Z6012,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2734,Z7512,Z2734,Z2734⟩⟩,⟨⟨Z310,(R (R Z4054 u12 12) u76 76),Z310,Z310⟩,⟨Z1380,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1380,Z1380⟩,⟨Z2179,Z6436,Z2179,Z2179⟩,⟨Z2893,Z7721,Z2893,Z2893⟩⟩,⟨⟨(R Z560 u76 76),(R Z4278 u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1505 29),Z5192,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6813,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z943,(R (R (R Z4734 u12 12) u72 72) u76 76),Z943,Z943⟩,⟨Z1799,(R Z5603 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2523 49),Z7121,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨Z1200,(R (R Z4922 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u40 Z2033 40),Z6114,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2774,Z7533,Z2774,Z2774⟩⟩,⟨⟨Z354,(R (R (R Z4078 u12 12) u76 76) u96 96),Z354,Z354⟩,⟨Z1404,(R (R (R (R Z5004 u12 12) u76 76) u96 96) u103 103),Z1404,Z1404⟩,⟨Z2218,Z6552,Z2218,Z2218⟩,⟨(R u60 Z2959 60),Z7761,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4366,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5330 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z6864,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z991,(R (R Z4752 u72 72) u84 84),Z991,Z991⟩,⟨(R u40 Z1825 40),(R (R Z5709 u96 96) u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2555 113),Z7208,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28131 ok28131)
