import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s34949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 882802293517877262) (lf 57349)) (node (lf 15369412773) (lf 810733698323546128) (lf 1108015262517346412) (lf 15369412773)) (node (lf 47834058006599) (lf 1008905284254859310) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 1071947981182058534) (lf 7852564549) (lf 7852564549))) (node (node (lf 13355901063) (lf 3195253) (lf 1098975076034707476) (lf 13355901063)) (node (lf 103915728511141) (lf 136353132675088) (lf 9076870070726705397868) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 123157516763190) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 127553751547992) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96217938911367) (lf 123158389817372) (lf 8781541974282720559126) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 1008918477186629660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 136354475966548) (lf 64327403610181) (lf 64327403610181)) (node (lf 65428660084791) (lf 1062946278210371592) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100615985488007) (lf 123158390030390) (lf 1098975077242667046) (lf 100615985488007)) (node (lf 2056381) (lf 963857187447881758) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 698139315632504846) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 96766419206156) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3195205) (lf 882783598196326414) (lf 1597575)) (node (lf 11879637157) (lf 136350045290512) (lf 9076861034940148318264) (lf 11879637157)) (node (lf 57729259987013) (lf 138550142681134) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 16845766744) (lf 7986815079) (lf 7986815079))) (node (node (lf 1646729) (lf 89620801110032) (lf 8707908119275567382548) (lf 1646729)) (node (lf 25841409253391) (lf 16644833296) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 7896125307828606435400) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976937) (lf 1130537662727225452) (lf 7449976937) (lf 7449976937))) (node (node (lf 1543675923) (lf 918823944785068062) (lf 8560036937906308562980) (lf 1543675923)) (node (lf 1499191) (lf 136354475507740) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 129752774959212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421687) (lf 9002893888271801679880) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 221203) (lf 139651399090211) (lf 8560181054193896308774) (lf 221203)) (node (lf 4094074925) (lf 138555109392414) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1130538755930636302) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 8707754992490189996044) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 1071934784022446094) (lf 4630683653)) (node (lf 12416589961) (lf 136351119163408) (lf 8707908145663846449220) (lf 12416589961)) (node (lf 57729796874249) (lf 7896125296833490157620) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 1062950677531951160) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 10939383824) (lf 7674593214670058078230) (lf 24740957921293)) (node (lf 131403384971407) (lf 6715389547731715719196) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 139654889799752) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 792711608869699592) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645083369476) (lf 139651064250398) (lf 9076626836764408348708) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 7895990176750040891422) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 85221278679048) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905708437736) (lf 8781713103371979554824) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1302559) (lf 15033983054) (lf 891813893100847160) (lf 1302559)) (node (lf 4228243487) (lf 1116992774689177644) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 96767426347030) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522845) (lf 6051207674188580175886) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 6789140490831622602772) (lf 2617319431)) (node (lf 11611234443) (lf 963870381587218448) (lf 9076861042636729712710) (lf 11611234443)) (node (lf 1044949476249731208) (lf 138555109572660) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 108862053744710) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 734173611149213724) (lf 7231952421693516349462) (lf 918828891447050372)) (node (lf 12282405043) (lf 1008905283046899740) (lf 12282405043) (lf 12282405043)) (node (lf 14027423944) (lf 138555109769292) (lf 14027423944) (lf 14027423944)) (node (lf 139104933028069) (lf 7231862342004387381256) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 47832447049751) (lf 900827139937992756) (lf 9002947946860493013028) (lf 47832447049751)) (node (lf 16711622839) (lf 1116992773749653534) (lf 16711622839) (lf 16711622839)) (node (lf 761931) (lf 1130494775330652172) (lf 761931) (lf 761931)) (node (lf 1139548160517701820) (lf 6125057699778824273932) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 303139) (lf 138552827732054) (lf 108863463030854) (lf 303139)) (node (lf 46734412161093) (lf 136350985207852) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 137999715860516) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 7305649321597894688782) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 1044931880103510030) (lf 155655)) (node (lf 1368103) (lf 963856087935844368) (lf 8560172056890246201400) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1116992774823395374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 1130538757541249062) (lf 16443580645) (lf 16443580645))) (node (node (lf 40133315338247) (lf 3211639) (lf 7305793440084505690132) (lf 40133315338247)) (node (lf 130304812916909) (lf 15033024528) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114897932) (lf 1008923976489680950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413527748780) (lf 130852286480472) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95668115988618) (lf 138548934631452) (lf 9076734915458884042774) (lf 95668115988618)) (node (lf 134702322573461) (lf 963856087936253980) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 139654621462612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13798700558169410289718) (lf 7231952413996934955016) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10134659209) (lf 139650191876150) (lf 7674674288259443916838) (lf 10134659209)) (node (lf 2056383) (lf 139648580567070) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1130494775464869902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 1107982274752593932) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3342661) (lf 7674737325460087685134) (lf 1335443)) (node (lf 12416589991) (lf 819749693805658128) (lf 8707755023276515573828) (lf 12416589991)) (node (lf 44535120453641) (lf 1135024765519183918) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 138004548419692) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 95668450738192) (lf 6789140491931134230550) (lf 9597722763)) (node (lf 11142328842320922066958) (lf 17047683088) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898132676) (lf 963880277192065096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944145) (lf 1130538762238869612) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013707411) (lf 954852741804097566) (lf 891809494249029668) (lf 12013707411)) (node (lf 65424767508519) (lf 139654621003804) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232775721031) (lf 1130484879457419272) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310192311) (lf 8707754990291166740488) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269899) (lf 954875282128011340) (lf 936839987864404006) (lf 1269899)) (node (lf 12685058205) (lf 1008901985585709100) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 138000521658388) (lf 1826911) (lf 1826911)) (node (lf 3522835) (lf 8707908114877520871436) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 8781713106670514438158) (lf 11074084997)) (node (lf 828759099600830600) (lf 918833285130780688) (lf 8560226107782356140102) (lf 828759099600830600)) (node (lf 110514274869385) (lf 1144026467618357300) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1130538758749208632) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 117653516083216) (lf 8781397859094644441110) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 1116987276057215004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465358) (lf 138552155947084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 8707502788712033533960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147990677) (lf 900827139401121836) (lf 8560172045895129923620) (lf 12147990677)) (node (lf 9076653869361651925158) (lf 1144009973467299870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 1062934733338279944) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708339384) (lf 792711609138135052) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10551960965571011592206) (lf 16912072771) (lf 1062950678941237304) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 900814488709169196) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 1130511268676403222) (lf 827427) (lf 827427)) (node (lf 3473695) (lf 7231799294908138962958) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 738671708655091732) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 139650190983184) (lf 1098992666073038928) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 900819986267308086) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1062958374113345606) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 810737553593761820) (lf 7305793441184017317910) (lf 1171471)) (node (lf 16308953267) (lf 7896026204447548293148) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 136353669611598) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 792724803009429512) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10256777044239291965458) (lf 954862087988478004) (lf 1098968476817227812) (lf 10256777044239291965458)) (node (lf 16711622837) (lf 900806792127774750) (lf 16711622837) (lf 16711622837)) (node (lf 680011) (lf 138000521592844) (lf 680011) (lf 680011)) (node (lf 1148555360443678910) (lf 7305649320498383061004) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1368227) (lf 16913268899) (lf 1098987172541661254) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 1117009267363840044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1130504672680280102) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 9076536752677232869390) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 7231952417295469838350) (lf 1106053)) (node (lf 10847144912192639614982) (lf 139648445939728) (lf 891813887195267128) (lf 10847144912192639614982)) (node (lf 1035945575462789314) (lf 1135017068937674798) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 138001058758712) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205138888510980100) (lf 3342711) (lf 7674737328758622568468) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 963886874261880848) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 136354475720758) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 1062977065811017832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898509) (lf 774708756708950046) (lf 8707908120375079010326) (lf 44531361898509)) (node (lf 134702859460773) (lf 139648446349340) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 138555109851222) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775538359) (lf 8707691939896383438856) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12416376969) (lf 109956397858883) (lf 882796792335859750) (lf 12416376969)) (node (lf 1400987) (lf 1135023664933797918) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 882790748645785614) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 828739303156154380) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3293511) (lf 8781541969884674048014) (lf 872488965)) (node (lf 15637880999) (lf 123156845395984) (lf 936856480538820676) (lf 15637880999)) (node (lf 48933703852101) (lf 139653010538542) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 138005085290612) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 100060054863888) (lf 738672808166719510) (lf 13624270987)) (node (lf 131403519221931) (lf 7526983236581629083676) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854107422429315212) (lf 139651399139400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893009) (lf 792710509358055432) (lf 893009) (lf 893009))) (node (node (lf 14161436819) (lf 123158389833758) (lf 1062946280089419812) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 7527046288075924013086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 96767426232328) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957968232630) (lf 8560226073697495678984) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10478020865789331144716) (lf 138552156643404) (lf 9002947947960004640806) (lf 10478020865789331144716)) (node (lf 16980091037) (lf 7896017206044386557996) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 1130517865612050452) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 6051198666989325418510) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 6124994653782087483412) (lf 13221601413)) (node (lf 1044936280432230536) (lf 123157382332432) (lf 9076734941847163109446) (lf 1044936280432230536)) (node (lf 128107132035269) (lf 138550545334324) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 107762542116932) (lf 15638257865) (lf 15638257865))) (node (node (lf 112710479093899) (lf 16644333584) (lf 891809493309505558) (lf 112710479093899)) (node (lf 8781505959783715618958) (lf 7822203199355556839452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523155985) (lf 1135023668020805708) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724904574675183108148) (lf 792716006916276232) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14295670933) (lf 954857689941966892) (lf 8707755005684329529380) (lf 14295670933)) (node (lf 9076653868811560468630) (lf 1008905283181117470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1107970729612066824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 792714907673067532) (lf 2072827) (lf 2072827))) (node (node (lf 12819095695) (lf 17046290499) (lf 936856486444400708) (lf 12819095695)) (node (lf 565315) (lf 1135017068803457068) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1062934734277804054) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 8559964868217642598414) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 7674593213570546450452) (lf 9597689991)) (node (lf 59926403915789) (lf 963880277192015888) (lf 9003056057440805912656) (lf 59926403915789)) (node (lf 44535388921869) (lf 1135017069474545718) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639757) (lf 1130538759688732742) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603766799) (lf 918823944650850332) (lf 8707745990788493377558) (lf 25840603766799)) (node (lf 31339638579221) (lf 7527172387765978988572) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 138552827101262) (lf 16309199059) (lf 16309199059)) (node (lf 139104664330421) (lf 747672310840082440) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429642899) (lf 136351522775092) (lf 828759099599945766) (lf 14429642899)) (node (lf 516139) (lf 1135017067863932958) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 85221547114508) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 792724803277864972) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 29140078338053) (lf 17047486659) (lf 1062963873080770640) (lf 29140078338053)) (node (lf 125908377247941) (lf 1144031964639707180) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 7305658328797149446158) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 8560117990604973473806) (lf 1597573)) (node (lf 12282290311) (lf 86866653331472) (lf 936849883469054008) (lf 12282290311)) (node (lf 1035945575395639430) (lf 954858784151945262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 138001998282822) (lf 15369543845) (lf 15369543845))) (node (node (lf 1122439) (lf 3416479) (lf 9002902902068126203924) (lf 1122439)) (node (lf 8707709976289488486540) (lf 123159664312336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 139654621216822) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 1130538761970434152) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1225023080250851340) (lf 819744752982736926) (lf 7231871364596804927524) (lf 1225023080250851340)) (node (lf 9002857885867424759956) (lf 1008923974744850460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 17047683296) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775440087) (lf 882780299661443080) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 101165137297544) (lf 963880284506996808) (lf 9002893904764476096550) (lf 101165137297544)) (node (lf 1548349) (lf 1144031963700183070) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 85221681332238) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 882782498684698636) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 8781587005880947834894) (lf 1409392645)) (node (lf 15637815461) (lf 819750793317302288) (lf 1062957271447437380) (lf 15637815461)) (node (lf 48933166948361) (lf 1008916279773954100) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 891813891691561016) (lf 15638257831) (lf 15638257831))) (node (node (lf 42332338626571) (lf 109964249595920) (lf 9076536757075279380502) (lf 42332338626571)) (node (lf 105015240155279) (lf 1134993977985187868) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784527) (lf 1135024767264014408) (lf 52232238784527) (lf 52232238784527)) (node (lf 7986913395) (lf 7674476113383164837896) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190509587) (lf 138549068849182) (lf 7231952429390097743908) (lf 46731190509587)) (node (lf 135802102669479) (lf 1116987276191432734) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 882790748243132424) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 1071931485487562760) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312397) (lf 139651668533324) (lf 1107976775717814310) (lf 10537312397)) (node (lf 516143) (lf 7379517379178834346028) (lf 516143) (lf 516143)) (node (lf 14967038111) (lf 1130534358286712852) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 7231790287708884205582) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3342681) (lf 7674521155976508391444) (lf 7231862348606289805445)) (node (lf 3020251147) (lf 900819985864507408) (lf 1098987168514900038) (lf 3020251147)) (node (lf 1044949476249747652) (lf 1135024765921837108) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16712016073) (lf 1062957274601717828) (lf 16712016073) (lf 16712016073))) (node (node (lf 112711552835717) (lf 16913031184) (lf 1062946279149895702) (lf 112711552835717)) (node (lf 1466419) (lf 1144009973333082140) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 1144031966787190860) (lf 5436448785) (lf 5436448785)) (node (lf 136905641320629) (lf 8707538817509052563464) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237015) (lf 138550009159724) (lf 936838888352776228) (lf 1237015)) (node (lf 12416639157) (lf 819741998834958366) (lf 12416639157) (lf 12416639157)) (node (lf 189121973370964) (lf 1130484879725854732) (lf 189121973370964) (lf 189121973370964)) (node (lf 139104664527037) (lf 6051207673089068548108) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15100797085) (lf 138552693514324) (lf 1071964475265761348) (lf 15100797085)) (node (lf 1630403) (lf 1117004869317263404) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 96768030367780) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 6125057700878335901710) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 891809493175287828) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 139651399090192) (lf 1099008059235991640) (lf 11068532865973856010252)) (node (lf 51132727140365) (lf 1008918478931460150) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104127590573) (lf 1071971070926241872) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863667727) (lf 954852741669879836) (lf 7674737329858134196246) (lf 43433863667727)) (node (lf 64325255864341) (lf 1008916278163341340) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 17047486542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9150688575524852891828) (lf 891809492369981448) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282159239) (lf 100060793167926) (lf 96768164036646) (lf 12282159239)) (node (lf 1564861) (lf 1117004868377739294) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1062934733606715404) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 828759097855115276) (lf 3219847) (lf 3219847))) (node (node (lf 12148121765) (lf 17047716003) (lf 127555160834136) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 138555109507116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 137999850078246) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 8707610878401625505806) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 891809492772634638) (lf 155653)) (node (lf 99517413499013) (lf 819740897712504848) (lf 7305793459875714990136) (lf 99517413499013)) (node (lf 47833655336967) (lf 7379517380278345973806) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564517) (lf 1130534359494672422) (lf 7852564517) (lf 7852564517))) (node (node (lf 13356032135) (lf 3277173) (lf 7231952420594004721684) (lf 13356032135)) (node (lf 97318390243469) (lf 138552155930640) (lf 9076897092324469669996) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 136351656296502) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 138004279394392) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206178758790) (lf 136350381867036) (lf 936831191771381782) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 1117004868243521564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 138553499222100) (lf 48933972254741) (lf 48933972254741)) (node (lf 1684411689229664342) (lf 1071953477465128968) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 118209782210711) (lf 136351656992822) (lf 1107982276497424422) (lf 118209782210711)) (node (lf 1564851) (lf 123155906150430) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1130484879860072462) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 1044931879969292300) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3227973) (lf 8560172033800502018062) (lf 1204363)) (node (lf 12416508069) (lf 138549068546064) (lf 7674737355146901635140) (lf 12416508069)) (node (lf 40136939708425) (lf 139649654308910) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 127555161251944) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 86865915133968) (lf 9076861015148939018260) (lf 1138699)) (node (lf 34637770711055) (lf 16913268752) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629957) (lf 1117004871196311624) (lf 130306960629957) (lf 130306960629957)) (node (lf 909421) (lf 1108015258624950299) (lf 909421) (lf 909421))) (node (node (lf 5570207763) (lf 918821190502998046) (lf 9076545771971115532324) (lf 5570207763)) (node (lf 31339772796967) (lf 138553498763292) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 1130480481410842632) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805995245751) (lf 7674737322161552801800) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286299) (lf 139651400097864) (lf 8707755006783841157158) (lf 1286299)) (node (lf 4094074909) (lf 139654621020190) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 1130494775867523092) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 936825694213242892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 1107963581578280974) (lf 4630814725)) (node (lf 15637881009) (lf 138550142418960) (lf 9003074065242245660740) (lf 15637881009)) (node (lf 57730333745161) (lf 1008918478797242420) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1130533261190987832) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 5235040272) (lf 747680007421476886) (lf 42333143965709)) (node (lf 105015105872015) (lf 7379472334386467536924) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 963882476215320652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880275) (lf 6789041405042750504968) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925139) (lf 783720904101576748) (lf 7305793448880598712356) (lf 12147925139)) (node (lf 135802505322647) (lf 1008901984646184990) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 137997836812296) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121531563521933496) (lf 9003074032256896827400) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 34636696838159) (lf 16644333646) (lf 936849889374634040) (lf 34636696838159)) (node (lf 12819292335) (lf 1135007173198659628) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 138000521674774) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 6124994650483552600078) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 7231862348601457147924) (lf 4764803079)) (node (lf 15772000427) (lf 123157516566544) (lf 1044949469739286608) (lf 15772000427)) (node (lf 1663051) (lf 139654621200436) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 138001997561926) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828892453707914) (lf 711654507528044572) (lf 7674674279463350894614) (lf 918828892453707914)) (node (lf 12148170899) (lf 1116991674103791644) (lf 12148170899) (lf 12148170899)) (node (lf 15034097868) (lf 139654621397068) (lf 15034097868) (lf 15034097868)) (node (lf 139104933028053) (lf 7305649318299359805448) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832446984199) (lf 918833290969448500) (lf 9076734923155465437220) (lf 47832446984199)) (node (lf 16711622839) (lf 1135007172259135518) (lf 16711622839) (lf 16711622839)) (node (lf 1007709) (lf 96766418706444) (lf 1007709) (lf 1007709)) (node (lf 9335178535360133824700) (lf 792723703766220812) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 16644833443) (lf 1044943977013116998) (lf 319523)) (node (lf 97926090784102505085681668) (lf 138550008463404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 1062939682415673380) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 7674584203072756809742) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 1062946278613024782) (lf 286727)) (node (lf 10846928735012479320070) (lf 123155771523088) (lf 8707746009480191049784) (lf 10846928735012479320070)) (node (lf 98531217821732469624815622) (lf 7822320302841473335342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 101166881374235) (lf 15638241477) (lf 15638241477))) (node (node (lf 40133315338245) (lf 3252619) (lf 882786896731209748) (lf 40133315338245)) (node (lf 130304007577741) (lf 16643637264) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 1117010367546572854) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 138004682096728) (lf 1957999) (lf 1957999))) (node (node (lf 95668115988614) (lf 138551552606236) (lf 1044917583902081046) (lf 95668115988614)) (node (lf 101716973625493) (lf 123155771932700) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 139654889898068) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684411688424226870) (lf 7305739390291907379208) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 12416376981) (lf 139651064447030) (lf 828753596807315494) (lf 12416376981)) (node (lf 1466539) (lf 7896161313535881281566) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 96767426281486) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 7231952416195958210572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3162439) (lf 891790797451083790) (lf 1597587)) (node (lf 11879637129) (lf 900814488306286608) (lf 8781541999571487998020) (lf 11879637129)) (node (lf 57730333745223) (lf 1144031964773924910) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 130853696135278) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 95662008287248) (lf 7231862349700968775702) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 17047715856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8117504253868195217548) (lf 123158724722760) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909393) (lf 1108016360619688046) (lf 909393) (lf 909393))) (node (node (lf 14161191059) (lf 954849988058832926) (lf 936845490522816548) (lf 14161191059)) (node (lf 65424767508503) (lf 139654889439260) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 1130485978969063432) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805189939383) (lf 8781541966586139164680) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1286173) (lf 123158994116684) (lf 8560226090190170095654) (lf 1286173)) (node (lf 16980091061) (lf 6715425585324827770924) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 828743703551475732) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 8781695091172493295628) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 9076861011850404134926) (lf 13221568645)) (node (lf 1044936280432230564) (lf 98961281417232) (lf 8707800060372300988486) (lf 1044936280432230564)) (node (lf 128107132035271) (lf 963869282075787316) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760200) (lf 891820488761327684) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 81000833945388945089052676) (lf 15033720848) (lf 9002758787979561713686) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 1135001674566696988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929432590) (lf 139651667574860) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 792714907404632072) (lf 2007157) (lf 2007157))) (node (node (lf 14295474325) (lf 918828892922937388) (lf 7674737337554715590692) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 7379508364282998194206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 1130533257969762312) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905574121656) (lf 6789041407241773760524) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10551960982613777399830) (lf 16913031246) (lf 1098979475960266808) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 7822320301741961707564) (lf 17114325167) (lf 17114325167)) (node (lf 876647) (lf 1130512368188047382) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 7305586271203111387150) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 792724803814735892) (lf 2617434119)) (node (lf 1417261) (lf 918844280247222288) (lf 1107999865461997648) (lf 1417261)) (node (lf 13758980235) (lf 7896107283534492270646) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1130533262130511942) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204107) (lf 819744752848519196) (lf 7674728322658879438870) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 1008906382558543900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 139652204494926) (lf 5839167571) (lf 5839167571)) (node (lf 136905641074869) (lf 6789149491433807593480) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10256777044238822162438) (lf 963869287243235380) (lf 1107975676206186532) (lf 10256777044238822162438)) (node (lf 2039993) (lf 7822320294045380313118) (lf 2039993) (lf 2039993)) (node (lf 104576584825608356753915930) (lf 882790748511567884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555360443547838) (lf 7674584201973245181964) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1400995) (lf 16913268803) (lf 1107994371796418630) (lf 1400995)) (node (lf 117111747322053) (lf 1144030865128063020) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 882796796832153638) (lf 1990851) (lf 1990851)) (node (lf 3506477) (lf 792724803412082702) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7305739393590442262542) (lf 1138821)) (node (lf 12282355879) (lf 774706000279355408) (lf 8560181064089500958776) (lf 12282355879)) (node (lf 963880284776317062) (lf 1144024268192415790) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 107763951951940) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188989884648439812) (lf 3449251) (lf 891794095985967124) (lf 1188989884648439812)) (node (lf 6936768500368374268044) (lf 136353669611536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 138553498976310) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452463) (lf 1130533264412213352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898505) (lf 783713201077731358) (lf 9076861016248450646038) (lf 44531361898505)) (node (lf 134702322458773) (lf 1008922875233206300) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 139654621478998) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672231) (lf 9002839845076273135624) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1220745) (lf 109964249645128) (lf 8560172046994641551398) (lf 1220745)) (node (lf 2056363) (lf 1144030864188538910) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1130511268139532302) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 9002839847275296391180) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 9076689875064563744782) (lf 1409359877)) (node (lf 15637733513) (lf 136350984929296) (lf 8560226106682844512324) (lf 15637733513)) (node (lf 57729796874309) (lf 139654889586734) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 135251742646390) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 109955994902544) (lf 8560027923010472411158) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 7822131141761518780444) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 7896161336625625464904) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 860241) (lf 6789032397843495747592) (lf 860241) (lf 860241))) (node (node (lf 7748434236364146507923) (lf 136350381883422) (lf 1071953479344177188) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 7822194193255813709854) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 96766151057416) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9150697582724241866934) (lf 8707800026287440527368) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164998020038606868) (lf 138552155930691) (lf 1044926379995103270) (lf 10478164998020038606868)) (node (lf 1135011022027194524) (lf 1008905284120641580) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 17114603743) (lf 137998642118676) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 6124985643284297842702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3211609) (lf 792716007721582612) (lf 11074183301)) (node (lf 1044936280432214152) (lf 136351521865744) (lf 1044943972181147718) (lf 1044936280432214152)) (node (lf 114912455598217) (lf 139650056962100) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 138001863344196) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835723) (lf 16643547152) (lf 936845489583292438) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 7895990175650529263644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465225) (lf 1144030867275546700) (lf 5436465225) (lf 5436465225)) (node (lf 1675403389523623988) (lf 7231799291609604079624) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 117108525670533) (lf 123156846370860) (lf 8781541981979301953572) (lf 117108525670533)) (node (lf 1515577) (lf 1116991674238009374) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 1130538755527983112) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089211) (lf 6789068428839538032652) (lf 2089211) (lf 2089211))) (node (node (lf 14966579343) (lf 17047248974) (lf 107763951403076) (lf 14966579343)) (node (lf 581699) (lf 1144024268058198060) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1130534358420930582) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 8707538820807587446798) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 8560036929110215540756) (lf 10134560903)) (node (lf 11068316684945203691532) (lf 123158724673552) (lf 9076861048134287851600) (lf 11068316684945203691532)) (node (lf 42336231399437) (lf 1144024268729286710) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 1130531063778312272) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43432789811215) (lf 918841536836894748) (lf 8781532967083465801750) (lf 43432789811215)) (node (lf 29140480991253) (lf 900805692616146972) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 139652338729038) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040563618513108) (lf 8707610875103090622472) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671546503) (lf 138550546030644) (lf 882802295128490022) (lf 10671546503)) (node (lf 417835) (lf 1144024267118673950) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 137998105247756) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 7231871351402665394188) (lf 3162371) (lf 3162371))) (node (node (lf 10773132750418740527108) (lf 16913465507) (lf 1071971072335528016) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 136354475638828) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 936839992360697894) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 7674593210272011567118) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 9002839848374808018958) (lf 1138823)) (node (lf 15503646887) (lf 954849988058529808) (lf 1044936275599753272) (lf 15503646887)) (node (lf 1646665) (lf 963865983540903982) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 114361021718608) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13490004103) (lf 3383707) (lf 936830092259754004) (lf 13490004103)) (node (lf 8707709974640019669132) (lf 136353803845648) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 139654889652278) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663150) (lf 1071986464089030764) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1225023080250851336) (lf 819741998096760862) (lf 7305658340891777351716) (lf 1225023080250851336)) (node (lf 9002839869819446395028) (lf 1117010365801742364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990909030104334484) (lf 17047716064) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775440055) (lf 8560172030501967134728) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269787) (lf 136352864206915) (lf 9076680881059448520742) (lf 1269787)) (node (lf 499765) (lf 136354475524126) (lf 499765) (lf 499765)) (node (lf 14832804045) (lf 1044920335231418382) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 8707745985290935238668) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 9076734911060837531662) (lf 2483134469)) (node (lf 12416491657) (lf 954858784151683088) (lf 1071964470836396100) (lf 12416491657)) (node (lf 57729259970569) (lf 1135017069340327988) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1130512370469748792) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217674763) (lf 112161125400592) (lf 792724803948953622) (lf 42334217674763)) (node (lf 131403519221903) (lf 1144001177239928860) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806735) (lf 136354475868232) (lf 61028331806735) (lf 61028331806735)) (node (lf 111830139851395719213236274) (lf 630578720528236552) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 29139004465157) (lf 138551552622622) (lf 7305739405685070168100) (lf 29139004465157)) (node (lf 135802102669463) (lf 1144008873955655710) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1130511267736879112) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554745) (lf 1098953083654438920) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386137229) (lf 116559171977294) (lf 8707908129171172032550) (lf 103914386137229)) (node (lf 516127) (lf 819749695416352812) (lf 516127) (lf 516127)) (node (lf 17114587295) (lf 1130538756333289492) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 7305577264003856629774) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3359067) (lf 8559964871516177481748) (lf 1105927)) (node (lf 7181017131) (lf 918834384642424848) (lf 8707908146763358076998) (lf 7181017131)) (node (lf 936859236700815496) (lf 136354475704372) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1117020816129425608) (lf 1130533261996294212) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552966797) (lf 17046986768) (lf 1071953478404653078) (lf 112711552966797)) (node (lf 3691421747) (lf 7379508363183486566428) (lf 3691421747) (lf 3691421747)) (node (lf 5436416017) (lf 136354475901004) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 9002686722688942260232) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650327059) (lf 95662746656814) (lf 8560226089090658467876) (lf 30238650327059)) (node (lf 12416639157) (lf 7822239229252087496734) (lf 12416639157) (lf 12416639157)) (node (lf 1549287205854937160) (lf 698140415009931276) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1139548161054703836) (lf 792716007184711692) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1843359) (lf 138552693776468) (lf 1098986073030033476) (lf 1843359)) (node (lf 1663171) (lf 1144026467081486380) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 138000521789476) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 792723703900438542) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 936845489449074708) (lf 11208351879)) (node (lf 97318390292621) (lf 112155421147152) (lf 1108015258624950360) (lf 97318390292621)) (node (lf 59928820162573) (lf 1117004869988352054) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 1098992668690514000) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81604190059559036492267526) (lf 123155771580444) (lf 891795195497594902) (lf 81604190059559036492267526)) (node (lf 33538661720085) (lf 1117002669220233244) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 16913465422) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 936845488643768328) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642887) (lf 954863187500105782) (lf 1044931881714122790) (lf 14429642887)) (node (lf 1548467) (lf 1135019266887221278) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1130533258238197772) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 882802293383659532) (lf 3227907) (lf 3227907))) (node (node (lf 11611185285) (lf 17047715907) (lf 129754184122456) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 139654621134892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 1130531060959739942) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 8781397854696597929998) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 936845489046421518) (lf 548869)) (node (lf 125906229502117) (lf 900805692213133328) (lf 7674728341350577111096) (lf 125906229502117)) (node (lf 98531217821735768226848834) (lf 7896026214343152943150) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 1130537658029604902) (lf 6778560549) (lf 6778560549))) (node (node (lf 7305658333200028598407) (lf 3309941) (lf 7305739396888977145876) (lf 7305658333200028598407)) (node (lf 130304007577765) (lf 139651667558416) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 138550679552054) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930401964) (lf 129752774836312) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 86871016292486) (lf 136349911375900) (lf 8560226081394077073430) (lf 86871016292486)) (node (lf 99517816152213) (lf 1135019266753003548) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610133) (lf 139653010849876) (lf 64327403610133) (lf 64327403610133)) (node (lf 1684411689229664310) (lf 1098975075229401096) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 7896026205551422750854) (lf 136351656206390) (lf 7231952430489609371686) (lf 7896026205551422750854)) (node (lf 1564843) (lf 136350045683742) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 698140415144149006) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 1062946278478807052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3260741) (lf 8781532962685419290638) (lf 1335435)) (node (lf 11208532105) (lf 139648580173840) (lf 891820484265033796) (lf 11208532105)) (node (lf 48933703852103) (lf 1008922876441165870) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 138004279984232) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 94568939094032) (lf 6125057705276382412822) (lf 1006739467)) (node (lf 61026049777679) (lf 17047486480) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 1135019269705793608) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976913) (lf 1108015261108060268) (lf 7449976913) (lf 7449976913))) (node (node (lf 82814444134824463330082835) (lf 89620801503262) (lf 828759099465728036) (lf 82814444134824463330082835)) (node (lf 34638441930791) (lf 139653010391068) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 698136016694919176) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 891787498916200456) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302683) (lf 112161125417036) (lf 8781541983078813581350) (lf 1302683)) (node (lf 4094009373) (lf 139654889455646) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 96767426330644) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 8560226075896518934540) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 8707908115977032499214) (lf 9463472261)) (node (lf 15637815433) (lf 139649654046736) (lf 9076861041537218084932) (lf 15637815433)) (node (lf 114912455614661) (lf 1117004869854134324) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 1130534360702631992) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 116559171977232) (lf 8560036930209727168534) (lf 42334217707533)) (node (lf 131403384938639) (lf 7895981168451274506268) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 123158993158220) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 7305550239107557474312) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408787) (lf 810742501865848876) (lf 7674728330355460833316) (lf 14295408787)) (node (lf 135801968320663) (lf 1116988375703076894) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1044920334828765192) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708437688) (lf 9076861008551869251592) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 52228882882575) (lf 16643637315) (lf 101166881636408) (lf 52228882882575)) (node (lf 12819292319) (lf 1144014372453400620) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 1130504671606538262) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 792716007318929422) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 7305649324896429572116) (lf 1543626759)) (node (lf 11745452171) (lf 136351656099856) (lf 1062963868517204048) (lf 11745452171)) (node (lf 5302231115) (lf 139654889635892) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1044943975603830854) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046286980775231620) (lf 774708756574732316) (lf 828744800714293270) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 1144013271868014620) (lf 16308936883) (lf 16308936883)) (node (lf 15034097864) (lf 139654889832524) (lf 15034097864) (lf 15034097864)) (node (lf 139104933028021) (lf 7674584199774221926408) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10256632915856606773254) (lf 98966985883700) (lf 1044925280483475492) (lf 10256632915856606773254)) (node (lf 1515701) (lf 1144014371513876510) (lf 1515701) (lf 1515701)) (node (lf 778315) (lf 96767426265100) (lf 778315) (lf 778315)) (node (lf 140204310388927) (lf 6789140486433576091660) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 352291) (lf 16644833475) (lf 1062958375522631750) (lf 352291)) (node (lf 97926681079912863791333380) (lf 139649520091180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 96768164585510) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 738668410120208398) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 1071953477867782158) (lf 548871)) (node (lf 10847144912193109418018) (lf 136349911056400) (lf 9002893914660080746552) (lf 10847144912193109418018)) (node (lf 98531217821735768159698950) (lf 7896107279136445759534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241445) (lf 101166882185272) (lf 15638241445) (lf 15638241445))) (node (node (lf 1188959098322862084) (lf 3277175) (lf 8560172037099036901396) (lf 1188959098322862084)) (node (lf 103915460010125) (lf 16912072720) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 1135024766056054838) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449731119) (lf 135250333057112) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206178758790) (lf 139648916750364) (lf 1062931982679998486) (lf 783713206178758790)) (node (lf 134702591025317) (lf 136349911466012) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 138553499238486) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204444672243) (lf 7674674271766769500168) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1237129) (lf 918844280247222307) (lf 7305793449980110340134) (lf 1237129)) (node (lf 1466523) (lf 1008922875367424030) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 138000521609230) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 7305739392490930634764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 8560181040999756775438) (lf 7158066364012550996100)) (node (lf 15637815463) (lf 94563234840592) (lf 9002902928456405270596) (lf 15637815463)) (node (lf 48933166964745) (lf 136354475655214) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 138004682637422) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 98966985670672) (lf 7305649325995941199894) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 6346391615862070296604) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707800064226900869260) (lf 136352864256072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893033) (lf 1130538762373087342) (lf 893033) (lf 893033))) (node (node (lf 12013723795) (lf 963859941058854942) (lf 96768029818916) (lf 12013723795)) (node (lf 30239992635415) (lf 6715389548831227346974) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 1130494775062216712) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372063017957968363734) (lf 9002902895471056437256) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 33537050976269) (lf 136353133387852) (lf 8707800042780114944038) (lf 33537050976269)) (node (lf 12684992669) (lf 7379508371979579588652) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 1130504671472320532) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 8781713105571002810380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3473751) (lf 9076870019049658892302) (lf 10000375941)) (node (lf 1044931881714614408) (lf 954862082686615568) (lf 8781587036667273412678) (lf 1044931881714614408)) (node (lf 114912455614601) (lf 123157382545460) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 1130512371275055172) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 15032934416) (lf 828759098526203926) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 1144008873821437980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1008922878454431820) (lf 1712209) (lf 1712209)) (node (lf 1675403390463279188) (lf 8707529810309797806088) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12147925125) (lf 918841537910636588) (lf 891802892078989348) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 7822230222052832739358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 1130534357481406472) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 7674485122781442850828) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399822) (lf 17046290467) (lf 1107986675215024184) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 7896107278036934131756) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 137998776336406) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 7674521152677973508110) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 7231871355800711905300) (lf 4764917767)) (node (lf 24741897609229) (lf 109956397858832) (lf 8707908152260916215888) (lf 24741897609229)) (node (lf 1053954476615417994) (lf 1008916279908171830) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315497005) (lf 1130534361642156102) (lf 7315497005) (lf 7315497005))) (node (node (lf 17043571204103) (lf 900809546141335580) (lf 882787996242837526) (lf 17043571204103)) (node (lf 1482805) (lf 1116992773615435804) (lf 1482805) (lf 1482805)) (node (lf 7718232147) (lf 123159664312398) (lf 7718232147) (lf 7718232147)) (node (lf 139104664461525) (lf 7231871349203642138632) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256777044239291965446) (lf 123157383241780) (lf 9076843009546522525732) (lf 10256777044239291965446)) (node (lf 516157) (lf 7896107270340352737310) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 891797947766325260) (lf 1827037) (lf 1827037)) (node (lf 1148555359906676926) (lf 738667310608580620) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1466531) (lf 16913268931) (lf 114361021169744) (lf 1466531)) (node (lf 112713432342661) (lf 1117010366875484204) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 1130511269750145062) (lf 1990819) (lf 1990819)) (node (lf 3522861) (lf 6789149494732342476814) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 7674674275065304383502) (lf 1204357)) (node (lf 11745419399) (lf 900806791724777488) (lf 8707755016679445807160) (lf 11745419399)) (node (lf 1035937878814244998) (lf 1008918478394589230) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 138001864065092) (lf 16443547845) (lf 16443547845))) (node (node (lf 1188989885118226438) (lf 3187075) (lf 8560181044298291658772) (lf 1188989885118226438)) (node (lf 8707709976289488486564) (lf 138552692867088) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 139653010604086) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017663206) (lf 1130534363923857512) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 44531361882121) (lf 810737553727979550) (lf 792724804888477732) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 1117009266290098204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 139654889914454) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204444672215) (lf 7305793433487435923464) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1515669) (lf 954873077803057187) (lf 8707745999584586399782) (lf 1515669)) (node (lf 2056347) (lf 1117010365935960094) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 891797947900542990) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 936826793724870670) (lf 2483101701)) (node (lf 12416589989) (lf 138550008184848) (lf 8707800059272789360708) (lf 12416589989)) (node (lf 44535120437257) (lf 7527172400960118521908) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 138005219508342) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 109962102112272) (lf 8707601875600417259542) (lf 1155085)) (node (lf 97318524477583) (lf 7895918118056491204636) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028331806791) (lf 1135023667752370248) (lf 61028331806791) (lf 61028331806791)) (node (lf 1657385143260479568) (lf 7231754255613330292744) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1220629) (lf 136350045593630) (lf 1098975077108449316) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 7895981169550786134046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 138000521560072) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372063017957162926262) (lf 1044909887320686600) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10478164998020038606860) (lf 138552156905548) (lf 1062940778773020710) (lf 10478164998020038606860)) (node (lf 1564735) (lf 1116991675177533484) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1130531059751780372) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 792714907807285262) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 7231799298206673846292) (lf 13221666949)) (node (lf 1400875) (lf 138550545121296) (lf 1062958370959065158) (lf 1400875)) (node (lf 128106595131529) (lf 1008922876843819060) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016101) (lf 1044942876092203076) (lf 16712016101) (lf 16712016101))) (node (node (lf 95118293049477) (lf 16912769040) (lf 96767090294806) (lf 95118293049477)) (node (lf 11879702701) (lf 1008901984511967260) (lf 11879702701) (lf 11879702701)) (node (lf 44535523123217) (lf 1117010369022967884) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104933028083) (lf 7305586267904576503816) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117110136348821) (lf 123158389948460) (lf 9002902910864219226148) (lf 117110136348821)) (node (lf 3825655861) (lf 1144013272002232350) (lf 3825655861) (lf 3825655861)) (node (lf 1549287205854937160) (lf 698136016963354636) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2056435) (lf 7674512144379207122956) (lf 2056435) (lf 2056435))) (node (node (lf 8191210140077751713934) (lf 123159530987604) (lf 1044942877501489220) (lf 8191210140077751713934)) (node (lf 614467) (lf 7822338316140471222316) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1130537656955863062) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 8781325797102559870990) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 828759098391986196) (lf 11208302727)) (node (lf 11068532857727317475340) (lf 136352864206864) (lf 1062977062656868440) (lf 11068532857727317475340)) (node (lf 59928820162629) (lf 918834384776822838) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 1062963871671484496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863553039) (lf 89620667285532) (lf 9002893895968383074326) (lf 43433863553039)) (node (lf 31339638464533) (lf 7822320292945868685340) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 16644833358) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040563618513076) (lf 9002758780282980319240) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282224791) (lf 139650057658420) (lf 891809494383247398) (lf 12282224791)) (node (lf 1007659) (lf 7822338308443889827870) (lf 1007659) (lf 1007659)) (node (lf 1810587) (lf 1044920335097200652) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 7674593209172499939340) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923200854310916) (lf 17047683235) (lf 1098992670099800144) (lf 10773348923200854310916)) (node (lf 8412670172896167502018) (lf 138553498894380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 1130517866820010022) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 747675609374965774) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 9076626824669780443150) (lf 1204359)) (node (lf 15503515783) (lf 963857187447488528) (lf 1062950674377670712) (lf 15503515783)) (node (lf 44535120453701) (lf 123156979892270) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 138002669371472) (lf 1892455) (lf 1892455))) (node (node (lf 1122437) (lf 89620666875920) (lf 1044916484390453268) (lf 1122437)) (node (lf 8707709976289488437388) (lf 138552827101200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960662733) (lf 918844280381472840) (lf 130306960662733) (lf 130306960662733)) (node (lf 139654017630382) (lf 1130534364192292972) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1225023080250834952) (lf 900809546275553310) (lf 7674593222366639472676) (lf 1225023080250834952)) (node (lf 9002857884217955877012) (lf 1135024764311224348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 17047716088) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775308983) (lf 8707745983091911983112) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 237595) (lf 138551888207944) (lf 7674737338654227218470) (lf 237595)) (node (lf 499757) (lf 138553498779678) (lf 499757) (lf 499757)) (node (lf 16980353237) (lf 1130531059349127182) (lf 16980353237) (lf 16980353237)) (node (lf 3162383) (lf 7674737324360576057356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3539277) (lf 1044913185855569934) (lf 4630618117)) (node (lf 15637880997) (lf 963865983540641808) (lf 1098986069003272260) (lf 15637880997)) (node (lf 57730333810761) (lf 1144024268595068980) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 138001058037816) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559941) (lf 112155286855696) (lf 7231871356900223533078) (lf 15944059559941)) (node (lf 96218744414351) (lf 6420241642551826022428) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556295) (lf 139653010751560) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 5534662808028219293704) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 139648916766750) (lf 7674674287159932289060) (lf 46732801187861)) (node (lf 135801968418983) (lf 7379481342685233922078) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 891797947497889800) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456441) (lf 8707908112678497615880) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572181645) (lf 117653516173379) (lf 9076861025044543668262) (lf 121506572181645)) (node (lf 4228309039) (lf 7896026213243641315372) (lf 4228309039) (lf 4228309039)) (node (lf 15101321425) (lf 747682760361295894) (lf 15101321425) (lf 15101321425)) (node (lf 3473693) (lf 7674512145478718750734) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 6125057704176870785044) (lf 1006706695)) (node (lf 3154468875) (lf 100060793061392) (lf 8781695123058330501190) (lf 3154468875)) (node (lf 1044945627757707400) (lf 138553498959924) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 1130534361507938372) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 17046200336) (lf 1098975076168925206) (lf 774704907278172292)) (node (lf 3557187603) (lf 7527082315773431414812) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 138553499156556) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576181) (lf 6125057697579801018376) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371475) (lf 136351120121902) (lf 8707800041680603316260) (lf 47830836371475)) (node (lf 136901614297269) (lf 7896026205547059920926) (lf 136901614297269) (lf 136901614297269)) (node (lf 189121973370952) (lf 738675560435449868) (lf 189121973370952) (lf 189121973370952)) (node (lf 1139548161054703804) (lf 7231799293808627335180) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1843357) (lf 139652205142100) (lf 1107993272284790852) (lf 1843357)) (node (lf 1728707) (lf 963864884029276204) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 936838892849070116) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 6789140487533087719438) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 96766956077076) (lf 13355835527)) (node (lf 130304007577771) (lf 963882476215304208) (lf 9003074085033454960744) (lf 130304007577771)) (node (lf 59929625468997) (lf 1135019268497834038) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127393965) (lf 1130537660848177232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81605370651179753903570950) (lf 123156242333724) (lf 8560181045397803286550) (lf 81605370651179753903570950)) (node (lf 64324987297813) (lf 1135017067729715228) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369477) (lf 17047683150) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298276040562678857908) (lf 96766150770696) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429905047) (lf 963877534855512118) (lf 1062946280223637542) (lf 14429905047)) (node (lf 1548459) (lf 1144026466141962270) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1130537656284774412) (lf 1826971) (lf 1826971)) (node (lf 3252619) (lf 891809492638416908) (lf 3252619) (lf 3252619))) (node (node (lf 15369347237) (lf 17047716035) (lf 134152230699096) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 139654889570348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 1062940781927301158) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 9076545759876487626766) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 96766553423886) (lf 90119)) (node (lf 8412526040113556504708) (lf 85767141687312) (lf 882806687940509752) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 1008906383766503470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709733) (lf 1107976778201088038) (lf 15906709733) (lf 15906709733))) (node (node (lf 1122313) (lf 3162487) (lf 828743701202665492) (lf 1122313)) (node (lf 103915728511117) (lf 117653516173328) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 139650191179830) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 138004547862616) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95667109314694) (lf 138549405122588) (lf 8781587010278994346006) (lf 95667109314694)) (node (lf 134702322573477) (lf 1144026466007744540) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 138555109834836) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684411689229533238) (lf 1107982274484158472) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 1237141) (lf 138550680248374) (lf 7305739406784581795878) (lf 1237141)) (node (lf 1564827) (lf 138549068939294) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 747682759824424974) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 1071953477733564428) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3293509) (lf 9076680867865308987406) (lf 1597579)) (node (lf 15637733541) (lf 810742494416699408) (lf 8560181070686570725444) (lf 15637733541)) (node (lf 57729796874311) (lf 1117010367009701934) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 129754184507500) (lf 7986864231) (lf 7986864231))) (node (node (lf 2885804043) (lf 94562496643088) (lf 792723704437309462) (lf 2885804043)) (node (lf 11142112669538808283150) (lf 16913465360) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 1144026468960534600) (lf 130305886822541) (lf 130305886822541)) (node (lf 909417) (lf 1108015258960576620) (lf 909417) (lf 909417))) (node (node (lf 10134659219) (lf 86866653634590) (lf 882802294994272292) (lf 10134659219)) (node (lf 31339772698647) (lf 138555109376028) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 1130481580922486792) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310323383) (lf 8560181037701221892104) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269907) (lf 112155421147203) (lf 9002902911963730853926) (lf 1269907)) (node (lf 12685058221) (lf 7822203208151649861676) (lf 12685058221) (lf 12685058221)) (node (lf 9298167940976408625308) (lf 96766956363796) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3424531) (lf 1062926485121859596) (lf 3424531) (lf 3424531)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 8781695092272004923406) (lf 10000343173)) (node (lf 15637880969) (lf 900818886352863248) (lf 936857580050448454) (lf 15637880969)) (node (lf 128106595147973) (lf 1135019268363616308) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1130537659237564472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 117658683621392) (lf 8707610882799672016918) (lf 42334217805837)) (node (lf 131404458745999) (lf 1008900885000323100) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364581849158054887438) (lf 136353132691532) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16309182643) (lf 639585919782993928) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626131) (lf 900814494413422636) (lf 882795692824231972) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 1135002774212558878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 1130531058946473992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 6051171644292049518604) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551816850382935736334) (lf 16912769102) (lf 1044936280431722552) (lf 10551816850382935736334)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 882790749182656534) (lf 827459) (lf 827459)) (node (lf 3440927) (lf 6789077437138304417806) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 7674584206371291693076) (lf 2617368583)) (node (lf 15772016811) (lf 138550679355408) (lf 1071971067906162768) (lf 15772016811)) (node (lf 99740291179273090748661770) (lf 7527172402059630149686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 1130531063107223622) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453707908) (lf 783715955829489692) (lf 8560117995003019984918) (lf 918828892453707908)) (node (lf 12282388627) (lf 7379517370382741323804) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 963886874261880910) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641205973) (lf 8707601867903835865096) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10256777031044682629126) (lf 98961281540148) (lf 1062939679261392932) (lf 10256777031044682629126)) (node (lf 16711622837) (lf 7527172388865490616350) (lf 16711622837) (lf 16711622837)) (node (lf 1007711) (lf 96766419492876) (lf 1007711) (lf 1007711)) (node (lf 1148555360443678942) (lf 7231862344203410636812) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1351843) (lf 16913268771) (lf 1071965574777389126) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 1008922876306948140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 138000521805862) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 8560027918612425900046) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 1107982274886811662) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 138548934311952) (lf 7674737348549831868472) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 1008916279371300910) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 101166881923128) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205138888510980100) (lf 3309943) (lf 9002893894868871446548) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 17046290448) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 1144031965310795830) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076637231) (lf 138005219033176) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 9346855575561) (lf 139651064234012) (lf 1098960780235833366) (lf 9346855575561)) (node (lf 134702591025301) (lf 138548934721564) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319253) (lf 139653010866262) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775538391) (lf 828737104132898824) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1515671) (lf 109962102161480) (lf 7674728331454972461094) (lf 1515671)) (node (lf 2056371) (lf 1117009266424315934) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 828740405016592398) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 7674674273965792755724) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3260743) (lf 8707754993589701623822) (lf 1089541)) (node (lf 12416508041) (lf 963864884028997648) (lf 9076689904751377694788) (lf 12416508041)) (node (lf 57729259986953) (lf 138553498910766) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 134152231018612) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 100066497314832) (lf 7674584207470803320854) (lf 11476787339)) (node (lf 97318524510351) (lf 7379409283991684235292) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 138551887511624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 1130538762775740532) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161207443) (lf 963857187447791646) (lf 1044931881579905060) (lf 14161207443)) (node (lf 65424633159703) (lf 7379472335485979164702) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 96766150270984) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372063017957968363702) (lf 936823495189987336) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 51129237020685) (lf 138552155930659) (lf 8781587019075087368230) (lf 51129237020685)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 1130512368053829652) (lf 6375989279) (lf 6375989279)) (node (lf 3162391) (lf 9076861010750892507148) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 6051207677487115059220) (lf 11074117765)) (node (lf 1044936279761125512) (lf 963869282075574288) (lf 9002947965552190685254) (lf 1044936279761125512)) (node (lf 128106595147913) (lf 136351522078772) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016103) (lf 936856485035114564) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017453136196747268) (lf 15033982992) (lf 882802294054748182) (lf 81000834017453136196747268)) (node (lf 8781505959783715651726) (lf 7379481341585722294300) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465229) (lf 1117009269511323724) (lf 5436465229) (lf 5436465229)) (node (lf 1675403390463148084) (lf 6124994647185017716744) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 14295408773) (lf 94568939372588) (lf 8560181053094384680996) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 7896017198347805163550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 1130537656016338952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007731) (lf 639588118806249484) (lf 1007731) (lf 1007731))) (node (node (lf 10671546511) (lf 17046986830) (lf 891820490170613828) (lf 10671546511)) (node (lf 175926021685304) (lf 1117002670293975084) (lf 175926021685304) (lf 175926021685304)) (node (lf 843843) (lf 1130531059885998102) (lf 843843) (lf 843843)) (node (lf 3178789) (lf 675618015336906766) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 7305658332095684329492) (lf 4765048839)) (node (lf 59926403964965) (lf 954873077803057168) (lf 8781695128555888640080) (lf 59926403964965)) (node (lf 1679437) (lf 1117002670965063734) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 1130537660177088582) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 43431850270727) (lf 900827138327379996) (lf 8560172038198548529174) (lf 43431850270727)) (node (lf 31339638579237) (lf 1144014371379658780) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 136353803845710) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461493) (lf 7305658325498614562824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159251) (lf 123158390014004) (lf 9076861023945032040484) (lf 12282159251)) (node (lf 499755) (lf 1117002669354450974) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 936825696562053132) (lf 1810643) (lf 1810643)) (node (lf 1148553160883421374) (lf 9076536751577721241612) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1351717) (lf 17047486627) (lf 1044949474571255888) (lf 1351717)) (node (lf 117111478853765) (lf 1135024765384966188) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 891803996086911014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 7231871352502177021966) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 828740402667782158) (lf 1335429)) (node (lf 15503581351) (lf 918821190502694928) (lf 9002902921859335503928) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 1117004869451481134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 108863463579718) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188989885118226436) (lf 3219847) (lf 8707754996888236507156) (lf 1188989885118226436)) (node (lf 8707655931444491223180) (lf 139652204494864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 138555109589046) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 1130537662458789992) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1224988445433233416) (lf 810734798842003486) (lf 6789149506826970382372) (lf 1224988445433233416)) (node (lf 9002857885867424759972) (lf 1144030864054321180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 16913465568) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672183) (lf 7674728314962298044424) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1515657) (lf 954873085252239432) (lf 8781532975879558823974) (lf 1515657)) (node (lf 9224227824150015983770) (lf 1135024764445442078) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 891790799799894030) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 7674728317161321299980) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 8560226076996030562318) (lf 4630585349)) (node (lf 11879620745) (lf 139649519812624) (lf 1044942872669519940) (lf 11879620745)) (node (lf 57730333745221) (lf 900818886755680308) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 1130511270958104632) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559947) (lf 109955995164688) (lf 8781388851895389683734) (lf 15944059559947)) (node (lf 131403519221927) (lf 1116979579475705884) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523106831) (lf 1117010368754532424) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990771) (lf 7305541231908302716936) (lf 1990771) (lf 1990771))) (node (node (lf 29139004465171) (lf 138549405138974) (lf 1107982276363206692) (lf 29139004465171)) (node (lf 93696104730988573316399126) (lf 1008900885134540830) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 1130504670667014152) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372058511608756486326) (lf 1062924286098604040) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127663780156267462668) (lf 139651668271180) (lf 1098969576328855590) (lf 85837127663780156267462668)) (node (lf 516151) (lf 1144013272941756460) (lf 516151) (lf 516151)) (node (lf 17114587351) (lf 1062934734143586324) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 6789068429939049660430) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3293529) (lf 7305586274501646270484) (lf 13221798021)) (node (lf 3154485291) (lf 139650056749072) (lf 1071965570348023878) (lf 3154485291)) (node (lf 128107132035209) (lf 1144030865664933940) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 1130531062973005892) (lf 15638241481) (lf 15638241481))) (node (node (lf 112710479093893) (lf 16911982608) (lf 1044931880640380950) (lf 112710479093893)) (node (lf 11879694508) (lf 1116988375568859164) (lf 11879694508) (lf 11879694508)) (node (lf 5436465169) (lf 1135024767532449868) (lf 5436465169) (lf 5436465169)) (node (lf 136905641320661) (lf 675614716802023432) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7822230220957683957892) (lf 136350985904172) (lf 9076689887159191650340) (lf 7822230220957683957892)) (node (lf 171527639580724) (lf 7379517371482252951582) (lf 171527639580724) (lf 171527639580724)) (node (lf 1549287205854937160) (lf 698139315498287116) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2056427) (lf 8707529812508821061644) (lf 2056427) (lf 2056427))) (node (node (lf 1302685) (lf 136353670258772) (lf 1062957276011003972) (lf 1302685)) (node (lf 1614019) (lf 1008918478260371500) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1130538756467507222) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 9076473702282449567758) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 882802293920530452) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 138551887462416) (lf 1071984262045827160) (lf 11068532865973856059404)) (node (lf 44535388872717) (lf 7896125297933001785398) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 1130533262801600592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794823) (lf 85767142006812) (lf 9076680872263355498518) (lf 43432789794823)) (node (lf 64325255864357) (lf 7896107269240841109532) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 16913268814) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618382004) (lf 882802293115224072) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429708439) (lf 100066497511478) (lf 936845490657034278) (lf 14429708439)) (node (lf 94905178124558540946620442) (lf 7896125284738862252062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1130531059214909452) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 747674509863337996) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927598900822020) (lf 17047683267) (lf 1107999869354557520) (lf 10773348927598900822020)) (node (lf 7822338331541218279556) (lf 139653010522156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 91269867700262) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 8560036925811680657422) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 7305793436785970806798) (lf 1335431)) (node (lf 8486322024707295297670) (lf 123155905757200) (lf 1098979471933505592) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 136351119425582) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 11812429912) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004101) (lf 85766403489808) (lf 1062930883168370708) (lf 13490004101)) (node (lf 1433647) (lf 139652338728976) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 7822338331533634011208) (lf 121510062301325) (lf 121510062301325)) (node (lf 1144045712696983726) (lf 1099008061853302892) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 900827138461597726) (lf 747687704002871332) (lf 1204243)) (node (lf 9002857885867424645268) (lf 1144031963565965340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 137997836312584) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310421719) (lf 8781532959386884407304) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 253979) (lf 138551888470088) (lf 891803991590617126) (lf 253979)) (node (lf 499741) (lf 139653010407454) (lf 499741) (lf 499741)) (node (lf 14832803997) (lf 1062934733740933134) (lf 14832803997) (lf 14832803997)) (node (lf 3375377) (lf 891789697939456012) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 1062927584633487374) (lf 2483200005)) (node (lf 15637717129) (lf 123156979630096) (lf 1107993268392230980) (lf 15637717129)) (node (lf 48933703852041) (lf 7822338320538517733428) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 1130531062167699512) (lf 16040911015) (lf 16040911015))) (node (node (lf 42332338626565) (lf 112163272884240) (lf 7305658333195195957270) (lf 42332338626565)) (node (lf 131403384971431) (lf 6641602571436743295004) (lf 131403384971431) (lf 131403384971431)) (node (lf 43435743043599) (lf 138555109736520) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 6124958618387998687240) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 139648580476958) (lf 828752497295687716) (lf 10182981046450943836164)) (node (lf 135801968418967) (lf 7822203200455068467230) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 1130512367248523272) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641238713) (lf 8781695088973470040072) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414155484147122316) (lf 15033720910) (lf 882806693846089784) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1008906383632285740) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 1130494776001740822) (lf 15101305041) (lf 15101305041)) (node (lf 3490077) (lf 8559955861018387841038) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3473755) (lf 792723704303091732) (lf 1543577607)) (node (lf 11745468587) (lf 954863182198259728) (lf 9003074066341757288518) (lf 11745468587)) (node (lf 1044949476249747592) (lf 139653010587700) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 1130538759554515012) (lf 16040960235) (lf 16040960235))) (node (node (lf 918820095354028164) (lf 17047248912) (lf 1107982275423682582) (lf 918820095354028164)) (node (lf 3691405331) (lf 7896017197248293535772) (lf 3691405331) (lf 3691405331)) (node (lf 123159329734856) (lf 139653010784332) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706483601589) (lf 792723703497785352) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832446984211) (lf 819754099167117364) (lf 8781587017975575740452) (lf 47832446984211)) (node (lf 1515703) (lf 1008906382692761630) (lf 1515703) (lf 1515703)) (node (lf 189121973354568) (lf 747682759690207244) (lf 189121973354568) (lf 189121973354568)) (node (lf 1139548161054572732) (lf 7674521151578461880332) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15033680028) (lf 123159665205334) (lf 936857585956028486) (lf 15033680028)) (node (lf 1613893) (lf 123156845674540) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1130517866685792292) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 7231862345302922264590) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3424627) (lf 1044931880506163220) (lf 11208417415)) (node (lf 95119232770189) (lf 123158993141776) (lf 9076861061328427384936) (lf 95119232770189)) (node (lf 59928551661581) (lf 963870381587415094) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 1107999867945271376) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96217938911371) (lf 123155771842588) (lf 8707754997987748134934) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 1144024266984456220) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972369429) (lf 17047715918) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 1044931879700856840) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 123157517459510) (lf 1071953479478394918) (lf 100615985488019)) (node (lf 1548443) (lf 954849988058923038) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1130538755796418572) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 936845488912203788) (lf 3285391) (lf 3285391))) (node (node (lf 12148056197) (lf 711654505045000208) (lf 135251742343256) (lf 12148056197)) (node (lf 1630279) (lf 7379508373079091216430) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1130533259983028262) (lf 7315693605) (lf 7315693605)) (node (lf 3178809) (lf 828759097989333006) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p34949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38843be8e24a5d302c4082507f800e138a421d0071f6a40243bec5030bee003400080cfa5a60f9a003c3df022a017c030806300ba021c02d80070efa033c57981cf02ee210c814907387b2104a579cfcd056a4302421c1cf02ee208c7f940cf819e434a3bec1db09ca11bc1ef808900be0184031805d010e016c3be884320fe0f240d282b503aa16e4411484387be0224030806300ba021c02d81cf02ee208c7f883d9089610647fb861d2591208e10b822d0f134be422e477d8112017c030806300ba016c3be80cf839e05dc80192f71fd5001e23783df076e045404480b500be018c02e805b000e09ac06080cf03ba16543c484ab08d604147e681871f7a4ccc81a478989ba16f45578af3033e071c2d787c915fe1e2442140cf87be0224030806300ba016c0ef85a3019e41cc255846b020a40a47f9864510461e6a839c4e503be11bc190808900be0184031805d104641cc83fd0bf1f86112c15d90c525d64322839c5a3034611bc1ef808900c2018c0438187031e06fc1c083a920e641bc22e9187264e4cc2839c08700b60f64225824f03ce41cc20c81850ba6005410350738b46068c237808900c2017402d85410a8a14ec2c4846b020a3fdc9888ffc904711bc1ef808900be0174043805b03d20adc15a822d0442085c4118fd125d63f52411c5a30346061c0df805908ba0e041ec841902e2150429d92b50059033e237805f25d2033c272479b87b21052067c1df08de017c030806300ba033c3bed0d121764c3c7e240cf8b46068c0c3818f037e0e0423783df00c2018c02e8087262e085c99485a3034611bc02d83d9089610642a085450a76162423581052631001e23783df076e045404480b500c20174043805b001a001c000907303ba4c0c06792ef0f361df441183e50bee41fc98092f109ba11842358105045a3fca980c2d5158541fe2ca81dd08de0f7c02f805d00b64ba4992930120fe16f499b8ac2a60716541ef808900be0184031805d010e016c99c930309560f6c235810520523fcc3228415045a1182981c4dd0b7a0b54981533987be0184031805d00b64c0499c91df260e45da99cc05b00c6018402f805d07be4c0498493250b2a11bc2de9303266f4ce412f848d266e4ada984d0d107b24c2299cc06100c6016c0c3933507b2105420986450a76379c2c4533780be0184031805b06f20e049529309030e4cd420a863d0c8a0b2a99ad07923c24cce28192dea60706745e48b2f0b5e071c3e4878917a6210e421875307964c0a839c46f022a022405a800d000e00040ef81ab019e4bbc3cd877d10460f942fb860520e541fe02f806100c6016c97490d1217641fc983c3d9260d41ce0ef81ab08de017c030806300ba016c83992e909ca41fe02f931b20fe112c0c390d6a0e7077c2d183df20e612ac2358105265a3fca839c4e520e6061c9969331218941ce99690732663112c997c239223541ce8d9850320e54cb615a8221045a3f9a83fd31b089641fc28191f8a6573f1422582c521ae1a9c86d5329a382117483c822722524c9e17a92d8a64b4b146c553238b5e2f7a990c02303094c7e262931d90961f2298dc3df00be018403180870016002400090d122ea061c83c845d23c2140c09f82270f5a44a43bf86050faa07d2980d2f109ba4c02974c00d00120004869818720f647b4281813f25d20f8a98cd31920114c5e98b9176a6334c44807531784a2112c8ba53158ea61db2989c65f0d294c4631092c8a61f112c16290d725d6436a986c1a3075a0a4c0df81fd00ae168c2cf83fca6170ad47e45309a1a242ec983c64508294c160f4821ea607132c345876ca60340142358104859f097c16a82cea5ff05140a7802ca5df00340038001019e4bbc1f152fd8b36146a97dc64125f30f6420c52f787b2191420c52f583d2191410f52f39042225c40052f18b2a137425552ef90464bb6445879aa5d7187c964483f913620fa974c82525cf21e43d64877911621da972c6bd0de54b3e96787aaa5c7165c1d592e18ea21d8296fc00d0002157c96883e2a5bb225c410484991362122425c78910851f9e44c87e68f0f1e1c42552db8cee17ba96cc00d0016000430283e503ee4b5e41388650fad4b56006800107c64b4e2ad92d190424b3e44b8852a59b1fe444987baa59719643a447698ea61da2964c00d000217dc1f2864b258f208444b886ca58b06940d48104a587097c16552c18c6a196a95fc25f0cf607f414a52bd8bbe179434a52bb8ba6175434a487b8f1221ea95cc35107160b4a3d2c1eb03da0e5a3c6c3a501824a2c08c85610f4a13243c68844a56f097c14c52b588d61622959c751075e19f43b152b180f2041294bc3b7252d4abe3c487a302314ab640b87b991321ee2955c3a704be0b540fc92a909420a52954c1f9074e0a4a953c8170fef22643fb52a587b60f742c448b5917222d401652a381021052950c2e125394a7e1cf8afca53b097c1d38396a53729b407c8a14a5330e9c0fc829aa52f0b6c19a52958c2a0fea949c7cf0d3b22543ed469b8d36177434e41098212006c08547f390fa1fca3f7c89b0fdd4a46277851ca51f01c4082528d902a1f0e44d87c28f97219c3e5478b8f161efa945c19d018206d4944c119250f1ee444c87a0a50b179c2f285d50a1613e400a83fc97b34a145ec80c314654a1606080c71501) (ReplayFast.packedGroup 6 0x41e400391cf07ae479c70c81cf03d20c8404480b500b6041497480130046061499684510c1618e47fc83f907f61264277851d044e47943349129052e17bc17a82710dbe2eb2996c0631c32385c8f1932d260616f435091e5266312642715303a6061622996c3d709de1a848f293198c2212641fe53038b7e125c2714783800e0c8408a806100ba016c3c192f526064b7c7f9530386424bd496f8fef1b12361c8d6c445232f0f643cd84130ba617742a0853b1ff21624245846d00260fe27fcc5bf092e137a3c1c783000e0454044806100ba061c0c78ff9231e45dc7f99071231246a40e782bb235e37d46f983d90642016c08292e90026008c0c285250a8214ec2c48ffb9ff6465c8d686a12356111c82651978c22128c1fe4ffb89f6144444282f923613fe6030805d00b641ec8cb8fef088a018402e805b25aa1e6c7fb863d1ff61a847fc92cf893213828cbc3d90642016c0e782bb020a4ba496a92c50026008c0c285410a76465c222879b0ba60fe424c84970b12380c6fd91f18d4237fa8cbd1971bda464c2c486a10b7e4c0c8ca507b87b245cc6f28feb1bce11140e7810525d21e6c20980130ba6150429d83f907f6166c2c44fb9888a408a3c1c007022a022402e8087001600040c3818f1f721e0c8028fbd202a0adc1168221207240dc7f1861f26591e0e02d8645056a474483d91ed0f0647bc812c4470f3522160048001259d215e44b87aa8f070ad416291f32386073c322864904a6186402b8e1b1c3a0f6402d841925d214942a085450a7647dc2c486a123e2128c1fe84fb0a22156c8fa885705f217d435c86d10f0622127dcc05b0c8a001c02e9319056a08b47dc932720453ee63228089000e4c6411082b5056e063c0c3805d0c4f0f6402d800b00021e6c20c84450a8a3ee481290111fbe409c313932d8bf20bd4995c64b03ee4ca6987886ca633016c322805d26324004993c4450f354c6e30c805707f14c6602d864507b201740e782c5264a4b54974879b083211142a0853b1c2a47648ea85890b7e4c5e35091d726071274271482790ca209a978c06100be016c08a90c125aa43141ec80890a061dbc159852521921eb631e8418800f001c190811500be0184031805b0f5a4bc487c92f521814bc608a808900c2018c02d818725e2477c8ce924703d2087c31f8639044249349819248a5e30454044806100ba016c97a8ff3235241c40e7810300460614292876e8f5b001c190808900be0184031805b25e21eb486890bf03d2087c31f86390442440487e87d921591eb6190800725e2017c030805d00b64bd47e181070162008c009810903b6075c96a90c521760f7c05a808721861eb40ca90cb219218f434c82d709c6197c12784b103f2166c0ab47ad80b60c8497a805f00c2430c96a90c50bee42ec0448087001a002c00480010332414428183e7104a209c3bf87830f5a1f5c09f80c103ea4c0611a90a4a5e3061c97892df26011dbe281800900021dba967c141259e156a987c8970fa14c0e15987d90a064192980c08900c2018c02e805b1fe240ac7dd81e9043e140c31f863920620acc81652f180b64bd41ec808900c2017402d800d00024b5496f8ff51f663fdc28185f705660f9c7fd88210c7a1de420c885325d714942ad52df839e0422865c08900be018415992eb0fb2140423f90a52196431c0f380530c260a141898206a5ab112c826c6370f351f6630f85f700160004975864b018a21cc0fa87858f0a1f62059c1a90165210e7fd88238a060ace00680010bee187c4214007800e208c15981db09c5208e08a808900be0184031805d019e2bcc0c38823209a40a415a919ca09b016c00680010f361874322863720e246a48d58503162b17dc421c64b258e0f9a411c3df022a0224030808700b60024000846108b618dc1ec84190a4a08b483891a90a061dbe2ad92d510a6225c06187ab027d033e1ef805f00c2018c043805b001a00048ef90d322ee0f640c3864520f647b43cd84190a06118429282272256181406742b3800e210c15984e100ba018c030805f0ede112c4118fc31fa20adc3538fd49047017c03082bb056a432435390c48edf3f2c15a90be8567210c0038187031e138c0ee85bf0b7a13841ef832100c2018c02e8087056611743b7822d1fe11dbe044806100c6016c15c92c505760ad408292e920de37c48cf80230a0616243b6818525be13bc0618b1685670f7c190806100ba021c02d83d908964bc415981851046106401181a7025e36242ee846d0b110ace02d806106424bc41ef808900ba151429d87490a360acc7d98ff51fee3ff4281931101862c52159c08900ba0acc15b876f05aa3efc80cc0c3018a2b327dfc2b7209a4cb480c93271f7d413698892eb20994bc61ef82b9258a0aec15a810525d2008c0c285450a761dbc3a4851b0b1237e46d185031a11210e00383210112017c030806300ba016c992884309be4c240ee85bf0b7a061c97890031c3241e48f09335020a4ba42c485030186008c57a84ef03094bc602d83d908261e6c31b877c9087017402f806100c6210c868932b21754bbe43c8854a0ff1b04175484386420224031818720fe16fc2de8843266a030c062931a90870224030805d00b60f64225877d030a10640118645020a3faa3bec05b264a149429d877d0b124ba4421477d9b52)) (q (ReplayFast.packedGroup 6 0x14c189860f040e084c1478397025241fa067c11500c2018c02e805b019e0abc81491df233a073c3bf42af819e0184031805d0a8245d47f882af234a0aec96f42af819e0184031805d0a823fc40e7805b055e042a188c50b0a221622157c0cf00c2018c2a082af031e461a157c06100c6033c2a091750eea001c044806100c601747f881cf00b604140318061030e41bc8cf82af23424cbc013801300c2018c97982f5162a4632157c025002601840318823266a463488d86190f5a0184031805d1fe20abc1e18df11bde0bb41708fb5072e141418891a68eeb033c03080630a82063c8c3877500b601740318061019e15047f881cf02151dd61a980cf00c2018c02e85411fe2073c8ba808900b604149748013004600940c3818520de467c292876f231a149403180611be237bc3ba88848a83033c031805d00b607a42a09003100240c415b863f045a087c816834520661884031805d200608b48168089001600041108fe11f6717e46f9c64b10da1de43e88fb903e92006067806300ba15047dd90028a8315044004b159f6a1144305880389f60fea400c05b039e4b7c0828023042606122a0c05b039e15043bfc2b50215150629280cf000e022405a8063030e063c83c91e10ede473c96f82bd058a018c70c8e17039e016c08292e9002615043bac4512672150e2de84e48a83018c8f391c120f2478c99a91290c32479c8f1861f07ae470470c8e170a4a07a410b8541260616f42a191eb0eea0d5c17681df261a081a3bac7ff10061dd43bf888710de1df638485c50c9515061eb84f509de17bc99683fc8567008c082400d801a000458a40cf819e0454044806100ba0acc3be8ff3031e061c83885411001210e2cd84ae9003073c8c483d900b64b7c20c810505720aec2e985e30c8218dc0098023235e46ac0c293350692447417087ad85aa081a2a0d1a9031e46240c390710a4a1dbc8c7853b0a8214940e78df51be60f6402d92df020a4ba415d80130b123fec8d7477d819e0174030877d1fea061c7d987ad00ba01846c38d8907b2022402d92d5235a10647fb8fef0c7a210a3d6c0cf00ba01843be8ff5030e3ecc6c38d890112016c292876f235a3fba3bec05b039e0414012801305664b7c15c92d5031e033c1ec800701120184043824f05aa1eb43be817d0832174c320820705c20d223bec05b039e041401192c525aa4ba40c78187030a14942a085450a7616243be84450e9231ba3d6c5bf09c6168c0ef477d9bda368c3b78df88567061c06783d9022a0224030805d00b645dc835917920f6140c96a917b05661dbc8bf85250f590c4630a805705020c4410340cf819e19143be4627a61e2002067c0cf0c4e0454044805d00b64bd415a82b7045a08841149015207240dc7f18187266a3ef2067c6450efa189c08a80cf23a201748028645000e016c97a82c5058640940c783d9083215042a28fbea6171dfc42a855a9f7f1dc436f4fb5801200049998356819f189c08a8089019d189e3138fb49f7309ac16b4fb58c8a016c97a877d87b2016c0be84188c4f1df43228229044208b415b8fbf1f6a022402e818700b61e6c3138fb89f7f19141ec805b1f7e1062979c605001a000428182f507ce4bcc1ab51d997b22c0c0628ac89f7f15143be8fb500b64b547df817d25e93efe003808900ba05f47df47718ea61dc27dfc2d50452061c7df846f0186031427181dd15813ed615a92de8efb017402d877d1b1a362c7da91ad20013ed602e877d0c8a02241ec805b0832401c29281870ede3ed23bec64507b2017402d81cf25be4ba4992879b08320b1422285410a761df48ec8e150b1216fc96a931723a9404e43c88028efb016c32283d908324b7c16182c5039e05f42a2854100b64b54003808900ba061c0c7877d0ae61dc436fc7491931001e19081150112017c030806300ba016c0058001000e1b7c98590f91f9643a486890bf056a07a410f85d30bba187431c822121fa42b42fc864b10da1de43e881f504d609c480990fea6170c8402f806100ba016c98590d321822bcc97a530b8642017c030805b0f0642f4222879b0c7a4324967930b218d4c6627783faa617018402f805b25aa1a84862478380be017402d864525ea4c9c98590ce8dbf0c8408a808900c2018c02e805b0f061b7c81491df233a0ad40f4821f0c7e18e41108229030e4934924914b241e4cd484846df8f060184031805d0dbe3fc496f806100c61e0c36f9175000e4c648c6533187ae079c02b802ca6330184031805d1fe20aec8d293190b7a4cc48d186a12342114427253198642016c030806300ba3fc40e781050046061400992e9057646941eb8df11bde4ce48d0930309de1a8498c91a2910b0184031805d1fe20abc15c82d511094ce61eb84510c163fe41fd933789de1622442c06100c637c46f78089010e093c30c820705da221428291a7060e0c441cb46df8f06001c190808900c6017402d800b000207a436f821f0ba6177430e863925be407c801902d04423f842fc864b10da1de43e881f504d609c4817901389321a0a36fc78300c6017436f900300ba018c15b90311f77018c02e8187031e3eec809808900c601741168221205a3f8499ac2f526551b7e15a82c5057a1b7a999c14110ae2002996c4990cd14cae00580010c3e17e499546df80c61e0c0c791c1030e) (ReplayFast.packedGroup 6 0xf642248fbe8a9f0bb437c454d8a9a15dc2a7530781064c1a9a5c4ef0a954d2635e86150bdd4d1e0c99066a68719241e885f7086e1f644368871112e21944108795268606248338041268b140c1f353439dca094c01b8093056a01747f1529587ae4a529a0c05f02d6000c049533f865e4c9a99ec03500623daa99dc3d30816059c99cd2f3105d4cd6316853108154cce96c8063265f21c4996c093265721943ca434f8c8201dc20b434d869a0e0c1a747ff83c21ffa993c1e3262d4c960f1820f263340c404953178c4a01ac10853118d7a1cec399530d87b21042984c1e302420c9c108930382d64c063ef92f390f21eca18fc07d08290c6e18f837b06354bc6228860b0cb51bf62b9856d078e1daa37bc71700191a2637e85d70ded1a1634485d50d094bb61c083790ed91fa643e87e88fdb20743f652d98c46192a967c7db1056083c07a9070a593095c15551e78c32081a8d7c50d0b1146b605480dc82ab1af430a86f4828f0f5c30c8207028e055401680d107f946ae1e18346a073135c07a868d2071331626b84d91989467693392630d4249928bfc0c5160145ee409887283eb078401d827103e9441e0548102a20302a407047358d7a1be2398c7310bbe1cd287ac1e921e7190c10f481186ee207440847fd91261ff2870c0a901bd436e0d481a301bd432e27886c8a193225c44050c781520412862c1eb04c200b2860cfd5012942de0318ff2a0ff0ca4108507b803e17ba838c63120d70f4c204505b8146041a828c3d300de102a441c7d510f2220a81bc1e90c7e17ba818c69d0f1d40961bf85889ff702443e8c7d11ff3225c3c84ff78d3a21aa7f9c3d308123fc60488fd5905622543c74fd3803a0aca7e8c4b714d93efe02583fa9f7717bc3aa86c30b113ed602a83fa9f670f441f2440587a610126f9c89510552c562ba858709552bce0f081f490031d54400488587a217dc21983e490474bb43e948018d7e16223ffc2f50bf200fc0fb47d98bee10dc32547ad86ae1f6c44a87fe8f071bc43af417782ee16e40ea40e78b760f343b640e381c6004c073477f8b360fac25547798ea616dc394876a8eef067c1e080f90399122637686db0bdd1216242856109111dd63a8859d0dc61d8a3b7c7870f8d1d862d087608b4f1d443af87610d7a183c2f7454180aa0fda28ac7910a23003c3bc8776855f1994236428f8a7a1622067c081019d074e3a9870d0ed615dc36440cf87b215143208418815f0f2c3b840898c160fd2005c5f903e9001e067805f000e018c03090bf21a201747e582b5045a43f400591010c7e1a6432f86ad21fd002e067805f000e018c03090bf21a208b487e861f001500361e387688017033c02f800700c6018485f90d100ba3f2c15a822d21fa0224005800104423ecc8564007819e0454044805f00c20174043805b07b2001c8698fcd21822bcc32292f5045a088411490af001a042c08384190026008c7e681d303a2441c1478198801b441430f85f9001600046f94007819e017c030805d00b6003485d8fc325aa431400390c90c7a0aec34c865f0d5a431a003c061001a033c02f805b00ba3f0c96a90c51b7e36f41ec85110216041c0e881d3002602c400380af055e42f42228ff90f36104c2c485d326311446030800d019e017c02d805d1f864b5486290bb0572001c05782af217a111496786a1218d0abe02f8061217602243ec9300815f018402f805b25aa431485d834f0c821e6c22290c3217a432c9789050800f003406780af00c2017c02d92d5218a42ec0038089046a42943ec90bd088a0dac63740af80b6033c02f8061001a4b540038089015e42f4222879b18de19043a440af80be018486190c52176021c8658198801b003432283d9019e022402f805d00b614442a092f5045a02bc7ea8fd10d3610643cd86990e52111432f8fd71f923f4c23f9310815f1444067800d00b6017402f8541020e02c405780230026042c0e981d10c8a1e6c22283d908324b14114822125ea022404381d703320abc394869b1ba642dc28a90f28a830ad415b8fd48a23003432283d9019e017c030806300ba016c7e2930921b6106422282c5219e4bd41af80cf00be022486a85250ede414c02e8fc500b60b1408380230026042c0e981d1051f075c15787290d350036006828f044208b4067808900be017400580010a223f447e0861f1f651446006805b0c8a08a4110822d019e022402f879b088a144487090e70fb242a2288c05b051e041c05880af0046004c08581d303a219143cd844507b21064962800d0452088411692f5019e001c044805f0a2242cc6e7910b21de4bcc82d85158046004c02d864507b2106411481d703b60abc19e8539072e162428a859b09c51456011801302ae0bb41d592d908de169a288c0cf0112017c04381d703b6066415785390a2242ac6e4858926560bb417b81570a2a43d2288c61f259211bc27142af8696152c17084ef02ad0a3e00682b504260034067808900be01743c1822d04423f443ec8fc0801b19141ec80cf00be0184031805d00b63f1498492d50832111486b852521aa433c147810b020e004c01180cf00be022486b882320a6187c00687d909f6140485390dd0626075c0ab428f819e017c02e8fc501120af4161861f1b8637040f492c9001a1f643b7847f0a02429c82990d921ba))) (q (q (ReplayFast.packedGroup 6 0xa7c99245fb8c620184193852d02d64cec3d9887926990f9614f8106812b456c1f285c90b8a170c38585fb22c64d4488e80610f5644f439f937b22c20f6431b80950c021e5c8a28813088e224420b85250e051eae030832926f117ee38585f10c6a1ce48ac91610c02025c8a28797102621642fd914b088e4e6a2fdc70b0e7a44f404b879510ca1f842e185fb22ba1ce48b09351223a01842e4821106424dfc857820f0f2e204c41986350b8e102c29287aaa0ff1c342f745fb8e1617242e185fb22c21ce439f9163227a025c3ca88650fc24d4488e806120fd1db603193708e1717242e1870b22c64d4488e8061012a1e5443287e104220ca49d2470b8b864d4c8ac85c90e16447403080950f221e5444b886510421f84108832127464e5c89e854526fe42ba385c0970f22225c41081e90be21c2c9a991590c6e0f646ef8ddd0cb6111c8a280370c02458435e85ef0cbe198c9b9833d25ea4e5c397853f0ed90cf619e8341072d4dce2f885c70eb21bd437983a709f61a1423783e2a6a74eb48a585f126e6021c9a9470ba2ba17f48a283d70e1618dc9c9470ba2961c2c9d6c63526f51c2e031915d0bf645848ac80970f2e204c419937122c61af42e385c30f2e1e54409886510661f84205937d0a4a14b4385911ca757204c44845d1912e21a42e84887912a221a9d4c517061e1be29d3c60b22891c060c590668b9b02a408343e5a2b60f942e68700a6ab18dc9cd8447228a0f4401b9354a7370f6420b939b25d517362e6863707b2196420a539b89f64e6a2e6c5cd274b44f49d1c243225517362e69163012e1e5443287e126a244749d0c1e300c24e46317907ea71b197c3414097812a000404b45cda2b218dc1ec9351223a018404a87910f2a225c43288210fc220149c6913d0b9a4e529c6d39f00c2078c31b860706ae084417685cf270e45149c5c4470cb543061e8803707cd1c061f2915b22960f4c0319375223a078c318870126f618d439e8739227a45849bf90af012a1e5c3ca881310ca20cc3f0840b2702083c29283210f570a7c8ac89850f56457a4c2c65f0d311c068a5863100c60f4c4c2913d0e0200cc8339159218214b47da47018c62078c03183d3012242dc3c887970f2a225c409886510d220cc3f0840b2702083c14f888122c61c042e8865d0d1e457c9c2c6330d31220631881e3041e0a7c1e98880930b452c318806326fe42bc9a7863103c6018c1e98091216e1e443cb8795112e204c432886910661f849c0820f06520a7c4c25375a6a2456a9a9d3530cb51db61e5876c930b458c440c63526fa179435b85d10d1e1a648af470b8e660d1485743e5a2b645749ba83d922b24d4488e806107ca44f404a8791112e22044c2873d0e7e458c8b086b90d9a13ec2808505228a1c2c83349858f22225c4108985209a111c8a283d1006e0f9c28185cd20ce458c1978fb5831642ba2e6c3d10b99261603081e30f221e5444b886510421f8410885cf0c5e458c8268447228a173601b83e726ae140c9c39161061e419a1f2c06122b218dc1ec80950f221e5444b8865104222043f0880507ca17341938329215e458c2a2938a8b9b078c1ec821106ae173431791630e72458417c86cd20ce13ec28091450e17111c3058fb487cb1c2c8ac8061012a1e4444b88210f2a21943f0880507ca42bc4c2832922c615149cb498580c2078c108898506ae31bc31782ed088e458c9c3914487cb018404a8791112e20843ca88650f1e22543d78805064e0d5c17683e48e17456403080950f22225c410879510ca1f8440281e30c6e0c84385821106ae42bc2e7862f05da458c9c69391270e4e129cfc321064e4e5c9cec545215d4e6e2808505228a3ed483353998f721f129cbc63707b2105c39984470d7a45149c49160a72b45149c9c44708293fe67fc8820a7230f640be8416a71f06ec0ab470b8642456402f80950f221e5c3ca878f112e204c43288951042216440287af06ae0bb41f2938d22c614bc2ae47078e161734383538d8c6e0f6438e938b8e72105c8b08447228a4e2601b935687cb017c8ac9389228a0f4401b83e707ca4e1c27d850308fe458c8338f6b0a5e01340b5811f0372055a9c4c44714e94e1e01b83e726ae13ec8b086090e694e162239144a707078c317832f04214dd69ba915aa703078c3188210a6ff078c193937984224de43ed537d87a6078c318821108160c842928732a1834304205537ba2964564031916321824dc29bcc8950f1e02529bbc83126c6083a9bad14b26a24dce88e915900c60f4c31880950f2e204c419840b0a5a42bc0f1879510ca1f841078211064214949b8916320e218d414f92df1fc613048af86990bca1ccc32c929b03b629ca9b8c3d30c5a14ac205536f80aa0662967c1e3259d4db62219158a6d7189419393271fee4d6a9b4c6ad22b94d9e3c7809284f70a1c13d8396a6cb4b74416536390ca1f829b0c57909514d7e14580e108de129c8a2803707c94d76008801b0be645742fb828b228a129c070535b8be6192a34fc63b0e6e179434f53599be621aa9a7c033269d4d5e1e8860126ab14041f3535388be4d46116912a8f5718a403187910f2e225c40987ab106641ac2608fe3039e06140c3811f20ce141401982f902814d3e0c39066a69b0f4c0e0882f0f26101c049809501e64cf48638fe29f7f) (ReplayFast.packedGroup 6 0x1cf48b18ddd065e18bc0f1806b0e7e458435c91590a5e1c2444688790fbe084220ad15b10ea18dc1ec809508364dec20a8ee4a69b40c404653478a7e4d32984c3d9274d4a8e95190ae9bbf0f640408545082d37768ad88750c6e0f6404a841b268e447229cc06b2611104643a915b0c6e025420d83d90822105603b841488234dd488e913d10ea0f6404a841b22b63b9403093510022020485783270822458c31791590a5e10e49bc9309228a4584833860b0a2e0fea208d351003e00449d18ee522b621d431b83d9012a106c6ef8ddd22b210e48a2860b07f60fe42cd84110a7214fc387858908d217ba208c87507b2456c04a841b08214e9e20d8414a7473b949bdc09522b64dec3059145087245629bdc87522b618dc04a841b0cb54de6030862f27594d4643a8095083641348ad534781061052981c2f9100d21d68a5809522b645642168ee5048a44aa403c3290f5a4e423cec8950f392016197853126064e023d9d309268d172e44d880706ed02568ad809526a24e8c041911d03c601dc7728081215e016c0088021003644f4193912b0f66172c2e185cf0332201410587dd0fb6225c44a887510421e3c0498037267a4d7c8a281b901ba4574305844707f209ac237866e900b020403b8083223a3b9489e805b100a42bc01087b30c5e458c315915f053e1a6c38a8659082318dc20847b3864e078c31b82110fb61f7c44a88790f1e1ecc0499341006e14948a284470821201688e913d215e0c9c9bc85c30c5e458c8ac9373228a00dc04987910f2a225c43288210fc220149bd53738c6e4dca9bcc32703c618dc10887db112a1e3c049803726f14d4604a915b26a2065c9d353bb82424ee6281804102814e9e8ad93a701294ede35e872ca74f4d440c793a7223a4d4402d90af1dca452c31883d322b214b4205882b112a1e3c3d553a784624d468a5935100ea4474318913d00e642bc19383d300b64e9a990c52d26414ed6303938ca76718a4260906aa6a33b9489e914b00b64d4403f807902e605ec0bc911d22b21c0c8b193b30e72061c8b09067006614140498797102621642af53b3a27a3b947f191590e06458c31a87330d7a061c8b08631227a419c18d803305f22d4c99280f101f242da9cac5e50d314c861e99320a6a3452c857913d07a6016c8ac852d26a24474990c631272a223e1939380812b456c04a8ee527620254772915b032e452c447913d00da4c829d8c3d90c6e113c20a53ada7221ae49d5c70927561f8a291c71d0699147e28f856f0a451c0e0378702a74f4564296840b105e21e43d9816b02424d1a9d2c71d0a994e761eb83faa72b4d8c20553558baa1a629a9c38b05914c861e98233223a078c3188327275a0842967d1071fc5223e0c690ae90d30df416445c98082140c09083e702d6207c085c8950f5d02568ad80952746042a249d3210205042e89e886902164d4c31b83d9092617242e19351223a0184049879510ca1f849c8821122c64e5439c841722c2111c300914490d3042c9a9849310d23dac0039351012644743ca88650fc21c2c9c890af26aa458a434d2cf215e223c02e8868911f124c08592cf215e4d548b1935301261e5443287e12722223a9aad3530c6e0f642e485c30a8a105c22391450c02458435e873306420d1488e806127494b3e249810b26a6017c049879510ca1f84385888fa6a24472385c5c90b8617ee1938210894b0f5c02884a48217452c89584930b92170c1168243223a44f42fd810a8e074dc49b193908217018c04993250f2a1e3c14f8865112a1f8496782111fc60c9c9d8810a8927124c895939d0e1644f439e873f22b2458c8b086b90e06452c9a980930f221e5c44b8813104221649aa4703a6e214ac316883110ca223c381539d80c208b488e539183c64e429aad35526ae4e9a385d12b0926195432c864f045a44740f180610e16452c1ec8417272a4d4c04987910f2e1e5444b881310ca208442c87e1042218bc8b1873922b24d548b0539586520c9c9ce91628e1744ac116911d00c218c43858fe3259e22543c793948e1708b488e863100c24ecc99e91590e1618c41e9806101261e5c4098833081614b496f90aea76708b488e863107a601840f185cd053e083c3f188131066102c86391590a5a4ec60e790ae90d321a47f153af9042140c44b88530abd4eb63f188131066102c2969158a70f04840b544938926017c02e8007215e3f8c4348f6a89274d4488e93872296124c8b1935322564c6431781e304220ca4121913ca74b4c6410853538c6e0f649a9539f839e04129cdc5e10bc600b29c3c0630926458c9a8911d272e42bc9a7849300c64e1c049539787a60cbc99a938126c74d8c4185387a2c61e5c40988330eda4562434c1cf218d124e895822d223a090c89e88692296124c9c34869a256090c89e822d223a01844349395910217ee001934f0bf64562440c061012521a63c887970f2a225c409886510d220cc3f0888120e14e4e41088970f22024a9c5c3d90c0e014422384a5894e0fe2249c3d90c6a377c6ee802f006e4cf48a2860b088e105c1fc85390a7e12942498588a70f456403080930f221e5444b886510421f84402939f26f701840f1863504220d5c2e782ed270e4de68a293738c164e2a9a9c03727294d3629c85888f570654049803320cd17ee2fd90ae8e17)) (q (ReplayFast.packedGroup 6 0x22643d34839913220e2404c89b10111fee44d87fa906b21e444644679116119a3ccc8970f311dce44a87728d7721fc35d456b90c615aa406c85d0ad5202e42f856a9013216c2b54467906a119a1bbc80b06ed1ea640683768f4f20241bb41258f5204923bdc7a70249003e3bd800e8ee71dcc00747818f02003a883c63100de432e25b906aa15f18f4986507180d24eca833c06f27010d3e1ec834e8edb10b43b6431f87b20c7a7f1c1e723cd3efe3aa90ca83eb17fc0fa4fb580de41c27b5c5b325d905de0d28176855f0f6c15747618ea21d823bbc5af0eed15061eb854081130f5c0444133834e04ca364c7550d9109a60f582688ecf1d4c3b3476b8ea61daa236c3db08d906fe0d181be840f079c10343f787ae0fda1fec3d707f919a63ab86688ebf1d443af475d8ea21d723adc7510eb5105e1ec841685d707b417544f987ba13e20eac1a503a91d8e3a8876287f30f5c1fc43f587ae0fd26efc6411bbd1de61e3877881cf1d4c0734ee581064bd2439c3d7263521862d092b28fc7446c8a1862505391ebe24d83f88e030e2c1c283488677060c1098108812b13bc2a34005800a063404a429d886e1c02108c62503c60cec1084095800a0254115912a852f0a5c1be829c812b1ebc04a47db8ad60ddc3ed88608f6701ac0f1938726024c5a3bec4370ef9104e320879a87f70f642928412812b0014857911d00d60fec04a8625227a1f8c20d91590f660f647b580048fc7456485783fb07b2001404a913d1dca44740f18625064e4c5c3f1881310b221cc3ec864b228a17c42248fbf09f6156c7b5c5250a5e0d3c8b14ee5a25608ac0024ddd80ee1e6a606c0410ef921be01180dc90cf01dc415c63d0f35208632f867e901f4d9483544a58c221292401c3c325411efe3df83770fb7219c40747b590261f8a1fdc00503260fea3d7c19700090fee8a5809522b210ac833862307a600143d790af0a5a102c415889510a2156c27d85050a0645848a2861507ae012c05083fa8f5f063400247ab8cbe17ba3cac3d70d7a4d2434887368e0301043ec92c70ef910669c8833b9fee192a002cee5012a4db4002421f81061e6a002cee50f564474030821f0832419c7da841920ce3b948ac821f0f56447404a862522564cbc8a280050c964d6c2f885f522ba4584380933d01261e5443287e1267e458c39d8ddc800b106483380951dca456419d87ab223a1894997914500aa078c292886d10d621c444b889510ca20843d787db0f2a083c0498097053e0014001933d259e059a20ccee522b20cec29284188f574e8c10f477d87a217dc9a24409806e024a10fc33b0a4a44ac772809508121eac02d806100be017488e90af1fc607a43228545056a458c10f832103061df44098797012e001c8838f6a8f571eac0c38409012a19243da8083049d1ed619d809522b244f42048ee5215e1ed48b188030c820f64895886f181a187c312915f223a0adc10f87290d2e197c9b44c0d812a4cbc9a1914490df456419d852510de215643c88550ab9200e04a864903d2093a3d5d1591dca0cec292906708334d3c3cb881310b21572204d1591dca025419d85250c92452c22f83d30c46018c205932f106220ac8a28865112a21c43c7864b26b6024c2f8915d094a4cf219dc8030f56062c3d58ee522b20cec8b190670812452c04083d9012a106431e8c0c8e03025414584a725ee1a0a204c06326e23f549a7433b8f56200c38088030f560cec8958ee5012a10248a58641262208a48b0911d0bea1894030864b08224d3a204c033012a018c999934f0bea10248b0935d22391eae8578803274e4474772915900be4dd43d553bda55a0f3a9bac0950c4a1e5c3ca881310ca21cc3f0864b267e17d48b1937522c14e9e40193a3845244aa9bac09526ba447431287970f2a204c43288330fc24c9c19093110c82452c951c3d325454d76321833926214cbe01b932f0fb14d464008589025e13e2401c0950c92200c12747b58a5e1ed2401c415100504ae0958588a35f144c8d75343812a192c9ad85f522ba45849a492f78cbe3036353915e90074564772913d012a19248a5845f00c63034857880322c64d0c88e92f70813078c04a862307a61e5c3ca881310ca20cc43987e108124d6c107915d053e4e8a401c063012a188c9b8852b106220ac4cc8865112a21c43c788510c961f64049855b0be245140178802a6873b948a58063012a188c324845f22b244ac87993a7056a4d748af8fe3106220ac432889510e21e3c9a186a10c964dd48a2915d0be21292606cee52296018c04a864908be456489593210a5a44749a88c0d056a0adc7f1915f098232a23dac32b0f6a1df6310877c87cf0f441f353ad83c608422fdc1e30c4a17ea9a8c29f012a188c1e98ee500c6102c41588950f1e20b444b8821012e024c0178003267a4cec967d351038203c496753a987560e5a9d3c2b721e54dde0f193b3054a4dda9d1c68d22be4dee31d8984a6eb3dac99e935f821e0242879c07f03d20d14879535d856a0adc7f193b322bd4d468958ee5012a006c9ae935f26d11df643988910ef91ed640987970f6a4d029a7c03301254bde9a78092a54714b4205517b80fa4be28adc5f525b1377635e8615275121d63308588882b020c97b4411a2f61e5a04ac875012a106c8ad863707b24a8c208915b082a) (q (ReplayFast.packedGroup 6 0x448e11591bca23b08ac120823722de46f491085f90c4a447485187ff22434c3c436864aa23b0624889806b222f0c9c65b50b9886e49ea85ac071015242d43539280a16b0aec08350b3846e45bc2fc864aa1630aec2e650ad8c4a083a259c061269d12b6256857109653f460208fd087cb18c4037869d07ca083a854c2c5214b18fc982506982420592830c06d2545417636a85eea09f14b485440ab8cc602aa7f3c7e90f513f8635491329fbf099c2f74fd98a5e1c22134c51707f902ae0558268913318c41e9806703c60484020851101d622627e8c50307c53f062ca85c09f634bbc4174855a6e214ac42a4f6fa57a1cda7b6c5970eb53da635980049ecf14b45434f658c7a4be27b0c06b0bf5202640487b69eb34ebc4094065814201927a3c5930a3532de2fb8210996717d43254ca1807a457a635c60107cd203e896852f226d1f8e1bc83508b93012c203c60b07f1019696785c9031a01942038fc11fca3f84296806d0326065c7d882331fba3f641938631270e4ce4205440780ca4b3c2e4818d000a064c0cb8233101e1f8c853912d00d212dc2968407105e4bcc892911520be0c9c9c347e3848a019696785c9031a01947e08fe7196e3f92032c065259e17240c68005045644a4853912d00d212dc2968855080d01960cb92cf0b9201940c681930fc63f047d88fdd1fce3f647f292f71fc11f8e00287e3215244ec7b0913e8fc731ac65084b7229e453483287e3223532866548ca125ea446a650c32723ce453c8a690650fc74dac94b87e298d742c4856904f216642943129107053a37cc855886b094a4d6c85a4995864e479a2e4d2cf0b9126362bb85c08b931724002480f848a44a2402c6350e724eda2e4d13d048a41a2032c805031a001488e80651e8e3f7c7e08fe508ee31ac7f0852d1942064c7d885031eca32ca032c005100a44740c685c922a6064c7ac8065229a203c7b6406580ca00147b091431ed241941e8803d014a11dc090850307c6207c3b9898d132a3d962cd851b0afe12aa7accf59215a203e0888fd08b930014402911d031a17244078f65260245327b2c1931ec2450c8a78f6920ca00f49d7915e901f3d6485990ad2156188c25b8069007a203c8af4f61896e14b465445c9800a201488e818d00ee0d3c8958193032e0d3485c80650b92451c8b2916b223e451489f45c980ca41742e481111ece3d947b791451ec141768b69121065e4c0a2e4d05d227241848a0911707a217dc19785c8a0bb455c88c905d22460f442fb832b0b9314bc2e45157864e296285cd0b3215242ac85c90a50bee019c20c51458bee106288ed14500ee4474950914708664592402c18d22ae20147f293171fce09147ed53179f8231ac65bcfe100da14b4311840b10ab215441744ff89fe1f342b54c6b9f8201dc1a7912b1fd23f64197852f18d632dc1b1834ca60714bc6355157a59e20140c680052606076c8ab9301896e4c028abd0ad1ed245340888a1514e229d40b0852f14b2455c38b8a78a6074b3c402818d000a4c0425b8f69022229ca980cca926064c047ac852d1ed94c0e7b49301822229b297bc3270a5a1eca97ac52d223d4bb628b9294a59f01dc8394805800a4bd440291531fc210947f2515380ee4472402c09925ea08cc4025069a62e44a2402d30325ea4474025860b07f24e740c68005048e064c402906922a545a62dd81d4a0d3166c30583d70c6641a428e857f09e212bc32f89850d2a17bc1e581eb059141a6319860b2635201697b9169084a45ac834911f024220128b4c34d1ed2419488d91570222048431792eca2a700149679152a2ab16cc2e05153a6020c6c8a98425096e3db4834916902224c828a9cf6920ca454c8aa811109764c8617c8a4aa59f182c967863526371ce432d52cf800a4bdc9679317884a44b2967c34d1ed241948a9911b0222029409080390c564b3a981c24525e94c0689d8425227d4bde858842521594bd600292f500ee44f2059c46b01654ae61e192b8a5eb0014839913ca5db029401c92cf80ce4bb496790a9065e4502976c067259e0c9c19490b8a59f078c45893ad0f021f8295fc4771f654ace3b9881ea54310f42189148a52f12948a8528b8c4641aa8f3cfb522c74d8c83351618c0e196a8afc477110945668ac8fb4a2bb18441fc513da27a45342139164a2b320cc8a5c7b5041d45168a2914d083a451a8a2c431084a450a89ec43d084a453a895c645082d447631b8416981b01bc9be489ba54a4d423cac63b0f292266036933a912f01849924895885e4cca0a3c1e7028d224e1d2928a8833189420c488f8c524dda446c061100d20160378804911701bc99047af87ae1eba43fc42b22b521f6194937890f30184981470b80d61c2a432c3d72691218e037939690bf0f4c99a485d80de223a005c1e100151e0e3a88782836706740d941c7833e071a0e6c19f039907ce0f081f283ef07840fb41b5833a06d20dbc19d036d06c60ce81b087c70f441f143e987a20fa242dc355252d072e0cf81ca8393067c0e4420b83c6082a205c3d30815083e0f1820e841b078c106481d85aa4afa203c3d3080d10361e9840c902710dc6064125903a04923e6c81d0f991f0640e87c08f2f204c3cb478190ca1e02418c865106120ee43e883a8f4721f43d146bb91261aea3bdc8930ef51fe644987f88f4f) (ReplayFast.packedGroup 6 0x18cc305936924e64c948839261088e4e7427d92eb2619048e9958871043e46f48598f450c4a110c32540cb8192015410f91bd209642cc7a280cb24fe189409192ed250617d493d844326be10443254123843e46f48598f45019649fc312904b08364d7c3c7869d00ba4eb41bb8123244111c62ef939486ef087c8de80c9064e061c8894123843e46f48598f452096032c93f862526be480499588712782192a065d04b21663d140878031043e46f402e927b02464984318842d019611449398ff12195032e064927b21663d140919261085a087c8de863107a6182c825810f014a00c402a813503c601747518ea707f211bc9af87910f1e1e64288869d1be60334065820f20ce418420583a505420a8c16f85270ef60dda091c60b01924a043198055088e4e7428681230af2413498680810a95048e064860b00aa111c9ce8513257a4a0431980b51d523a9425791af261a16c427240fd806610e48af40c9a14642cc7a293bf2442087c8de80332096017488e85c30b8e3ee49398113011a1e443c7930f0d3a083c9d69201053e0a84151832305ae09ac06481f322dd03268598f45214600cc10f91bd20960174089808d0f264bbc3c7879d0f221e640f18ea31d4e09ac1418faf014a0334064851108de11dc2388479035a048c09c9245102221cc2b5841b097203f42d6855724f53ee688e85c70b86428c8598f45277e488410f91bd0066078c825805d24023ee404988970f221e4c14f8799261e4bbc16b826b03e645bc1418faf014a043c06485110272157c93d41f385ea07ca7dcd201214642cc7a293bf244200cc825938124fe455c3c8878f04724c3c34e916f27860bd414f8fb8a23b428c8598f450066412c02e911d24fe4c849bc8092a643087c8de911d24fe189485190b31e8a4efc9108033209601743c7932b0d3a21c42fd9113264222549305321a50218f404093090c95447688e92732402428c8598f45277e4884019904b22ae1e443c7930f0d3a4f1414f93c2a2af42cc7a2805d2642024c087841b22ae3eba9e1c21f237a42cc7a2904b00ba083c1058631064e4984889844b26b9447690093bf2442087c8de90b31e8a428c019904b00ba044c046878f0d3a1e4498793c324fe4f1414f820b04720d5488e53c585ae08e41358af322dd4f0e8598f45214600cc10f91bd20960174089808d265621c431284410c954efe8598f45214600cc9df927f2402087c8de927b088612cc3c8930f209601743c7869d215a0a7c16b823504d6002c8b753c18bf208d48b753978c324e5a9dfc24324014ede36082eaa19742cc7a2805d0836111c8659260a71f01349c753b380a20fda10fc21f24014ec685980971e894ebe30c805707f94e8e830927a843f087c116927e843f4a0431f904b21663d149d193af083610bc10f9260a75f42cc7a2805d044245bc01a8092a7474e8c110916ea7474a0415b863f0bf24e8c9308ee501064e9e94092f90ef21a6a9d1d32b10e242cc7a2842f25b14d7e018805d26bd4e7e0038096a72f015c9ce5381a1664de47a2537d891616229bcc44324f54cce99981f6a6ef0a948565375888a4d92950c51724f621fc9415281a5024a84353927ea6db01e49cf536b8c0a3ecc579846f04d644029b4c60b08a24d929b3c05525d94d9602887ae9017121c41d880aa69b182c95e5349809a037299ad0b31e8a00d411e916ea5434a84900532f85ee4d22990d0b3011a3d12950d28121663d1499a932f1f5e00c411691bd0c564a84990904b021e0a949a6820ea6c74cac046535d81024132990d0b31e8a4bdc9309351264249ca950d281045a46f43158243244242cc7a2932f1f5e00c499a931720964a849b3533d8c0a3eca950c69d041e4a8499e53518c6e4c0298bc62b0062043c98b53498c0607da9a2c79701254d0e30292bea67b0a7c99dd2df22254ce623486688c4f189c1ab5335a1663d14030822d23794cce8a08140a65f4a0411691bd0c5642cc7a28061047245bc1219221265e4ccc10792a1053e0a94889904b00f21732999d0b31e8a00d43f0932b0126106c8abd27b0872491402891569f733ee40f9532fa4e61aac9405329839e01e48635159853e4562992d0b31e8a4c8621f927aa63718ac0308113262f0a94048930ba062083a981d245087249ea980c44b063d4bde8598f4525eb10b493d52bd888e0fe27f9c62900c600c425a81151fe54a8e02082f503ed4a86035832727594a5e021842103ee4ca496c51e785c20f0c1a551978ada152a8b6c5d30f3545ae021860522be0bd4414878503ed457e28183e6a16742cc90051578c161eba891c52d084a102a859d0b322454516296927aa27b01dc9d85121a0c214b4985882ea16b189489050b3a16a064c8518245048208dc93f922122de18943ff9329216544760fb916ea16b106c85a904b00ce064c851927b048a49fc215862524c201dc1208237244245bc3ff87cf0d3a083c152882b250142e603b904ca16b091493f90b5248a42e485a911d248942d6050804b046e45bc122927f216a3ebc01d85f90482488411591bd227a428c97681892506444c17b806b03ee4a4c2fd513d84824884122927f00e208ac8de927b046e45bc89e8ea91d4a0bd43ff87d5261e404c436835721660c9c21e842b222649cc8cb9260a2834b9c3ea511da23a091493f513d8c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc2899261028618c48de822d2401050e0a1911303e64802146c07b18d507ce94080c904fe144c93080cb045a090c14691bd24421e3c34e885c828707cc19d82c72502032413f851324c2050c06580e90d163a8c7538079051a1e443c7930f0d3a2bcc0fb83a1240208b412190b1237a48847d79067041e0bbc13683250ef507ce0f990a3067609fc3028603248a4d9c941428d86ae0b1c14641f3a502032413f851324c2032c0f9922106ae0b1c0a1863321663d14049878f0d3a156c34c85d50bf70dac32d41f386ae0cec1639281019209fc2899261028642cc7a280930f221e3c987869d03e6156c13582d724010d5e94080c904fe144c97b926086774a04064827f0a2649848598f4525ea032c8b7823d244242cc7a29281019209fc2899261044e46f431882c702862d6444b878f053e1a746f9833a84ff106c0a190b31e8a09fc04982c7819642cc7a2803522de08e4900427f81960b1c2239261019242cc7a2878f0d3a09fc01a803300624cd48b790a31f5e488411380a9237a21748898079024e4cc213fc0cb058e111c930878f0d3a156c6f9845124e649ec20d814301920d5c9108231237a18c4833912304fd156e0a180c925020a7c16291bd0a9f18c4107435781960b1c2ad878f1be61a7422392610836050c940863301921a6434d85e50cce0d5c8b782270a9e46f21abd0b301960b1c1a9879320261e4498786590cae03249408ea91d4a07bc99782492506412c19083c70bf6145c85182f506ad17ee37c86f305c24ea22adc78f1be61a7406582c7088e498420d814301924a0411682bb048646f4910854f8c620cee42e906704ff102c13f9112858f032c32c865708364a0431980c921663d14922803724020aec1218239244245bc30286990bca0a343c892dd261e0f9c99781f709f6153c941428d82862d6213fc3210a4a3fe20a1d281019618cc06490b31e8a016c02f806100c6444c8de814324c1032e064928121663d14065805b00be01840319113237a498431f8143858a3b9419d92f8819748043d4916f0196498493f92810c7a032403e930921663d140a190a300662d643c7869d057608d41109221237a17ec99d4143a4fe032c93092810c7a032403e930921663d140a19245006e17dc049932b10e249fc940863d019201f4984864b0c4a46f416293a71dc9050e94080c900fa18f43d4916f00a649fc98490b31e8a3aa475281431f5e00c4408879325de0a349d7846f04fe18948de822124010a3694080c900fa18f497c927b0a4a4c2427d855a84ff42cc7a28ea51d524a0406487a922de014c03e81431f5e00c493f863d2612204499588710f221e64289844524e6045430c8cb325060c4c103920104d60aec82d80cc81971ea48b7927f21663d141ff8fb9005e00dc0198031248a428c7d7861901964a849ce93af0936117a065d27f0c4642cc7a2842f1f7200c47d7827f053e03240548871020e01e4065911284ff03248598f451f7200c47d780a9006e49141eb8033214600bc93f842f0c461ea48b781e7250209fc205882f10664bcc3da8797215a46f403d904b005a0c840939341222509fe8598f451f7200c47d78033214600dc922802f0f5245bc06492811d523a940a18079228a444a0a1c0a90c320f5c0f3802d0252050c103828d04fe0e5c16381069f7342cc7a2927f085e188c5ac878f1be64e8c7dc504b80f642a27dcd27f0c4642cc7a2842f16b21e3c6f9840b0a4a1a7406491131f7246f483390ad06420a7c7fcc1cf092701e42494fb981924a0416292df01912d6685980931e891ea693f80c901d24a0434590b31e8a3a8c753803516b24984031842f0f5201ec8de80930efb17e401a87910f1e4c3c34e800b03ee42b41d082570ef91ea68598f4524fe2d64930842f006a3ee43d48fae9f7342cc0f780c91f724a025acc1ef01924a04859807d16b23ebc7dcc0a921620934635c2c5020d2d66940863d019201f498490b31e8a00d43d4c7a910631f5c9958811a73e024a3d4d27f21663d1401a800b04d64a04064920105760b5a3bec62500c242b49d682db077a1dee15587f30f51171e1e685bb0ed5155e2d9876a8a2701f4415450da7264d5a25cc033269e3fe43be4479839e06121bbc50718d5032e41893a2819303240ca80ca843f18943ec40cba4420ddc8598f45209601740659245006e11e4048878f0d3a1e44987821f237a12e488983270bf61c2c105927f053e4f1490044b9830e032223cc479209642cc7a283770196491401b80c9043e46f402e8195030e076c049922122260d343c783270d3a082c07a80f116b111e693d90b31e8a412c089927301920ddc0659245006e087c8de805d01261e3c34e8195030e4884889888b0bf6498493f844b09c90dde8598f452606032e065927a824717e401a862500ba1e443c7930f0d3a002c0fb90ad275a0b6c1d082a10546172c3f282768197032c7d7904b21663d141bb927f26d249cc089932502450dde0658faf0192087c8de90b31e8a412c22183770246044c90092730372126c071826b050645bc01a90b50015048e09193b086ef032c7d780c900aa17c42fc85f522de4a0c189820705064802091c21f237a42cc7a2904b00ba1e3c34e847924fe189409193ad24024f041bb922088f31e4c977878f1be6032c7d780c900aa087c8de904b2502) (ReplayFast.packedGroup 6 0x69c2ba81a90bca207c01683d71c262b4470d84ab08ee15f42ba85c113552b466b281a9034e179440f802d07ae384c01e83d91c2e179c51d88270c0e0e441bf8e1f083e2b441498dd90d0618142378fb310521e5c9808b151a614c060d381a30352115c4778949018222d258ac06301252b461ec8e1707ae384c70f841f007a17ac56884571a622c54031823d044e38346f280930e061e3c719869d1be6303258ac3d91c2e115c698806307ae384c70f841f007a06a40d288bf011e043c0828d8a95a3107c32d8227047e3794698806f117e024a40fce1f1aca079c6ec803b06fe0e4414985e903d2179451d88270c0e4c0420d868308de207c70d8b152676115470b8d3100c62b4408a878f0121207e20d81e71bb211442258e131c2e1814568881f1f654c060f48de503ce37641bf8391052617a430381a703460e1c2ba838d0d02196c3af873f0e721b8c3728e0d069238cc0ab83291b4a0bd44af4ba78dc61d7a568c1e91bca01bc31881a7034a1a746f990610816370429281850642419a51dc1a703524e6a45fc4390f221e3c96e8df327121db471787391c651a162ee86868bcb1a14709802f104e181c1c8837f1c3e179432f88bf1a62012402382931bb2369434186050a0611bc1f488290f0a091c9518e0c917f179431988270c0e005c00c865f0bde387c3428e13005e359421c88bf25aa385c40888f380c610e43c8878f25ba37cc9c493711c5e1af471948bf810e387c7098d651c362c5445f868303f601622f2ce1f0d0a384c0178d6511e634c421c85e51c3611dc45f8da527023f4245fc439005e014c6ec9381268517963428e131c3e23cc6988439005e209c3038d6507220dfc0d1857d070e22fc02982931bb21814408879125ba4c3c9c48fb307ce2bcc0fb8e2f08de031c27d82ed0d06179437c93150cb22bfa45fc8270d0a384c70f88f31a6210e4715802f0c0e35941c883871b4a0164408879125ba03f47e885c308de089c0fd8de505961a0c44b88bf0bba0a9470b93011b1523ce70f86851c2635941c8837f0aea160c02480470526369428d8503046638ac1c881a3070e3794165810d1b160a945d38ad1018228ea45fc06f03520694211931711e51a164138d6507220dfc02b82930d0920c619081f28d0b012c698802f1c3e20c434286390c6e18d46f28e171c6614ac19d4831809634c4303841b07da11442238e1b1c2e3fcc9c68e2a8d0b012c69880550aea160c418849925e2022434286e30a3920c670f8e1b022a10fc2be85750b8229ca413c8bf1c4e35944138e13009634c470f8831083610b422193789063012c69880571bb200bc41881f4904f359471388bf005e17f441382711bb201240298d311b4a387c21c80fd270320a43cb8810a6f34e0471148278aea161c1ef84b11aca389c23f88bf06fe0e4414c882700a636941ef85750b064de470f4bc78872387a413c5750b0e0f7c2588d651c4e11fc45f802f06fe0e4414c8bc700b206546988dd908fe17f40fa87d704a6209c7d9841b08464e068268e16978f37640238da5178e0bd40cb8e0c978f0dfc1c69380958728ac56180c3178d4e9e20f8e84a7474b146cf539f89723a129cac41b012d4e065d7819706294de628d850317a94d8e9b187d6929b11fc21d8fb29297017c9c3410d8352069408648f3821a362a45fc37f07220a642c381a70aea06a40d28e271aca22fc6ec827111e612c41eb802d03d2178c4888de526f207d470b87cf0c6201bc34e820f053e04344a780f91b1523ce6ec8271034e06a44a5847b08fe386c70983d7005a07a42ed83f908a6114412648bf9aca389c1bf83910532161c0d381a30aea06a40f39331005a12c4709847f129a23cc06088be9297069c0d4894b129a00b29bcc79b26771124223824c8f0716741d58782a66b031c0da532587ba0f642a453218c22183c28c48198ffa2062984c757260719942c452f783d607a416452f586264982976c6dd0dde17ba975c5df0ba61be2426c46108b618dc97c42799096213213ac27906de09d2950c3a5018206d2941c59f0dc649fa940c66108d949fe1d8875ea2a716948a9527b82920c6a939c39d22ad498630b8206a48b0f2c168c7150b6e1daa166c2d1070a0b328dec21306991ca639491bca487052c28d433d867a093a910c5b324030f2c98a51bd82fa0d2a8b7c6c309f145763e582aa8feb1c5c3b547cb8f961fd28abc25704ed454e1d892e0a28b1194243511d8dca1d7a889c65f0c1e19fa809c597075e16cc1e392e10ed64c543399012a19707e418a50bf8dc642ca85ac611273942ce1d790a98b2e1d7a851c1510a39416e3fe87c6a09718541fc50138c76169a7eac4f30265211e3e088469f73052418c4faf83f20c5a7b7c4ef0a913d1623284c89ddf4c742644ed58c763dba767c64126193aa627785189d4f159424341b7818e0f840db8ea30909120e7518482836f0e842c680c7027a06da751c83b0f7931ae3208ddc96b311b42c448258a3a146402a915c8f53084c164477b810241ca2adc7a30f910d5e1ab855b00de01b4767455b86ae3bbc0358ed486af017c0308063217d0cee030842d0c62024c7ea840a864b140c2af92ef008220948af42c78a06010496983e684ff113c8a941f3a65e0bdc31341438c12182c92140cb809a055c0d181bd0b11032694080c90196)) (q (ReplayFast.packedGroup 6 0x90c7484a7b9a9239a421481031b3e12dc71381130976378c01a90b70c4618c4748822d1bf91e760d381a903d2020c016477d899a15d42c384a91cb2040c6cf84bb1bc6027c6bc877d21b609ac0228d49022610d402e860500863fec579410382064b1403d8dfd1c4e06943ce8a2d857604223cece690c6201bc96280711a9210a40d28e9b096a45640844103813e35e42668e270efa06a40d2807d05aa040a3bec587034615d40d480e301ba014425444bb813e35e402781a30352389c14180dc845308e4713409f816a027c6cf8a2d04521e746fe4229897608a46a48115013e367c26680b50efa3a4453d8239104d29ee030820900fa01e411e937e8efb08a46a4811500620184048879125ba12ec04f8d9f099a161c2ba80b5095e069c0d4864919423964998887300fa117a25dc2291a9200c408a809f1a42066c6f184bb1d22110453d8dfd00c21aa43be809094f7027c6cf80b50f3b06a40d2807b104e0ad408144bb813e367c05a84bb1bfa08b403d81908977378c25d8e59145a0e4405a837f05361e72516c22911774f6c6a4479d845235240308031022a027c6cf84cd0b0e15d405a84af034602443c7869d1be628ac0d284471cd23a1431890672246102c10783211ba2149414f8492897708a46a48031022a10d49a18e27105208b43cb8dfd00c20242114c09f27b2367a0a1c1a703524e3204fc4cd0b0e15d405a84af034e06a408881431a9208a425d84b71d3639a41ec863d00ee1e743cd8e5908ee027c45d802c8f3b01dc025939b0892176c1fc422982863524088857d0b0608a403b80731cd237442a48f671d09170e2138e908453050c6a48111099a161c2ba80b5095e08a472c847714f508a605a8391034e0dfc0d181a927364cc447a89a50536031c4a74143822213342c38575016a12bc1c8837f0346050c11481910532020c5168e68845308a472081430062069c0d193db044208b49af8de31d221e442fc92dd261e07dc9a1932f0ffe0bb472c8e9f1b6e015428b8156845308a40a1d3db26be40c4052805d1bfa170c6e881e300624d7c3c8878f25ba4c3c6f991071cd2389c3ce93ad264e173c74885110242090c6db8e41028608e46f14143899a161c2ba80b5095e4d0c9978e590286015495e479d864e390412186b31d21170e6fe803100ba4f6c9af87910f1e4b746f991071cd2170c34e93ad06421e722e1c5c30c4a18bc7488ea51bbe111c95f8e58a7b710fc742479d8f1e37cc02e81a7034a441c7348081030a151406493910f394c2e985935e8f3b063c720408f8836023a07dc1e30f3a1a74107820b01f6173c0ad8772945b12dc51653d980e24b129ebc57d070e4c529eace1b096a385a9e9ce23085e385a9e8c7e9103528b65038a2d018e29ea9e7cbd914194f360d181a503bd4dfe6fe8dd11cd2390473a863108524dfa9e5c63d1309222e216888aa79318c429c4b8183220e442be83870b0635949e48d8b021e34c4039807500ee37041648e171c3e1524296819727952d065a080f517014f2e6f28dc1070e0e340d28e0d068e0c9c5ae80f118094f26038807d00f601e46988e171bca370401893c79c3e4f16296833aa783152c9674e4b9c964f0421084371cc1392e7258e55085639429e0d3c11cc91796308804b08a617929e1c0c301e635529e0c41f1d014efe32f9384a737069c0d483d7009600b2515ca6b140a031c515410d87220e1c086538d83ce0124016538186ca09229bcc6d50d914dc62e081dea6af1b543af530188723a02086c2cb0219208e41180cca5eb00d40188d5c9fe3014c97a4eab80c63fc43b64e2f9c5e108c21c8e609c5f392c2168e509c0f110c21d8e509c031e440464ad18c2212649c648118062204240fc81f0c7e18ec703481f9d56190c70047ab80c6102a255c31302ad0b1e32f90368323209c6b284ab1c46387c0c88e0d058e34c4018844310221e4499592dd261e21c43d583d707b2384c70b86230fb11eae40f8e130bee4d5c10f87d9267638bc6f2861d0c3e38cc30786bd03d21eac715481f834e06a4998881f1bb200b42fc81e90c9618946f242c789560644163899983ce07a412542c78956388c70f81911c1a209c4cc8ad1034e06a401683d707b2384c70b85f7032606346d28dc10a5a0b1a568c04b0092011c7098dd922d636924ccc43727364efa117c3d707b211720c8c22f0956388c4138e1f03224efc0c78dc1034e06a40cb8ad1005a0f5c1ec8e1708ba14b44cc4ad183ce07a4126422f895606440c781a70afa06a4992802d03ce07a40cb824c8323387c2558e231aca209c2be8583005e2b449c08de5045e38cc0c8854b2602106c215912b1c2d4c0656893012675064671981911a62110c4088411267508be568802f045e190c698844326f2384c9b8818f1b814efe20d8437087a4ec67098e1b275318442f25381a702110c21b8d312737012c70953818c4a2b446b2864b260300bc436887125ba4cac98088111a614de611188111bb21e4496e930f26ae0f9c0fb8e2f09f60bb4307873b0e694dc602f844315a200bc00b857d070e015c02a8dd91b4a4d3c3c8932b261e21c40fb82fd1c5e4cec719873b0d7a0ce4432872f0cbe4c5299dc6210c954c0602580471c26204c6d24ad18bee17e470980571bb1207e02b80551bb21ffc6d245e589320fe2255cd650b0e) (q (ReplayFast.packedGroup 6 0x68c0d48037013e39a41ec802d1d0a016c25c8db701261e4496e83e7271213ec2558e9e813f026c043864900e60ffc22e409b80d239d43c280691cea01cc2298d491d0a027c6db809b1bc606a40d3933100621114734806307a611447488623083634840cd81a3034a024c3c8878f0d3a37cc3d5906120d616ac2938dd100f201fc6cf8dfd021e029425f81e320ce083c28882df05460a8407c89ff035e06b43ed409f8136378c02b80691cea01cc2298d490062111473480631d0a1144748841b034e068c049932b10e221fc74f85170955026e0348e7500e6114c6a4803108a23a442fc8445112a39a2039c09b02b601cc6cf807d00e2027a07dc60305fa4cca039c15b013603ec6e880730102027a07dc1431cb2026c00880691cea03ec1208d49006a00c46f18d790c321eba120c0fb1066056c0a18e5900d239d404581231a9235e401c85c281f7056c0a18e59013601a473a80fb024635e45c0810f1a9201dc1228e691d0a10ac74840fb813602640348e75028639640918d79014a056407482411bfa056c04d805b0afa160c6a4808511321e3c07d829f054a3a6c31e869b261a3a142a584430e2a4bc474848998136016c0464833813601dc1208e6902b237f42be8387071a160c0cb8e850a9239041a3852d064e29823c2c1231af109060ad809b010601d404fce69013e35220adc09b0f0a020c73483d300fe374403d8d9f048235240a18e5900b601a473a81a5024635e4018810f26be029450a88b30f220864288815b14b11e161208d490286396404d80691cea37f43c28d9f00fa01e40918e691ba235e401893c51d091e166fe82411a9206940a18e590136016c0348e750f0a37440408e690c62048c6bc8031021e4d7c85b8a150f1e03e434e820e8f0b37f41208d490286396404d805b00d239d40d281231af200c4087935f014a1e3c94d80fa8483069404d805b0afa160c038807500ee01cc6cf8dfd1cd2374474285490c6214b48308b6d14e220cc078914a8287389c0a1809b0afa160c1208d4900e201d403b80731b3e37f47348dd11d0a1524318852d20c229c441688990b87064c6db4241813609046fe80370286016c049878f1be63a1404d807f1ba2020c73490610c4608b47484241806e050c04d805b1d0a170c7208241012637443c8878f2656020496e869d1be621c473493892722087c74f8ea51d2218d435e87391819170e0a18e8507be0dfc2ba8583032a4b846db851b0a0632d2120c1430482026c02d8e41064e32dc11c8e908483050c04d8de30c0a00dc02d8011034e068c74280930f224b7498783e722be07dc27d8db705da055a0a1c1431a9210e47424143813601dc9d38e688137026c74885c31cb2050c21b8e84828709046bc809b1d22170c72c8143258a367c05285f7007a0f442ba858709620e441bf81a30f0a35240878a2b140a22cc14d8053040636dc523813d026e0f9c02e92b28f0b050c2e18e590aea161c12084b11af20e441bf81a30b06011c0248e850a3636dc14d850315ea327c0638bca82874b142e18e59048235e404d8e910722069c1bf81a91b3e22d4210843b1cd235241ec882b005a050c14d8784916b170c72c8241104e35e40d381a9116a043c6a48197046e064c7428e411bc645ac6db45c3848235e404d8e910722069c1bf81a303520f5c998829b0b8600b49628e850f0a20ac734842b116a23b406089468f0b367c0f48dfd0722068c1c38e9b05a60a9445488e70182250a2e1c2411af206a40d393311bc6026c74881a3009601546a48db70f0a0fcc9628d9f0b86017408780a5007607849af88b7140a29bc3c881390a211e160258d49072209041bf81a9034e4cc414d8d7901363a440d192c51b3e043c51585c388863a1225dca27018e2922120c09b1d220904734882b0d4e3a6a120c09b1d2201a473a81231cb217dc0d181a91c4e090425d846f0b86037413582831bc6010c3bed33d10521e1457945c3848201a473a81231cb217dc01780451f6635244148063268912ee12080691cea048c72c81a30352037c022804d1a9236dc031939e82470144091424180d239d421784211a92396402281238936436a081c39106fe068c0d480df01c6013c14a409b80d239d496a809b1cd2352408193691cb2108c01b84e108de389c0348e7526d2396411c82431bc6390499e92d70245040e0348e750136352496a8e6900c606946bc8827045a37f431892c51b3e040c087929b2615048e30281a303522bcc951826b269236da081c09f0136352204fc42d1d09026e1c8837f034606a411f824503220a5402280dc80d3069c0d4809f1af2040c6cf877d07ae014409184bb1cd212dc7138069013600b44c782450b85026e0918e2701360914748409b824601cc6e880751bfa389c0818d9f097639a425b8427132a0904720406982461df4034809b273501a620d81031b3e12ec73484b700d2048c3be84551d22188c83588330f6a06940f488c1124a37f4078820e89771df404f8d7900a2048c224807714761e6a091c09f1af21df402883d70206367c25d8de31a42066c6a480350226017453d879d1bfa328472088bb01221e443c78123261e1a74748932f27224dcc74f87391d4932866a493db0efa0f5c04f8d7900a229ec3ce8dfd1a92389c0818d9f00ba044c25d8de3006a34840cd80910246) (ReplayFast.packedGroup 6 0x12962d7931f039111ce01a85f9112904a609493b685bf0184856426980aa09a216ec45521710a8e31e869484530bf40fb421d80221e6a10cc8b9123e03cc4c94215864e08420d6c4990cfd027e6a0852b1aa1002e0058d31013e02640c8409f808e06b404f81a30afa15d40d29370835f06342a541ad802201140c8415b80de223a086c0430c0a2bca048c02120f5002e086800b008e056c70b81af042a386c10c81ad045238ac1518191043a0242151c047043206b4086815b1c2e06bc2528e13008e068c0d480df01ba11bc13582911bb218143be4229808e06b410c82151c3604340ad8e17035e018c0d181a90c524f547f990b720d63594089882d094a03746c592dd261e384c148936b1bb1087631a801f0042181c1bf857d0aea197c2f7865b0b4e17043868d1a835b00c40d68d64812338cc04881131b1601ec03c8de510c63702048ce330c5a018c04890b70f1e12dc6f98d8b00f2087210cc2151c36011c086815b1c2e06bc0058607010e15f42ba8e1f08b60f5c10c81911702359400f80311fe63aac7158e330cbe18cc2f785c10d2a1c345504219808e04341144215808e04340ad8e17035e002c0e18e13013e387c01b8e1700c615f42c1819117020244755878f117e23cc719869d1be618d46068de5043201fc2a48732838711449d441af8836108c21493b082b70434023815b1c3e10fc21c8e1b038a384a0adc15b00fa362c1c383d9021a1e741c882c91bca01840058637008e06bc6b29317038506be0ad838707b204343ce839100fa0b246f28061001618dc02381ad01261e3c34e81af03872614715415b87b204343ce8de500c2002c02381a7034606a40c8802d035a4e2c0f38e131bb218145e380930f224b74987933d15e611bc072410d802206440288e13178e00440c8804d1b4a013c6ec80511c26002c08682311c1a45ac70f410d821a385c0088191005e002c043804702b6379470d82151c564c6c0e18d8a842b18dc0088215032104360088191009a36940278dd900a2384c01780470016181c03182dd1c1a08c41518de51c5604344478d8a85bb090499687d6842b181c32f82148547197c31982158546197c00b801906fe15d410a8694854719fc06c868084831814951415b8c6e00440c8804f0c0e112c32d836b0491002e023815b0016106c2528e070016056c023841b094a4c0472a400b8016388a114c4a721b5002e0ad800b002201440268e131b4a070c6c5805d0972387a0e1c1a5218d002e0ad82290482011c0d181a901ba002c96b81c28483436c0ad422982b606b402341c388de12842538e1b110a384a005c04704d60a440058dd8835b068c0d481ac81cb09ac07241ad805e00dc01a8e131bb2129c14880e482b706445c0805b02b606b403d80790386388c1148d5f1bde36f4018862301221e3c6f990611bed08a60d6815b0452064403c8e17278e370210ecdc110be38ca0d6c15b035a385a10ac5a70afa0e1c3b541ad835a064402d8b811c4610bc311821d00fe09040188091216e1e3c9958df310e208546c290611b3108560c8807f096e13046e0862300b608240238613003e00841bf857510be418440f82a305ba3a247288e8d0cbe126410a42dd8412207c0238e4f1cf239fc32f886522b639ea151c5f725b10906311842f1ab6025c3c78df320c235c210ec21d045300c46b2421d9b1610bc0c8805b170202443c78df3070e0e44164804720e238ac32f80691c663aac70f42158b4e19fa0d6c19107220e1c0d68215059106b60c88087049a08745c092f502b606b44c280468387070c73284431cc1070e217842d1d0106b69e98e171b16388c715861f098242da0adc15b0322020c0d6838700fa0e441648011008e4f2c0e281c31bc9071622293a8838738ac97a819100b62e040d787e126560244711843b1c2506be315820f054a362a0d6c387032201f41c880830592016c023815b2796066c7158e131bca362c7118d6508764c5a0cdc4450285056e71186b31c35050e24c8872819718f434c40bba5da0c6204fc4a121b5026e34a82d280e7181c34140698c761a62023c07300d239d405d8d49089a39a422b8e910136396404f8de30c0a106c02392dd10da4b62023c07300d239d405d8d49089a39a422b8e911d0a026c72c809f1bc61814021841b034e068c1f3915f09f636dc023815705da4a5a05dce85017639a404d8e59013e378c021807308362c5403980870176026c22e8e691cb2027c6f186050086106c1bf85750f221e3c96e8df327120f9c3b68e9f09f63a9430486bd0e72050a05dc09b1cb2027c6f1804300e6106c0ad809302b606b46db809f1bc601a473a807308963a44742809b1cb2181402181e107a2106c69083950b0e069c0cd81a30afa160c0d2879125ba4c3c1f38fb303ee002c27d858d09fa0bb41d08157019600446bc826d018a11cc06380bb0a220b749628d9f13fe06bc0c38dd0835f070c0e287da835b01a473a807308963a44742809b1cb2106c25c815b80b601749d1409f81363964039841b00d239d404f804900a635246db815b1cd2112c7428e91102606b44148797012d06b604f80491a9200440278d79021e4e8a0adc09f0022013c413807300920ffc04d823908b9027e04f82291d21050e97086f2813f01cc04f80a11a91027e04d8e590bee079c039841b034e)))) (q (q (ReplayFast.packedGroup 6 0xa4406f8317004a009c1c184fd0ed502ee0558d1b164602ec5fa80c103be30bc1cf907a84031ba4100831a817730bc591839f017602d459181df20f7039c2e3868b0e2a343467b80f509ae16ac08c879f0f4220fc3dc84c90ac206d205dce0716460e7c4f689e922b202ec3db87c320f6039c2e391070c764d528acc9ed13d20da410281df220f039c2e384fd04c6197c94c40bb826a05440d9858f1a0502ae85180bb03460ea40a4910705c20d6c18a81e701560f0c1cb82651c2e16940df804f113205e40b789e50059385e17081a307520f0c0a4835b062a263c30b8d1b13da385c10983488157441c17080bb06b605241d483150346428c68b85a5037e454c14880ab072e0f1c68c51079a2e02ec0a481d7075216940df8b5f016a2e6c67a8e9b89ae34066de80f31d211df626c858d0ef9200e0848ffe8acf1a9408c432d910a4f4493942bd8f8603c41968567039902ee85180bb05c20d6c68083c31a2e0eac3788803057a2c945fb8d05073e030441993cd0f7a0e5c3f4825504ee19ac336876119bd0af61ad82e10756077c1e181a502ea1f5c1cb82bd0981340605d90a31a2e346417083ab03be0f1c0d280e70b8e0e5c333806897b34e642fc40bb86ca02ea171d2a50b4d02ee74d90a3220e345c5908d1907961e0c1d58d0101ce171c349869105c606941cb87a50582389c4f280ba85c71a4c1e582e50e6605dc15d82e301c6138c6628bd91efd0b8e1c685a105c534065af8bf31a022e6c67a8833273236f2891c6930d22169a183c0ff1c4d0b8e2dd92a507560f2c3d2838b05ca452c171867125b50b8e171838b07561d8c68783072245452e1e586930596190c6d2512b826a05440d981b10b1e03045f3512387560f2c3d285bb254a4bb434982171b4a0b4c31a80ff013a093a883d0a31d36345c1d3825f05aa07e414a86730cf2346416a825f074e07e414a866b00160f2c45d89e51c5542e69de85f89d373a6c68b8c2d16420eac85c87bd0fd22fcc06092730cd619b43b08cdaa1731e0c5f988331a013fee2d0859d1ff53a6e68c83a71d360d4c68b86b321722c8274dcb211d36077a7efc0c325113a6e0fc839f074e039c2e383cd0c76345c3598cdb1fbe136406187bd0f46046407481771c4e3a6a85cc39f1c0e0f3c40b87b91fbd42de26b8118a15b0e1414d50a38ea61d4468d507f902a1f0c6de507b973a36f467b506b879e22141cf8ac69ff70e7c66685f910662f5a7f9c39f0bf13f8e2c781b49fbf2c842fc8cda9f730eec6de4faf8cb21d2a7b3d3070a993d666de8cf8996f2cdc9918cb69d5715bc2bf84b09d4b3a940ef4803a79a200a752c1a5078a05d41a58b151c3f1d5c1318396865b067c3e187ef065a172a06dc0db1c3d3a7e19383ce9d371ccc1728314840b0814374831a9d234abc3e44ced9d0a1ddc6764e8d8782073219bc1a705c64a72101c2a706e60cda080c66b0c921ad207fc10101fd0536101814d06353a260fc824e9d0b03c41e08d509cff49cc73dc7e90f7939e607484c09ceb2bac2fc8c78982b2b542fc8c149cd3041c2604cb7966e32dc5ef4e5981e6224a72ac027020939462e993549c9f0e2c1be83911c1903fe07f802c9c830b943644e33874e0f2c3a98e2b09fa0e340f3831682e716ec0b981d49c4f16ec7134e2b874e4a743d282e50bdd389e0c381d49c471ddc1e0915c865b0a9c19681c69c3f168c0df4d798e4e35e270dcdd10022012c97c845e9c2f0f2c3a987270e4238363d28fdf072d2d7e1dd83b716bd381e1dc8e06996f0eec65b4e07876e301a6fec18f098137be0b081c6999b2c4c2fc8ccc9707175c2e98732863b2db418e4b43970630740798b42970703c407a8b829bcb4a341e74de38d8617ba6e8c46108b201dc97c4dc18b8e4dec0734dbd81e616bc0e64db78b8e01a40734da58b760f343b84d9f815e362e34985ee9af31c842f74d73818a35c626891449acb13c428c4d5f818a04626adc263267135462d681cc9a93205c3dc85f89a4303d46264d0f8d224ce265bc0f3039932860b08c9f8b5a072a606c57f09512f2e0a8851e978f148c6874b6d87160a6a182c30505352c56388871b0bdd2bd6062827694f7021c08e4a7181ea33e245fc5a1117d12e621b84b8947710dc7ac414780aa051a513c5f5267508a630182288e530f1c394499589de490a4c7c3a91f71251e1d38fae8967110c259474f80da448a0d0c06126ed04960d081248d771d3c35d446787aa119a45dc2d51175250e1d288b48f5f0eac3d7454f80de153a42fc43927110dde0208376897f01b442f43098c2612fa094c309025109a630a826891e7169493f45c988aa1722476c0832255239e02b8fe2917f1d4424c848b204a4b8245dc3cb0d26085c96148b58b224cd2459c591277a4cd20a9c153037d1bc61d581510de20c6244cc2132355223e2d983c70ed522161ce83ce9067163c95045f98b2217e2416cd731ae21622414c1cd0ab6046a3d4c3c30f51209e232858d0ad5207e2b685770fb71bac85147d782ea0f141a347af8dca1d723cec52b1f9d1e1626c81188efb04643cf87a10f8620e475381cc8d6719f43b0462d829606fa2fcc0c30369170e2d7876b0ece0ed43458eef0399149e1b5874889fb1c4c83f44c1879a45a225fc04f0522081a251c49109461622255c60f058d07460e883cb0211) (ReplayFast.packedGroup 6 0x359c7bc82ef0bf2337a177c3a105dd1e2e12b80c1074216843b0875f0cd609dc3f5878b106634143718d18916b455c73d88b49f87167437c4bf5874a06743dc87e70f4e06c44f5c2f304e504ee09d81de93cf205444242d985960d7c1c5889882772fd45918fc31a36345c1d2819d13d6279c0558c5d090a324c16d8355076e4af440a881710361fec3dc87a3254206c42b18135026e04ec2e5825704b20dac67b84d7023a0464043805d03321e040ac87e10662216c317820e854f095c1dc82a70f4e082416c87d6a5eb0d545df52db849609441b9874aa59b0b9c44c52bf89e613c417552bd876e2212177c7b70f7a172c3f482ee86e7012493042ef86e60bbc13952b38ea61c5c37b876b056215f41cb82e91b161d143048748855b1c5c37b82c506910aa6156837105510ea63068296866b171c07386ff05760ea419a51c989ca001240cc81910b5471e8e486ad238d4abe30486fa903320641e752a98746163c09e81b2a54f42dc27291c299430efc65047f98ba61bd23ddc4d718990bfe3dd87f905fd416e0b085ad066a416c0e54301879e4a9c18052a38c121bd27bfd2cd060539a6011801d1cd11b4e37385ee8d9f009400b80de8b8b1b4c2e286ce9e1b3e3c786810f2029362e3488d8a96db138c66280e316da3dfa94ed0351f46043c797529b820a00b47ff893101e6270294cd3c523894a5e2718cc51efd4a36013801901b932ae26b84db195549fe1db83cea4f703840df4e2b8b5e03cc26b8e2aa4e703cc67a524387d64bf28d5c1eb03d20b2a8bfc10525ed45ae03890c6a2d3184c340515f8b360fac28c418181e6135c748915c82ff06040bf802ca2bb0efc6de5159809a013c18d512b87564472865c59b266d41ee83d85cc96db432c56380c317ad27564ea8b6d021e044c7bf51078b421d843388dc0a19703048bf47f5878e1fd27f6c2571fd9357e2688d5ea16f135c5ef40758496094c03a9304a017402c1388fdaa14b03c43be50a39cf609da607c6490cb21ad426d8c0ea0f700448d641838b72060c0ea4fed8d1a388a60ed0b71839145628a80929fc708241244fc397ea03045914f498f7a1fa413a4ec3822a3b0a4c7c633131d3a962688e9f81ea046214ac25f05aa0a5273fd287023939d61cf8fe29c671a6c3234e2b877e20a270bc07100ea0b226e0c7510b8e039c2dd863b05c5367e7f6832b1f851b6627a870f0db239026b7c5b724013406170834696db3b047a48115200927567608eb102223bea4d5c6f3062d200e5a18802931f18d43b84861826a066240fc2e10e2e0d22404c659049d1f9627c9308881b1a3420646f19f023bf408790068dd3094c12586d180ea43d22d1c0752149162e68b84858e2e171a1d4c15909810dbe073868b0555080609a8200869703cc2d78828866f220c368429181ce389c34580e90555080605a81b0829b2bac1cf8e7482931bac0a8831a81770e9c5b68314815702ac05d82010dca052447986e5029a2fdc59280c107561ebc3af866b0b1616847fd8cdf0f7a20ec6b88cf8829308041d580ab0dca0da419b81490b4a49ec0df82910ec50cde05580bb0402053459286e510c2337c1cf85f90f7a20ec06183690f061ebc682866b09b212141f08faf197905361d586e506d21ebc3af856d0b4248040a693b50e95053637283ab0ebe16842b6920109c60f2c3b587150d221a4c2c5856f0f5e23cc3c18369029a19e483d8e33220e27544ef89ab138206741cf84d709d6030c2fc84650b5635bc4044201817602ac1b48d1b079608041708e170e2e0d2c0ba81de8403324c1db82010752052419b8bf506de33dc26b81d71a022e7219bc20102920ea464983b71a3602ec06d81d719ba2e7467b8dbd01e6119426885af0f921e8c4258119099202d434581bf0ada480215ec2d52551080664983b70176346c1e589ed13d202ac1b48b23073e0af45fa80c1066e1e843e28cf71b7a2e7407385c70d22135c27e8119040203a4713433797ea03044f689e906d21ee43f3912b0bf220cc9508cdd1a06162c375881f0a3e147418d861909e207bc13a82730cd6095468784fd1b3d0c1e34980ae857b02ec68d89ed13d202ac85181df07960cdc1b482bd0dd208140a68306857b0f2c0d280e70d261a4471540bb81560da405d82e1057a1b941d586f1131e0c6418b813503ce168c4f88b25186234141cf858f03661ef43f487af0ebe19ac30985a119be030c9398ea517ed168e38b86fd0ebd0af668d8c2f078e1ca438b83b91a1a0d2c1a4817504122e740788e850f921fcc156868b0ded02ee05580bb057a0b9637288f2857b02ec0a483a91c0e02ac68d8c93185e0b945fa839d04ae0dbc0eb8b9d01e20af43cf87e502321ac48ab436f816a03140df85a319b90b9661781490752381c1b480db040a33740eb8b9d01e20b94335867f0cbe37043758d030efa02d40df856d262a0e0c86542e582920ea406d8cdd185e075c5ce80f109b2324c70383691b821bac68182e5016a04643be879f0f461a8c3e187ef10360aac0e382ad06de3a7a172c3a905ca4a626e0c1f924f50b961c590ca817702ac05d86e5075637045928c3105ca2fdc06087af0ebe19ac73f8ffa85cb27c44f786e506d21ebc4a386790ce60b942f7864f0e95370605d80ab0f5e37040ef5107920223f427e87670e86390431985eea0f7)) (q (ReplayFast.packedGroup 6 0x32423ddc2e906910b0e5ce8ca11a19088e16a825f256e2e0414986730cf2079c3a882c3072e12e4111474385aa084c1e192c28b9f2b840618c428acf0f242f185e90d2a46aa022c25f05aa084c1b087a9008a1acc870404583f6011412444b98bd600ac1754223842e089c11185ef0daa1b143a14495852a1d7497081fd0d823f0a0b6c3a3255233320b4cf59173d00260b6800902d10c0616d835506010cd60018d1b164a30c41e2833519bd0f161d786b286df4ab49544335873e030c2fc84d90f7a1e8c538811886670d84291822d04e50cb658a874884e71c743a442598b3a2e9a0b2c46509a2132209dc13d1efd000e001813b04e609640558bb3158e0e8c0b28b37196e1f143e187b9102a4aa45f383bb01562ecc1e7835325ea30945f9416581562ecc56383a312a625541b780e70b8e1a441968bbf076e0f3c40b87b90bf22f5c0b28bf284b3000c5fb417786aa316a0bac3b7192905ce0508198822f1f0c4f3400384e604ec001811703bd04de40a83552579045e08b80ab15c223f4480813715d60edc1aa8885102a206c3fd87a3164a039c2e38b0b0d221bfc42d8159098203a46af8b01164205963c584fc826f23f41098b250ace2db208bc0ab15c2045c57583b705b60d5495e88150ff60cd45924117981e2c92001c2730006045c0ef813701c6030494b41378792038c060829f026e039c66284e305760adc3498f751c4e05cc2608f55031a3e8c75c8033029a05dc97c8f9c829b10b43188896826f02ac62f8137076e0e941aa88b319bd04de060814d18f21ef4336883b1751045e0ef81750276000c0608273053e02ac24a8d190b8e1bfc64883b702ca0d4c6fe888501d2206c3d18119022e32ac20d87bb01820e941db8885102e1ee40d88033102a1fec16d83c510b604dc19981e504b2017c04987910f1e144434e85cf041d05962e386ff0156316c1db8355110a3de440a87fb10b605640b284c0892b06942d080c10ea202ac3c5836b092a16ec07385c7254a1a4c348870d0bde009400b896d12fe03741aa8f78892b0dac06080ab192a317c67c835509ae3de48e184e5094219648e3417583be09cc1e481a50276168400180c10ea205d468c85bb01ce171c15d86931c4e05cc0bb84c10e664be40c685d70d7a1b0c3ad84a30b121254246845b1956196c7a68fa31d723d547cb8fa500ba12e20bac1a504e604ec2d0800301821d44055836b0f1605d444585bb01ce171c95282bb056e1a4427e84c103ce26fc4b6897f031a093c26b83550cb213947c7488b86d603040558c9518be33e41aa83b709ae22147c7881709ca1ee47d788330dc634120bac13b0f1609cc946817501ce171c3868d8b004a005c06e478b8b421e2a0bac13b0b42000c06083a50156325462f8355076e221440b87b9106606c468281350dc6147c253875a82cb46b40e7804d008a0662001c0c1180e000c07192968007301c07180c104e6077c1098321053e07046078cc509c63dd468c817506be148c8de8f5f1f1e01ac10587df0fc24bcc995906902ca3d5400181931f463ae444588811f3a106c7674c0784e604ec0ef85a1180e0d7c0d282130ea234643eb85bb01ce171c0f6837b254a448a1b9c24b06e60942612c717183b1b8c3a24c0f81ce0aec0ba84c0980f12144f889ef06c2084c0ba87d7237a0dec5fac71b0ec12f7e35e872e975331e464087f18b2235c2139c27303bd1e2e33b86e10eb51d862d087610ebe19c433b905c85e318dc2f7427384e62ea41dc80ab17662b1c16b8bf706de41ac178881510362f7c85b80bd0fde1e8c07a868d02360aa43c5836b17e51e2e1048087216e4a9c8e18fff04a2073c22590cd253247022b3c1a506be1f5c1bd910686df4bd4196c48517e50bc61398ba9077241ac40d8bdf216e1e8c74f42ef8dc61d2a148c6e30eb509ce05582d705de09cc5708ad504ae0ee41538885052220546fe87ef01d20dba153c3551642121457542918772095c0558ae10742382c7078885102a205c3f785cb05b62bac0ba8e79054d09ce17782d7027602ac060829118020ee412b827306a637f4196888501d2205440d87ef0f46159c15542738156300462d80e70d16348412b83b901820e940558273055620cc7fd87f118aa1f9c37182770cd61d6a148c2ef05ae04ec14882f11bfa03a43c5835f1c0d1e2e06083a50fd6206c3d18c1c85e31e2c0608f7917ea0bc47034bf581821e2c7bc80e30b420e943f5881710361ee443d8833184a039c3458c2d0dc61d2c3ad866b181d1fae1e7878b86aa30b42428c0685230a441dc835304ae0e941e28817079d0f1606087b917ea158c950429185de0b5c148427384ae03041d287b70f7a1fbc3d187e90232045c13982770d4a021c0f78fe305510bc60ba907b09810a461dc825701820e940ce8291254206c42b18bf5102e0bc41e7429184ae0f343db87bd0fde1fa414882731b4e0bd41798e0f0b950bbe0558c5f02760bbc1b58d1883070f140c142ef964a30c4060819d05ae095c1dc87eb0b421e2c7f38e7b1ace0bbc7bc4fe78772095c060819d07424a840d8856317ea205c97b82f185ea0bc47f38272a5ef0ee44424e7b818206741d080ab0f7a1ee43f4881704ee09cc335875b1a321b8c4378da705ea22126d3d0751b4e0bba437c04d10de4e3a3f5c3b904ae03040ce83a101c6) (q (ReplayFast.packedGroup 6 0x1c5c37b83610dfa036c1e382b702be07b41bd8287256606fc49889c1016a0faa06dc00305ae0eb4144804916861bdc51687170dfa0d843bc80ab050e06fc06d80b505160a0c2dc8cc509c6454c08c80051f7a30bc3cf82f50f8633b45a847758d4e1a8c822475d98ba30bc1dc839b027504b619f812c8d8b0edc09d42b380f20acc0c246b3a54a378c2c441638156058c62e467d821216e22e7c6790dc21d722dccb4309c6331480a424b84960924050865a8b170dac96d44af85ee0bd4840449581820fae1dd8e9a825b04b419ec6c505d50cce16d83bf20b50cb61b5874a8607167428c415382de4b3206ac59f075a03540a94301818639fc2fc42ab81e220a2126d31d02c905d62dc934a817f0b6c05f4049809234620b4c28b037d012600180ab18be27c44f7816906a60d5464a8d1b11e6454c37086d5009219cc19e85ee80930ec412c8d0522a619ac47986e113de27c40558bf702ea30c416b83b900921d8466f80c5095d05d65fb83b104b234148a9866b11e61b844f789f104260f0c155868319be197c13380c505a603a40eb8b9f07761df20b4c0ab18be0e6c4f789f10006346c1d888f322a61b2c37086d506660c0c6188169078a097c3398cdf0bde13643278217065a05d464a83cf0602206c0f787a30526093405a8a7a82d30ec48a988f30156317c1cd89ef13e205a436a86e10ea20fac024876086070ccc1d882591a0a454c33588f30daa1b8436585a50156317c1cd89ef13e20ee41e788170fce1fdc24a83c50ce6337c2f7832d192a0b6c1818135037e02d4257c1d7214a2e7a196c64f06c20cb224ad1530cd623cc37086cb076216944f789f118be2fdc8ab80b5018a06fc66f81350ec20c0c02482db19290cce0558c5f07360ccc0b4c175079e20543e181d702d10cce055833305aa2fdc8a9866b18be0e6c4f789f1095e0dc424a82ab107a337c3f68af4895f02ac1998c5f07360f3c40b8839092b0b545fb83b104b234148a9866b13de27c467c82ab19be16346b9433391e61b2c8a983b10b4a317c1cd8c3105ae0ee414583cf037e205c09a87f706060b6c1998c9487d70f0c109836100920dcc72793b505950cf658a82a68667454c47983b10b4a1d441b081a305ae0a1413e828b037e064c0c382870666201419e428786c2061c143874887c319047dd43c984ae0e843d342ab86d60ec43b08bf5054f193c3a4428983ae000a024c3610c9e086c128824b0092081a143c22d069909563608d8a8007000c0ef41fb97b236f20b6c3af26ad058e1cd8b5f19ee2e746498dbd020f0d546f240ff804a007c8bf404585aa0f2c12f82130f521d0c38b836102be0d340f680791caa011205cc68b0e85011616a83cb04be084c3d4836102be0d341bd82e900f2362c86381fd0525000e0558003008a02e43a983cb034a058c07f85c7034a0b541e5825f0ea6345c1d78397079212544f2890081ff1d4c1e581a502c6039c34885c71176097c242870d01fe041c2f741638f4a0ebc4f4410793da12e41d7839681ff0b540fe865506d6092c12982c5031a130205cc003017203fc083415f86c20d22083c3af164503fe0ef800301720ebc0558c5d0006011405c80ff075e162c7038d1706f216ec98a876b0c761bfc1d7839905a20dac6498355027605642608d0d238a14b48bd91c081ff02e400183af0156317405c8003075e041c07f815f185d03fe05c800305120a1c0228379075e0e6405580ff1a2d041e00180b9075e19f207fc5bb0ed61bfc98a84850e1a0dac70380690baa11a407f86fb1f5e1394256939d0026004408384c102b2324c09dc355103103fe2cd84b107d612ba05cc1df01fe2c84001813b0d6603fc56a8045090a02e209dcb2301ff077c1cf8045000602ac09d81631802173c07f8c4282c70e7c0b18c150f72205c1cf82551859058e1dc8163073e0cd42ce816d0f7a1ee43d18817079e0d540fd8c7901863a9464041fb8f7a1e8c2428cdb018607ea0b1c163185d09562428e070fd5058e2c5815f87720e7c6498355079e352466e413b800604ec35980ab18b904ee00186b3185e0114001813b01561acc703839f19261dd440a88170fde1fec3dc92a9103a340a09dc045000612143598d16817f0e8c09d92a8817301140558ae1054e2bac58084d907360ee41e7881b0f4620543fd87ef11fe23ec1e681a50ea60b441b580e70b8e096458c868b0dfe1c34589885b02b2058c0af84c101d21e1408d82ab017e02e428a825508360f841cb84e705d6481400a83f681ff03fc2fc49018ce619e46bc4335879a1d4c0d287a5066a4b8247ec023003a041a445c71526951c1641a8704903b166c1de85bb079a06943a980e70b8e1a2c37f885b02b2130407482ab04aa0e5c95f930900d11dd61aa83ce8cfb162c02243eb87d613921e4c4b904be452c07385c70d221b142f782eb103a07f4011801501be0a4a19ac6731b8107ee7528cf482ab055428e40ff8f7a1e8c7528c4c808b000c19a8d191a3602ac62f8b2503f61edc3e18045192a05d41aa80fe808b0b544f789f104be084c3d48361008a03a45cf83bb0ee907ee1d780ab18be0e8c95485f91a0a19f466f40ff8156317c1d193bc808b06941d7875104be0f241cb82d50f520114173829303f603fa3bac1cd038e16b40ac8bc68d8f1b1c27b82ea8cfb19f43ba417782ee) (ReplayFast.packedGroup 6 0x8dc112823f03ce21ac7128de71c22279c71a8e210c4a32cc7188757043e38549ad88651c5218ec2f28e2d13d31aa470e49e78c4a192c9ad85f71c5238544ef85e51c42387438189e58d52386431e8e2c93bf1d5c3aa81e707ae18642f749c18c4618946f849bf9cce395c2118d4693574e5c26e93ae932b185445949818bee108496c497f8c4a192a022c3bb07360b6c1e78045102925be07c8fec92db0eac2cb911c871b0e341c383468a7f14fc76747ad8f5a419a4aac63120a10a8602182a08b8b010c28082f70b8a4cba4a9c003154524c678485011e250dbe1b783ce92033bdc20f8ef891ff16c47b748fb8b361462024c0491549220e021932f25ae0fa22e2c8830b8922d62ca93610b8122ce2c99290863b0e9c0fc831c90eb4c8433f875710e9216e1e58768903f18dc986481d8ce24ce240cc0f91ddd200e1d181b286bb0d7440f47fd86d63eba2e7c3af0b9d1fee1df8dee82a70d7c0a947f784ce343a114c03f04511fae01a80048f0b3c642198f348efb0e940da475d82fa4e920a4c3690291014630580508e4f18541fe470181e23a3237ec01b0022037237ac6450bdd16e62cf8f190b723cd2369c3ab0ec51b061c18379062d1a16011801501c119f627981848c5b10ec918405180a24e72315c39f0369167e2cf92370846494a2dcc4211e49167e217843b2449162e8ac910089c705f468044b98c164e72254c3a511650eb61d592ed0ec50bfe0f382fe8743030c55643318ba61a12184c4f50e3e152a17fc1e904910b3e3dc8942858f491c931842f1e5d0b0e30883f4857f0e7c1ce8aca855b03140608ab085430c9c0f941cf839e0662144c1e703da0a22148c07900e20662145c1f927010a262f685db13550a1e7c08271225909f68bc832721a909563158538845f405c787810f1f21088e9548203a73232820eac01d0022055a022c3c1033e01120bcc6d70da505de2ce829082d3031c3368f491285058e063866d116904b60d2812d03a9036e2ce84890ebd01d609e82ff255101163e187fb0b96071c1508330800702ac024800303460a240b1817900ea0ec447991530c1e088c117804502ee1d4c101829f079603fc3b48169072e097c15f80db0516403c7f5841b014218bc7608061041e1f849958093005e00d49308fda840716941d88803032a080a117c75302120f2c07f822f0ed105e60558003008a345c47991530c1e01243a983c703460ec43d285a502c60a241af8255042609f400691bd0e021eec6c581791caa1ea213ec35f0c1e1c9c390824b0df20c2431642558092000c144804502c6345c479915306be16941d8810916860a2c0508255001a197c4c293850436094212ac60f078e1c9c39089850df24c54806814b0aee1aac35381bf0a3640149b49008845f0b041cb8169897209520b1c0ab000601d447991530c1e0ec402281a300921d4c111816307961e943b482b1072e1b044f28d8a82c7000c47991530c1e0ec414481a300921d4c16b83c502d209f40b181950df21b041cb83c702ee19f2111c00300ea0ec414488f3008a454c30786bd0df216940a58203837e02d45cd83eb19e9058e0a5816882bf1a4c39940dba4e62e6a048c6170de901fe2cf899480eb345c022c2890006012406d8075079603fc02282e511e61b8436a807f0ed21a443498d8b0122009c00c802b12de0dac94d810506aa057c4c0407f8006011447986d50dc2454c02482e500ea0f2c16880db0e2e1c4c39d873900fe0284128822f02c60b1c167828682c723cc39c873b0e2e454c1d882e504a2094c117830904460a1a03fc4e519564c348f691c323be47bc2158c6d06aa30e2022c07500fe036c022816302bf0d8410987010f510116055804900ea0f2c03f876901b60a24162836b008a149c32c84e5195647dc8e191770652324a022c36b07961da416280ff008a0ab41a682e902f2162c0828655004e362a03fc0490e2e058a03ac07f0156012400180db11e6454c03a85270512042406d865916860a2a03ac6d50dc216941d887170e261cec39c8075061206fc0c98ff104a219cc04890f480ff036c144815f04060b0c649836b09c63ffc807832906563fac7e2807f054e4c12161c0db05120d8408492cb05171394655900484070a2406d80490e2e1c5464982c3015634340af8c2f02120dac7ff87c70ffa1f243f986ff200e080c7f583270eb9080e1de82091dca080c2969002850f1c4c38683cb0ea60b941d0413b91ce081c30984a881b7012414383cb01b6000c055813b0ed20ac414583cb03461d4c1d888f30dc21b543d283970972362a0b1c28902c504ee0558049050e0f2c16882d501b60a2400187530dfe1c34389813b02c60e860d183b10b4a23cc37087a50ec2383419e81290046005493d413b926225544c089df12de0eec0b083a1027504b60968396850f0a1c1d6828b06d6000c16b91530ce64e143a442c38586324a271c28902110eb61b582d701b60a240018049050e1d9c3b485b703a22d0c14583c502d216e466284e3030e40ec81a8fcd0a5e0cac644428b8512036c0b1428785ae036c00180490e1a1c4c143836b075a173c47991530ce605a40488739050a064c87a824e850f012438a80db0512324c686828702c22e72143c0db19261bfc055875c82d30eb42d2816922a5057e61780f11739036e02480030512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x368c019897d1299015e217806313be18743a98057112e10bc0198db31b621c0c6dd863b0d5236e202bc42f13be187402b8a2700661f646d9828309361c0c8808dbb1b0618ec0ad8db8944f10bc0318753112f225404988970be61e3c6f98fb50d1a0a7c34d897d1d39262e21783ff13be187430c80570c9208ec3aa875107fa4e5c37d845f03f20c4c24d84990fb2253444b829f05ad25366ff88638be622523ecc0310066356236fc5510476192412882a31a5a08ec4ef8d4308561c0c6a9863b13ce35322a8c61907ae08ec32482a30eae16141ca857b071215cc1c781e70aa234b469f83e10692354c194857b0c32079c1eb85730eae16141ca83e10ea61b7a2a8c2a30476192412889df07be25f42a88df11cd601842f986a11cda18ec3ec8e708aa3277c30c83d70eae16141ca857b0ae6079c1f0863d0aa23ab435080c88aa3277c31e83df0aa23a7470185f300c21f6620c844310c5154630c83df0d421aa456a8e7727424dd43f08d7b265600c474383fb88862202151c23b0546094471f897d0d5a390a151c2391c21002611d85510472002469b8de91c7e37140308625054639241fd87d91c6e21f643e85f70c9521f6438932b08111f6611d8d37047238fc1fd86250eae16141ca857b0ae6079c1eb861907c238ec3ec886b1be6418471e47d98af6079c1eb85730eae16141ca861907c238ec11d8d37047238fc1fd862510fa391c3ec828526b6390a43ec87f1c791f662bd81e707ae15cc3ab8585072a18641f08e3b1fe236b401993c51c790fee21d842f1c6e38ec32089de854708ec0048d371bd201846e28551047238fc99f87e10d3a4cac43582a307f6289c7238ff1269e36b2151c5510472002471f823b1a6e0a1472182a307f7110c71e42a38dfe262c15186a11c89085601885f3129900262a8823904761d5c3aa81e7042a1bfc3ec8ab11bf6373c03083290c5e4e843ef87e125e64cac5708e57006e024c20d89bf07b2223417683fb10fa07f400485ee90fb49841038e970ba621f4292930c87f700440298db507f614e2570c2391bf64e843f0932b0fbe4bcc19486ff13be002447382ed1119002611c8dfb00c21d4c14182d51aee00c4408808d0836043c6ce8e33021201f40e090730a4a0022558c551042a2ac44be91f112fa1f6403093a10fc24cac350888d05da2b842048e5a95c325f447382831af620442218e8695ab37d46f68df1033637fa558c2150aa21f64310897d156237fc6df8e030be62b84325886b1be612fc56a4ae1885e2b561518df092fb1d5c3a8897c956301849c8869d10d61f849958621111a0bb45588419012620449ad85f1005e081c14282831af52ac603093910fc24cac2048443085e218a151c7570ea60a8a431ce631ca63a2c31e89de8fb308e411d8d471a5a34ac3ec89e71a9a18f469f88630856350a4f3c7570ea21a846a5897d850a45a23ecd33f0d3a21ac11d87570eaa1d4c0f389df1a76260469f83d90bde184c6a586a10d2a353210ac551047208ec4be82151a8e34b46958d530c4a3d84320869d13be21ac69d87d91a8508561ec87570b0a0e542bd857303ce08546fd8dbf1c12017c32083e113be185c6f68e05081237e456a8790842b018410a861d0c823a646eb8f610fc21a74995886b13ce110c74744098876102210ac06107b21d5c3aa81e713be17bc2f8861715622b843128061042a192c6e48dd51b9a2b544364ae19562395c74b803701261e447418ad5a5ba217a558cab11cae10e47414ab1888610ec729497d8aa208e41c78389068e08ec4be89df13e20d5c5708ab11a8e34b488b8d3a95632b8456a8ab095c31d543a98dcf1bae372c6e489c10e6e1494205935913012b561938ad510ba3d847334ad58eaa1d4c3ef87e125e64cac9a080930a4a00dc39b8e5e956337ec6f88ded13db17dc01b889492fb08ec1ab8551047218744be8dfb1a5a36fc6f8842f156227b43c74ab1885e20440498d6100660a0c6d18ff11c0a32cc43589ed9be627b24bec61d04760d5c2a8823912fa18ec74c8d531bae39c42178f610fc21a74995886b13cf20440498cb31afe00cc75782831fe236ea4bec55104720e3c1c4834712fa0c9c6e786a71ba525f63a98751193515461c78389068e08ec2bd858103ce094430689e712fa193c31b85511c6a0e241c783471c2238643a98ab11b7e0cac2988c8e9563370c1948531191529ee1948751192d25f60f3838f07120d1c11d82510c1a279c3ab875513be25f42f7498b9bd2371471d88631c9125f61ec838f07120d1c4be8d371bd2371471e8e3b14f638da4bec57b0b020f642a8898b1b7e37c46fc8e090a560cac4be498b87b227c44c58dd71b9a1c0c6e5498b8ea60c9c4c54a7b806e4f124f8c9f11a86398c2118e5293e327c469d842d1c9927c620f84391a7d279e3ab87550af61d4c31a8737264a17ba11dc23713ce106c4f8823b18d629ec70c423b831a27c44f3823b046e089411f8ab10af616042a889c1071e0e241a3841b14e229ec73193971c7637c46e58e71064e14bc29c8c8b1b5e145c3a34ab1831a279c20d857b0b024f0253dc42b1c4129c653884210856394a538ce63086e39324f8c237047e38924f3c23f046e279c71249eda0c237e24f3c225047608dc4f689e693df19042a2873693db379c34e8e111ec206346e149e78476) (ReplayFast.packedGroup 6 0x6b470e40538d5238b2027c001005e277c321821b042e1d5c3aa861907ae40dc2178623044221ac6f987ab0a4a38d471684bf20e2370c7fc8d8c805f27b400082211c2900263aa87530c860d1439b4001800208d46f3823b0012000411a8d34801300bc027869d10d60024000823500f210bc70a8053012d01e60178009085e013c34e886b0fc24cac000823500f2025e8ad8e308013013c34e886b0fc24cac3ee92dd005e000411a8009012e03f44ef40098012025e04b8e151c42217c71840978eaa1d4418686170df613ec70a85f708764302004c4cd001201e404b400980f218940928009088a3862092c1430836192a004c61907260e042b98581272e4d9428e8299001103f64f28e1c809f00bc0008235009e110c71040978be617d47508e7d033639ba027c02f000208d4027809680a700dc02940978c4a018443e8e1480a717dc3aa8751061a185c37d84fb07ce4b1c4bf404f805e000411e823513be013c31e86a71c59013e02989df05be0a7c3aa87511c32456c718830d01221cec02740798c321d543a8830d0df6145c6d484b31c41014e4ef886b1be6014c716863d0c76386471a876d1c41014e0d08d8d13d221c4995886b0c4a014c4088d6880a737cc30c93750152388470c906107ca01e46e1404f8ea638ca017c001047a08d471240098616239a000c23b00120a8c000809703fe09446fd802f0e9215ec09281e70ae61d5c2c28395009e395c1eb83e11cce05fc0278e5713be18ec74a857b024a079c2b987570b0a0e541eb83e11cce1c6458a823b00a6056c6ce8079024e11e2029ce8302b636746da8033029a0a7c0e78492809f049411d83df006e014c0278e8311021e4496e820d1d2617f40a380fd1fe236d2106c7570ea20a143438ff108de3f446da404f84760f7c029804f12fa3a4a029c41b1bbe26fa027ce970c0204941c0838f028e013c0c38318809f19ac74b83df0b0a15cc2c0820700a6013c6da85211aee12c417c850708fe30fa0a3c03700c20a0c6bb847f27263eca092c06104761d543a985d30c2e186472b8037028e399c4df8631024a4eb419087370a4a0cec74141478ffa377a092c037263100be0ff8001054600243aa8753005e04940a385450e59051e1068dfa824b07fc000802f13be37ec11d8e67137e08443aa87530e5a1cbc2928321024900be04b800103fe37ec030823b04a200243a9861d0bc2174c10886410c76399c74a802f0e620c849d687e12656051c6bb881102ff10b474141479d2a399c11d81471b3a056c20d8429137e4d947394147809e079c03c80a9005a05fc7e9402f8a4a3a0c216833b02b600bc01b80310066367472b8d771b6a01e414181472359084600081ff1bf60a8c106c389071e0d2453d8e9883ff025c151823903fe193c31a8651041a1d4465f420d83ce183402b8e19071e0e241a4842d1d1e29ec6fc41ff83ce183402b8239012e1d5c3aa89df0bde38643a88e15084607fc3a989f683ff19644cf4125a2c6255204bc0010476351c11c8d3480af1d5c3aa83d905e10006151800904760e241c7864904a2015c04b8d2d1a7617dc0928d3f03fe00040338d27019e0d246a98329041a25fc20d89e70a263532106c23b1aa617dc31287550ea221b443592dd0d3a221c106829f1ff214943848d430d7210dc14e8d4f07ce34a430b858a83ff08ec0928d3f0c4a1d543a981ff10d61a749c893ad1aa60c844f741ff8476087c6a14125847626042fb842100de10646a983d10c4a078c68f81590e9a1d4c436886b10e24b7434e8df3041e4eb4205928b053e0c8419185250b561a7c6a6815b097a1a3c69385d100f217341f284ed1a46028c01e878107ce3ecc2c68827101a04941bb86ba812f015c11d864904a20a8c004809713da10bc3118ded03fe397c108842f00c6188c3a9886b0d3a37cc10793ad08160a7c19085250d3e39740ad8ff91b2507fe9d08ff70429025e02b823b0c920944151800903ce07fc6f68061012e4e8434e886b042a110c72942158c4a08469ad897d1cb5025e72687550ea6397c04b85450c82377c2f8873708360c8410841ff854600242fb843b03fe0fec10a92dd10da192c4bf89c1019e382210ac2a303fe10ec2fb8331265621c44bf821486630a8c0ff833104290fee21d85f70c42192c436886b25ba1a749d082159c0a217c6fc41ff887617dc01b87570eaa1d4430b83fb0c42192c436886b10e24b7434e932b21823ecc9d084fb08de1bec0ff81f90d0e37fc10a80931ac201748808d8887f7185c21d85f70eae16143aa83950af615cc0f383fb07b217bc1f0861d0c9621c499585508b1713ec18986fa87f710ec2fb80371be225fc438932b07f6398a2a8ce090663018420440978eae16141ca857b0ae6397c72683d907c1015e151823b0c9209442a886df00ae025c19885f30bea25f475043318062225202bc0570a2e262a04bc23b0c92094404b89df0ea217cc2fa8d7d1d420a0c2538330812f0a8c11d864904a2154436f80570b1610bc03183ff13be18740048753083208444bf832110d621c434e8df32656083c2058fb5012e03d429286470e961cc2323c6471afe368403c90b08b1710bc4ef8df90e0600c46b0828311ce3fc4702887f10d637cc3b68e090c76380c83886a91b1237d424d858a8e07253444a82850bea3fc4702405780ae)) (q (ReplayFast.packedGroup 6 0x460a271d0df065242ea25fc003119510463af856d0aea1dac3d28474881317dc0308409082225fa25ec3af02da173c970867307b10f6e31d92e10cbe0f6a255c717111d127603e90728927197c31e83d8824b200418886fa80bb01740188124875b16c404a401980320eb206dc01901b505e600c8178891300643b044838032362a23dc0191c1911e600c8d7888eb006427e4419803212aa1fdc01916290f9e00c92fe87cb006480943e1803243121eec01909110f6e00c85a687b300642f7402d803200b21ebc79b0bba11b21cad2d500224d321c7c5b70e2a1d9a1c4c04b07ed0dde312853886bb0c9c3d6433b80c610b442a43318792205a192c38b06fa0c52191c323064a3e8c23a8f98864b11ec23f9230864749947d3847724710c661ad91e6861b16cc3b342f1878e4c52126c24d1b79058e1d2816285573a440e642a3875e4b8210cc3cd05a108461e082aa83ff4aa44238508837f03e471141ad899e45120adc3b1037d01ce2d0912a805f167428d402b86ce07e418d401980320842013c6eb179500861e3835c80330064017830d0546009c2cb82190bce1764010837f06324b8434182d5277e4f5c46f4021861a056c0134019861a00ac26e8027043200642cb85e70042056c1c3857d06fe4b1418c92e100e606b43b593d705aa01a20d6c1a3034a274c4dc89412786243a0adc751035900663a8801921b606b2015c30d004e165c10c802f0bc21764015801909c2196c0ff896d078a265c4b0894913460bc40ad88ef02ae4a3409e80c11aad0c66010801921b60642186c02705be00bc4d183d907ae028422d402791b200bc4cf801913fa0bc4013802f061a16cc2e0859501be164c1ec83d708b6272c48589b513b6135c0618f971f46140c0c98f54861b0bc43a98021035a4b144e5899f034a006401384dd01be24ec4da80f31aaa030c48542f1834616640ad421987ae0f640bf802f05e216fc18c830d034a086218cc02f05e20c641ec83d7064636446ca8d9b1b32188c2fb81a30646069448f83bb063223bc1cf899311de069448f83d91b2a0f5c6c888b91b7a0c943e28d810f72061c0d98d850b1e4482191c5bf06190c662df8021258a0c360ad89a2861716c42a342f1805e267c4d182df8b2e4552151c4dd1171050e0a191e0829b16c42a440fda3ca44a41388f7c805f05340cb82a3005e05341ec80fd05be38e471d81ad04210b7e16f824507ae107c8df42df87ae0b7c20f842b24110b7e1ec83d7242610dc90140fd87b20f5c16f82f101fa478c21b91ce81fb0f6411b822b061610dc8a791a1031a064c87e9095064e03f417a862686170f641eb9143244e46340c6819321d20c2c84442f187ae107c21591d5045606348c990ef032618c4296853921190b7e1eb8245047e08cc16f841f22e618c40c690cf0a5a064c29c907685bf0f641eb91cf22520634868819320f2048412082f522824ee2151c02f029a0f64151841f086e10c4924824523bd0a8e017814d05460f641eb8245239e10948e842a387b20f5c1519227087a488a151c42b084a48ca14cc597047716c42e0414b864e0634876402f87ae0b7c017814d0476091414c402f829a0a8c1238233048a0b7c8e29179005e1f3c34e9067031a09f2017c3d7029a0a8c12291d3047e44b4021802f23f617f412391c50bb217ac086824103ea4cbc0fb826b20fa3e048fe82ed251a454c0a586fa85470f5c20d82f107b2392c151402f883619ac1868319094200ba18cc3db063212741ee866b061a053419183310b12106c2a143318bce17643a88381072600047418681048a0a4a191c66b061a106c1ec83d714e20a8a18cc66b061a106c01742f187b20f5c5388e82805f176401782f0861b05341ec83d71c96091400542df829a0f6416f919f0456478216fc3d9029a0b7c0cb921085bf0f6416f914d029a47841229253031a064c87d909306173d84181d2930ffd0bc60d684e685bf106c0a683d907ae489411f92530866491c7318e61054706b42724299a3da10748e9423b847648c421092628477109c20e9236846b474c21191e084431c143ef421f8b3e10b42218439244d086e2db8588841b107c2158f1a83ff1b8c1eb83dd060505360ff841b029a139410642178b421d7a0a6c41b029a07fc27242118006233a0ffc3d707b227c40ff814d0422107c2168d390359085621b8f26842307fc0a683d707b227c41088d3d035908460ff814d07ae0f644f88e2f035907fe1eb83d913e207fc10681ad87b60f740d6420d87b20f5c1068f191e4a1074797420d87b20f5c1068429086a4892106c3d907ae48c4211924683ff0f641eb8e2f1a81073e23f8046835b16fc2de8588829b05341ec83d7035a3c542128f16835b10c420f8f22829b10e40a641a186b6138a0cdc0c3090505fe050845c82b71d4c2d992a4829b0f641eb843f085a488a0a3c50707d1050e8ff853121a9049e2e985dd0d050496087808c81fb0bd401f81f7048217fc91385e524b5025e025929480f3146c825851c80a716cc272404f8dd61d2a017c7570ea219fa000c02f009e00041108e18809f079c000804f0c26191411082271c4a38a43ab87530d421a54716404f8eae1d541ec86f4805f0004110823b1a6a000411082271c4a000411087570eaa188c217802f07ae186481b804f26b6014c3ab87511c52) (q (ReplayFast.packedGroup 6 0xfae0008de086df00046ed42e38ea20b8a1a4c39b0d8909ce1b18272866b0ebc19a40af8b6e02bc1338542862f16dc2a1876a85d30ba436442ff87960e5a01dc03b10462bca083c3bb020e3282144c6cb017d00a6465802911a103fe0ca851a802f12fc0ee801701fe0b5401481db126617441f589c281ff00a44fa80170796076c07f401783b600a414483c505ae005a144c0291206257449989ad03db03c40f4c4d903cf3f7c7f9402992da00a2012c3a70629007e4f9801f13f216c438a8348803f007c01489f2804313ac0ff401f93c227e448381e905fe0e9c0128937077616b400f81e70f6e1f0c65081cb130e0564010828883cf26c47f988d4803f27e417f83a711aa165401285b30bc6007c0f681e713e612ac1b489870b820c5c18a836f25f20d2426e873926ce087c4ce42ff93f225644f085b3120e079c4f984ab0292261c4ec858f090e26c44a187b70f86328417f44878b2a076c2e089c7126e133472c88d485ff076c49b426d833a205440b85cb0f7209b43be428983d207b40f3835b1a020de418a8151051100960d28024854b0a948bb426f818206c2012c753079a1e9200bc2ff06ca005c01284e301ba0bfc2578195031e121c1a985e303d217b40f38957130625c42e88903073a0edc95e82db1ac635a47b18f711ea2359c7ad84a9102e0cbc09e87a7135a3e244eb826f0b361ccc2778f8513c616c4251851a89c7077400144af86be0bfe2f185db03d2079c17f824a82b716940ad42ff93320bfc0c9818d095e07a40f384bf005212ac18d896d0e7213444c344af895e1ce40f4834d09a22622257c5e90bc607a42f681ed03ce0c6c3a2802913f223cc0ef87d70ace1cdc34b852512ea12bc8e5912505fa41d2257c4af03d2079c88a90a72266095482f44d189a213b427190cc89db0cbc276917089a3473427690de890f005c00f8025034603740c843498bd2178c3b583490ecd0dbe243893680530dbc01488d503b624dc1dd84d107360f3c1aa8987095627e2268c8150f8636f44e344879c56271a1b7c02912e50d261e586988407164c2e0402983ba00a208bc19f0b5e17f2080c4dd0b81026e0bb86e30932147a014c36b0406076c08088e111420d2404d85e3003e24940148921078a244406084d71ef23e3c49e82d709ba0f2c168891d0f3624b42008f8c8053238400b802901863fcc2c8846509a21ef441d84870cd605dc4948157027a3d4a080c1db0136080c080889d022e23021a4c017004a03741e286ce822f0e6c08b88a52166148c45784ab11b5045e2d783bb12de0f3c454881511b61f0c25583cb039622bc1688161118d040600f802503b60414101809b06d60eec1cd801702020f1406e836f069223d447281171b790dbe1dd85e303d2005c2f681ed04b205dc2f98c1d05de0de433581870c920d1c0e287370b664c5416f868b099a0f3c40d887b0d690d2600b802902ae0d2407989bb129e04f40608f5286933d2c7db80c1027a2542080c01f004a076c082820301360dac1dd8017005217ac0ab810106de23c2080c3bb0736067c2f7858d020223d42f085af1b7a11946c7901709fe3eda080c3bb07360d2408081fb110a253a2f7c8f903f626ea1b7c39b06de26a22f5c5e90bb609640bb83af0d05148e36586e3017e23121a4c3bb102a205c3e187b91b7a3fcc4d2410187760e6c85986e3079e205440b87c30f7236f495489ba81370d4c101859703d2079c08088e101360de412c875f12521b2c1aa8919073224b427581ff0aa624740f5c0a11011026e0f5835306aa24640f681e906920d1c0c681e903ce093c04d8739216507ae25583551231040610185eb03d616cc25593150d1604041aa83bb0a45040616f84cd09560d4c3e287c90f7221ec2f7817702020bba0f5c5eb04061d4400b802903ce009446d81eb21660f141d786e301be1e940ab85f5136e030c48645f59aae0bd46ae41eb83d60d544c441eb86a607a40f68347031a026e00f8025020a17a42f181e903d60bfc04d82d68bd7080c2f582df04060de412c83b50bea236c6de89ce8bd70de412c85ed005217ac27c859725c20e1c3a885e9004a16f42c4848d08d917d63e287b90bde12ac4ee92a9121917ae1bc825906a607a41cc85ef0f6e1f0c2f545ef86aa23ac954897a8bd707a41a98399076a0d54291c8af1b7a25da1ccc17d0a45080e101896903ba23a40ed8915115a0eec1cc85eb0f6d0e6645688331fe617d2101c5ef06a607a400b81ed04b24a0c2f9837907320ebc4748135128a076c0c38915115a07141a380c112d6257c10181b08bfb119440545f78dc64a422f7c5ef03b624522f7c1dd11d222b41dd839f0bde25141e290b912c517d64a283c512c517ce2cb81770dc6147c3a5851d038626322f7c1db122a22b41dd8885102a17ae3e18dbd12c9179e2db888a8bc323d407988e08bb30de41a345d1920603044ab433386aa0cca006c479001917363928520817f0d5405f45a7899e3d122cfc20d1e29162e00d801101bd009e0138873029113562d584d50802132a2c2d07d20a614b483c426784ce20722b9c7130d26216a2a8c159038d151630492e48a871c9438f83d88a4316dc3b341c58b2e16c42e081770dc622cc7548f6f00aa0712289c3ab0ebd14262d985970ed60f6c98a44fd90321dda0ffc58f027a07fa276c32b064e) (ReplayFast.packedGroup 6 0x1c5c1e583b103461d4417286c311e6454c36a86e1024e120c23d86f702520bac342815a8d870ec4479878b09121b5436147178b9e12f40b686c389061c4c42d44c98e1a120a13bc0c50cda09da18ec6c3025e13e2154c6790ce60f62126c09b05522c741268bef01820c745cb83bb0f010c760ed8d0c85530774686424d855234541e58d0d0136077458e839f2442155c688869119e21c5c0ed8475191a1ca45cb8655049a36f47158cd70f861d3440a8cb91d9e0f3c10f83530bd21d2a154cd151852026c68681db172e03c41dc81dd163a0e7c68884ab191a07a466b874d19721c7c67881090b5e3a6c34687771c5602d43e287c90f861ee43f9884b102a0aa426484cb079e0ca42b0842d085e0d540d99043208240f462c81350e26261439c831c836b0e8c0da47a787e6147a3d2c26903311e56001809a8e5b0ee439647358e6a2d02126c5b3240233c434580f30b5e09323c0ce9b19e11dfe0798b8a8ee736f45ee476f956a36f4584476d87762e62394c3bb0e511d8e3b087ce8e3f136c26b8ca88a2b1c7c9ce419b83361452007c19b001d1d860cd87728a23066c288473181861cc23a6c59509ba455239ac0f101e6306a398c0f102321e7c3d087c310723a9c380472d876e3012096ce1f025a23f41754729876e2d7204dc09b1535172e2d787288137026c0ee8a988137026c3988a3d0b961cb4527473195322a7c1e58a9d0e0b0ebc28445cb95322a7c2558a6106aa28241cf83b703b6287438283ce813728bc5048a99153e12ac53083b70b661cb45278355013628f41e592210d222a743b584750f1612a453e409b95322a7c2558a6106aa0b6c1cf819d076e095c25483cf14fa205440b85cb0f72158c9548803153a2a4409a809b05bd1cb654c896d15391ca634680f90eee4c742d3471f802a13e2102c36904091c1640a87c30eee2a1a1f6c3ed10991b1632086c48e070f6c24985468deb16dc1bc837f262a4c2400b46df8b6e13bc2ce87510eb64b84376837906fe005c98193148d9f18541fa46c98b3a0f743ad46c5a5f2033c03e84c08d7711d43b546b58e321c3c1ec44798b3a1d7c3ad837b0cee19c423c800d1f7e120a359c4f51c811a1e3a9931527ae0de417185890d031984970464b8cf21d8a313c0990059035e297922e8197150c00b85210796032a068c0d101ae00b20cdc19b0c4d191e02590b48c4f000c466451b865e1eca261c46907b112064c7865a87ab16c49a543d387ce00b41f9851a87a316b431342798ede14d20e3c2790a6d066e0ed819b038e266c49a88d309b61a044e241c783360f4c1ea81c7114622dc1dd88c309a616bc1e888dd0b661fd41e5920111620b4434584811191071e0ee84c30c96191c0e388148c8f0e7c49383bb03361acc1e789d10c8e16cc3fa896d12f20d544b341c783ba130c0cd86b3038e25e42558686838f077426189270776066c35986870f8632844de87ef071e0b4438a868b079607444ad80f10552071c197832706d64072261c19b0d660f4c1ea86870b661fd434088e312360e7c35a8815107e130c2d5892f071e0b4434583cb098e03d448946b5876e0f3c1aa893912da245a261c3d307aa131426180f50d16480448946b389b6135c4c8469fa61a41cc2e9801107f11a5e1fc84ae87a3230c1e888aa8c8f24e432389c88d0f24fc4e886818776191a33fc3f707ea00448b6464781e61a02161c3f5058618543ad448189864c7465043d181f21a02167c38706fe14220ecc3cb0a11066e0ed864709ba133416788a31246249c49c82cf127e066c47183d107a60f541d891530a1219ac1e5891301ea1a342638841107212042c6892b04b20762323c2cf03b624e416f893e8bfb165c2e042e185c20d6c39441d9926a076448242cf8c8e0f4c1ea867f05be133426e86870d2e22f446185af0bfa22ac1e592210a121a2c1d883af0986227c45382cf10811a5e07980f1134e256c0cd83cb11ee1a3e1d885088d0f0eec34089a71186192c0cdc3d107aa3fcc2c8819a8d030f4c1ea85af263e073233fc9d1077623742d783d307aa03cc6de87c91096135c262464b83ba23da323c9c90c8e16cc4fd464783ba235c48483bb073e07ec4d981018b2a0402313c1610a6a213c3e68ca08c3b0f1c28445fd8b5e03e41e983d5099a131442287cd0eed17de33883d88beb1b0468045f385aa1ea22f7c5970bda4b843ad83790756185439a85568bdb126416143178b22224a17ec2fd062d0cde35c8fd8862f0cdc0fb4017802e0c5a057c017015d003600b800c8927005c2494543802e150a1edc01707b512f600b84bc8a13005c2844057802e015a00cc017003117ae00b86b281b7005c06d4179802e05e2244c0170911120e00b848288f3005c23c42e3802e0b8a23ac01708e90fee00b83fa87cf005c1f343e5802e0f922f4c0170f29178e00b886487bb005c1ee43d9802e0f62016c0170059178603593828ba30da418a44bf8a0a041e01f85d080770eac37c40298736041a00fc0a50075005e25f801703ba007a00bc0170051176e0fe82948ba3048407d45678c664bc2100c5790aee1dfc10092428a471674286c6090c0e1d6a27fc03708721432276c121065605aa0ddc1bb10dd051e0208146841b10b4106423b8b2608ea1ccc3630731138e2ce85f6895f164c75444a38cea356a243c44d10cd)))) (q (q (ReplayFast.packedGroup 6 0x1fde1af886a8ec701040f08763048105160b78144818f031c514446b835211aa095c157034e04aa2cdd1d9279d11ae2cd858908d60f4a3bec7f3150916e6320917a8b3f4424935852d24a10e860738db70cbe05da156c12722c1057e35e815e843f0e841568b30842b0e94851877c841b16e42cf821f041a08523f2c42924a51f8e8818531248d1946328865707b11f2e91f853121d91e1632c82528edf03e40788a8c8ed302a4016464586b605f4395834d0c8a15320e9c5bb034a074a393c5df0ff11bbe06180c1175d04b63a981a51b6e098c09646d38ede440a0e9c5a103a61e2c07385c708ea11c43f244c38d1a33fa130c261016510461e6841087a7166c1e944ad895a210c1f884c28d27170c34946c986f61f8a0c2c015002206122e1c6c90b861eba364c431087a10fc78d46b39e620b1c2158f228d271e1479745d980aa0fe22bace1b0e4d05562388e510df503fe0ca815501fd158e31d83d888f315d42be888727ad0b9e1bd85d8828b0b9c0a28fd486c30e94432421b89de086a12bc36107b1003612b84790ce219dc36d84830019095e3fb84790d921bb4349800c83a71e2c12c86e302ee0dec1bc81d30ce211d41ec87690c661d020f6c3630f1607b2057c7b90efa06c42b182568033006433886770d02150c36e86b28033168436987f700321bbc34980ae87631f2c964426787961e2c1d8848906f6222c241826707b1222e36a81d28763177434983b0910f0f6c3b54351a6a60d42249c54d0dee124c97048858a22380238bc36b25950f261e587170ada48043b58691079121be277886e91030eac2844701a7321c021b0c3c304260d841fd87ba90ff164c28e433187720d5416d833125ed21f62c8866d018e250c75181ac833705740cd487b87f2004c00883d68f5f48cc93184391e61167e2dc821f0b3d1cc62c8873088331064321830c8dcb1c541864293874e0a4a17ec60305f90d661ac8d0086db0db42fc4411874e1d4c37287af0b9e19cc208439d873a0e6c5db429383f20a4a438c3bb16f921be2ce93210dbd21b627a937890d7084c127486793fe031c50947618ec21e3a432c943018e428a1d0c0c507410a968f982a5200921563368bc28fe7406450880c7146d1e9e3f98854860b0e9c182431787860c5a0a7c14f0f4d1f6630392c08c030eec3ec45f384be17ca2a2c7390a89051e300814684db0e9413641258c2a0492022c355008903ee01f80fa881310ec2044855948a289407c8a8e909f290407c8a8a8e07295c9548a108b4b1c0c60f80f3168901660c3818d00b21692081c5a50331002e0058b810cd6040a10dc753043500be277802e8753181c1d448479d5623ea420c72b06990ba627a82e890474c1c4114839a60e31ac1a648278ade15b437b8c6b0a91208e3c0863704a10ba639182e88f0309443c08248902303c440847f3904603c43f94823971203d45a4481b8e96116440d845e845f08bc49888230a02406c0878f9290473e2c08790109037012c3934819a6ba151a3a3c56d0af212c2363c5830d8d0cf69db833d0e8d20460798c20901b41342a6480ba43207cc934480981ea2dfa401c6b50e911fd640092ae8d8f160436383968fe703cc611470381ea03c45c245c3888610dc78b446588ca03e42e145cd8b3a1b7c3af86730cf21b6c1ee87030b991fbe2b78c0c8fcf0edc1dc8a388a43150c29047d9876e2d923ebc6370a9900662d080188d03120c05742e38d020b8a3d9c54b0a8e05ec41547ab98ca342c9548b2a8f53318c68492a916511e8e83e850723a51e560ea81988f03183432d43ef87de11723bfc39f141d1dce05f8a688c970ebc370864a87c30f84069802c8edf46a4193921885ff1d4c12f82fe8edb063c3a4475d81e203cc60c47359dca093a396c24f275e1172394c06926291c7e3ae930707311bde2b791968d87174c31a83fd08b90c161c583048cf719ec33a83d887c30f84016429384be0b5414946bb8e820c3c3a446538c9a194c1ec468589ea152a1f0c3e10165008e01184f716b116960bd8171005912561d181fa88f704244ea41298b4a04a218bc21306be1eea0f6c177183a19c41fd413783da093423d8317026e0f143b6809b163e2fc40608cf31d362e6209bc31708f6026c0f68795049a0f1409b8b1b19de2e5424a8bec85cb030474d4137878a16cc4b6878b0e9a12ac172871f0e5204dc36183cf0d0a09640bb83790ce21aea361c7290d86030437b8e9b169e0d545ae46f798960d5463f46c397620d545de4685902a205c40d87c30f721e8c34280c1106604643bf8ce68d0b1dcc59a41378e522b143b78adf15d21f0c09b431783b61e520f6c6851a261a1466a824d0f2a11ec04d868509b207b40ec83af03b60c5a342c24d0f2a026c23d868519b21b0c0ed876c8d8725b41728b1f19e607ec0ed8b988d0b1e542d9824d013611ec34283cb0ed6480434884750dc2195419646858d0a336458f8c2b19e603d40f4468592da0b94255872d0d0a330c6208c7706aa076c1e7907f16ed1a160ed873503d22b4c58485cb156911ee0ee8794866b0ebc12c41ed81360cd458d8c2703da2e5219ac24d0f2a165c58d8d13184e058c19a8bec862f33545f68b1b19de2e5407983168793173c23a43b188ea216a12bc7e707360ee412b89eb07910b961cf839b15bd056e003819a8253) (ReplayFast.packedGroup 6 0x77c12e83c51981077e1e5812d0b661dac0948705066632fc242924509561c3409b81df00520a5461d412987760ccc5e98bc91d3605c45e88267025203c2242c0af19490cce53c8399025a16cc1e5876b0dfe0ef4242817117a225b492284ab175a0ccc5e64485825a0f2c3828a7686670ccc0ef43bd825a2cbc3828b708733076c096438f8e8a1fd43a44171871e0e640b88b6e87332dbc53a8cad077632ec0ee8411197e0f141728bce871f076c65d417182e229d2180ccbd03b62dcc0eb8a7908220eec12e8cb11d36030466083c517a509760578ca6843f15bc4c641e59402210c56e41c18dde12ea0dfcb5b0b422d320cdc21f10ce285a0adc5751ba103c63128ac2815f0eec0e081d708220e7c7f981e906021edc3dc80e901da03c407581710f86205c001815b0b2e44ac05789a1182630f42d081df042617cc1cc8bd3026e05a40f8819b193d05c61dd8ca302e210441cf81fb195905c60ee8cba82b732945b88a7703f632ba0a4c1db03ba05246528caf0b962dc20a4c465253e12ac0ef84110b2a455426681db02e230ec0a48caf16e225bc5e84149995e0ef43468b71037e1ddc27e81e504ba1f142b08a770f7206cc74d8e2b02b607e409c8149196905c61aa838f102e1ee49548cb502e209340148b7088cb1044057c96d05be12ac0ef81db015e11945ff8b3d0b4200a440b81370f7202549548c0a815f076c4b680af148e2d2c07881e9186a0f1461b896f175902be0ed84ab03be0d541c788170f724aa40578a1514de00a40e28136815f12ac0ef8355071e205c3dc92a9102a1f0c1de81db015e154401480f1090a04da2a8cb6b217e2cba208caf915fa165c57d896d15b610445578a0507762bfc255915503be11941aa838f00522b3c40a8af701e21f0c242c55104c1119613384e08823076c57c439b8e7a152a0efcc7118e60e6c5dc8c6f03be300c133812918ce2b9c43e8c6883bf0e6c5dc81df16ae25bc634439b83be2d5c6368c6f14b20f143f685cf18ce136463985b309921c4c601846518d1077e0ed8c6c83a7141417e41ad87f226541fb412d800629ca039c3c303590126550807303be01244a98411025901ce0ef8073090a2a92039c07314c628c40ef8a0b0d260edc5518aa5095229fc13381d280e7282c5188073154501f603e8f64815f06741cd80c1015d192e0eb81de858f0b1c359864b0e363c923becfe1225d0d461e183508cc309ac330877c8c4b09ac3128a2b01822bc231ec7510c791a5e43586968e4f0e9c1d7872690d712bc02a88b290cb1ab43538f408c4b210c515461f8c3e188c31291a49087030c062804481b7140c06d45f78cee17da412c04b26dd20262a083f7009606623f2d1ed24c6091479747298b26455467f471b8d66109c79a46b3858e192c21e84251e4d192e220843f0fc918f63a98d1c858f1acc1638443085a4922261c4c31865138e98480ca87470de485642db874615bc8aa41c5838a061c27142638b660e1412f82630e52155a136d30d1d9e18f4186407586aa0b6c03a858f04da16822eec363097a192c2ee871b10120fea289c5970a25204e37588b28f674d442608ddf010220ac6d246f586ce1d2211ac23512023bf211ac235087210b48e746df9622100457f43c189ba17f2022c045155a076c563404595922b2c563896d157e2b342558ac106aa00a4562924504c22af416b8159031e383c022407380e629fc43e8a888363047494381b08603136418043b1878203c41d88e848cc31fcc0608b06862f1c4418b45438186164426c87b2874b1cf49b942cf88aa012c9ce40fb8a0a03ea06dc43725a6204a04ac4ef0b2e1d442d882cf0dbe21bc2c486610dea150c06d830d0c7a0252137c3a504dd20466e78e830a5a399a392d13f209e44ea209c5490826152a183c725060d1d563aa875707b1132626487ae8fdb165c25e47af8796155a264c4c924411a4e531835514a106de336887d18a632c40db8cea8c5b1b8c41281768b874c3476786370e9116360cb874a85b3126c9d942778d26170c13b87af086a48da13bc4410c59075e0ee881112a6075c0948048835b084c16c411789ae0314336858d035a045c41e83750fda09da408c0031541075e0eb88108127106c04943b9877237947424811902207744a94811902207740018a3e902307744088003143d20460018a890b9625bc53f83c5146116ee54784db19610f3630b824e87931ed49d64295874e07e445d867b052904b61e68485075e0f242e3870d0259156e2ad8a1a81eb288c07a8b46874320441d0412d8b7604b207ac0f501e22e1a404c639069916861aa838e87f70d8c1fd874887431dbc52141d381ce36dc33285c70e2626141d082190b7606943a985a103a61d6c44d8e688ab7202459f41c981e604642ad81c88f674a240da475f92de2a2a362c7490e96185c23a438f873649fa130c2d1070609841bc8715071e124c37b86e10ebd179e4b78ac88ae30044982446b8d8a171a1e9d2a919a5005e6b78691002d0e8e38a87b3071d05c63a985b709de179c0b8817b08d60f4a03ac3a300e910662ef841889fb16bc27e42e38af20b8a23cc37f08f10986387886c81a7034c130415b8062056a171c57105c5008e0d380228d87190436146878d0e1d9a17ec03f05f90a1e14391fa85d705c40be82ea8ff3481c90f8507210d)) (q (ReplayFast.packedGroup 6 0x8cc88a407d85ba113c897912d032628ec82f403da24e44b416e8065007a0624002847700fa140c27f407d88f24b441f1406583121494032800505ba1134894844f00fa1df2226c4512259062616e912d08ae1134229912f2252449c51d905f097644b416e8457225e114c893844d2252188c51d905f0312429c20d806d0ae916de977841a897744b42968189214d0b7689682dd225212ec21291c8897744b416e9129085644bc20f91270b920b3c212800509160dbc6ec855d097604da2aec5b1219512ee25d855c85bb377416e8005090e44cc8968637225e10dc89385e50d4244c216ed12d04d610c489382dd225d12ee29284bb225913fe0c9905e88a314b42ae424ba25a10b41258451032a4492228c24b0ba216da125d12d0be6429c296824b224e018c27f84510b3917ce2f985d10c4917ce0c384ff80c644b482f803301261e4c97784ff226a141421c44ff89fe021c125912707fe05c430585f3000518960c791248be71e4c977912d0bd71af439c841b0872149427d880505be1bca2e8c3530496449c043845104a516de1ff912d030e429c2968137043f000c10f814c8b3b44b48978623083615d67d8840a89ff13fc896424ba25a092c27fc33b226d092e1ff808707be1174896824b0e7244d41a2c50110be4b4421c424b87fe021c1ef845d0c6a000c01b8063225a195c27f8093226a1e3c3c986bd1be64bbc1ec824b081611e431484fb2266151432f85970075092e89685250a5a1ccc853835f068a092a2b2c6bd01561be22b1c65f0aa5157e2f0832f275515760c690a6866300449ce4279888202bc8978219224d099e2d7844309d605840ef82790ff506fe1358f36833b2e3c50d8b8d03ba2acc0ce8b751fe61ee440b8b93172212ac16d81be833b2e4c5c78b8d17220f1459981dd0e9a2acc0ce84ab021a0b6c133826d16b62e2c5bf8b4d167e156c08481df1b2e0cc22aac6bd0ac5154e31d85e28aa33ee458645478cee185c3ad45138ade1bdc635814c86db0db46de44fda1364164296909089c73e747d1852d1ebd01e62c9807889b745948a7841f229113568ea91e3083e47e2269d1d30856473a265c7cb2449131e8ba841f22e512ee296880f069e44a2242d21f241a107c90b441b883615721f1c41b07c511e620d85548873106c2af440b8836102a202c41b080902be21c80ae887710ec0574437886e02ba045c08b015d119626980ae88c3136c0574435886a02ba219c433015d10fe21f80ae8887154c057442f885e02ba216c42d015d10ae21580ae885310a40574427884e02ba212c425015d108e21180ae88431084057441f883e02ba20ec41d015d100e20180ae8883110c057443d888202ba218c43d015d07262d781c883cb1fcc0f2426d821a09b20f5c36b03d50b8e2c382e28667167419943ed88961eca18ec53d06390b3e30582ce8743144c05543078b6e0c1a1c7c38708f10d9e44080aa85b725b405542d180220fb2130c7550bd5086630585d881eb0e8407a410d84320b441c38379248a1b9408685b70e2a0b6c1b382610c664efc34c92e10cca0dac1c7426184321c543a0874905b64914372810d02aa063c130436784321b942db87150ade1bdc2a38081105619643b642db84320b441c392450dca16dc38a8593075a13bc72884e284d710c405742198432192a11ac4cb0aca131a086c10d015506e69a584ef103104362db8715046a1aec32c82db0e2a08d435d86590dca0b441da8219248a12ac4b684e10b2a02bc728846f0db20bb41b386f50c9e1d149df83d906264d9c32e8665096202d40c381b90a9a064c983904d00b61bf4135846102122d8c07a810d1b3e3ff2230c10908c2308474d8a4288c31dbc0868ff51d7e10e47f7410d88ca04347ee88071fd1043608684610f9e3f1c7eb869d272111968088807204d1186302810d0f9e1f4c34e88770bc219bc064423585a20e1c1bc8383248a1b9436c85b70e2a119423085950e9a170472880af06ce1bd4327831507b208fc1639309046a14ec0cc44618e2a0b441c1837908c211961b386f504720c52230c2d106f20e0c2e888130e2a4ebc1b387490cb208fc057823526ba066201dd2e100761d6a208c70f0d09050e0a1852d0a56437a200d0d1028614bc8f543bd877a100435187751e7a043c7d444019e7e411c0878faa877b219435386ad2092043c7d6426988ba05c426e82688733135405741e58cc22f6a0e0c1c103c9044678681111d863d2a1b8ca8f0d1a29121b0c5a5109e2882199c6db1ac909de13b8461015d0c062cb80aa858f00044399397052b122c865420d8cb21b143c241df880202ba088c11302223aca0b8c45f058e02ba0a4c6b905f904b60408f6482530834057400380060122055c0ab0093075c024402f8b6213bc11d88bf005d03c606187f0815f0c04096817101e205c40578149025903c60ee8464815f02bc09681dd182211940b840af825a07740ef83bb0252104414a80c1015e3a6c65740af860203c40574295860202bc53b80f184ce05c2057c3010796077c094812d01e202bc53b868f082221f453640f1825a0c04094826b0796077c1dd8a6b194a1a3c0788e9b1939077e0ef812d03b62dca12ec4a906e20d820efc12d03b60f2c096812916d205c45b882670d1e2d9c43e841082530e640948b7307960ef2094c3330252) (q (ReplayFast.packedGroup 6 0x16fc2ca835b10120a7413b85450a920b8414a8aab055a0a2c98381a08517076c1e183410516038c23d42ad82fa0d6c98382390be90a76055817d0a250a562cc80aa850f077c2624279886e107c92d4253a3c61ab48f2424b891646ba118cfcb1f92108c75e420f8bee3db207ec287085a03f20fac7012541078e77e842323a50786216841f1ded070e26a84d3084210dc8f041bd86f221a20dac6711ed9062e75180f082bf057c81a41898b3e1f8c297852b21f105d60ba81890a5e14c481541898f3a3f2a0c1c65908bd05d681990430a5a3f5a0b5c74b2522086425741678cd603c20afd0290a5a3f3209fc42d1f29047e2118f9e822b3ad475b841f1d750396072810b821602bc2168441203e4134811410ba04210ec211903d209a40aa072d36926ca174c3cd80d5207a10bc81540d5885a110481640a7916619f443f408da72e12e42b88248810702b4046407f8f5e057c910407d89d60f42037c68b046901960ef80fc80bf017c40f852500be01f49a8806f0c6e00cc0f0879b26ba004402d807f0972020c77b8d331a5e3c047608ed1008618140328ecb0a0604842ac885310a24b7442b851102160fa49dd813f014a029c9c3816708fa0bcc17d81b5077e1efa032c0830c6e1e6c00884b91dee18149838ee926ba3b4400e80d500ca3c1c08a8f050e7e0c3c0ab91530d11035604186370f36004425c8ef70c0a4c1c774935d1da234d469885d50c123c1428080e5022a035478341158a020cbc31786b9066e222486486cc81cb3c0477b83a91d6211fc1388bd517d21d1c755839a810718dc3cd801109724c1c9ae852526a202bc8eb90cf1c2a384c800808300ca175430491db097e41dc06a8f7b03ea1f4402e40d58c6e1e6c008801b011a4d1c24f81bd01bd0236247846c810700d48eb90cf22e647742ff832f0c5e17843ee87df261e20d40fb83370e120bb48ed86b70c121cfc37c407f80be18dc3cd805b260e4d7403e935100de13bc08a80af00fe05d437b83d501064da4867900122e6477428c832f0e7e0352041c3d50dee13ec2928297010602345f9873f032a4a42046c033006a09c4805917d01924364087808d20621782041cf711f12020c7ad407f80be01bc03e81150c6e1e6c008801b00660e94057803509f614948eb85ff023e156403f8853261e07d457980e51ef5045631b935d26a234c469a81130e7a14fc08a811f02d6060c1f68bdf0e5e12bc1998d1a82d74d4469a8d310c6e1e6c00d930702d64d1c2c984de82d73b0415782cd06c1047e39e84ef11f618249604115852a0e52089c3d5000503e611d800281ab33d45cd8c9101f20d44616407d80be207c03e808f800608ec2d88fc10111020e2ac85e10f6a2162037c06f00bd01f603e843f04d63bda03ecefb015e4742037c6070c6e17ea02fc03d00be10b420f8ef726d23ac403785ed0386126403e82ad0fb20354783852b09ce0eb466a8b1b0186026a03ec42d083e3bdc01e85ed0e7a3c1c2958003075a04da037c05f085a00f40198f0106d610b420f8ef726d23ac430585671e0618a4960865b1e0e18e42958ee903ea01bc3e7869d1be61034107405f807a3be405791cf0c16017c032c73d2581017e05791cf00be17b400183ad03b60dac2b3830d06ca0d7c64c8ba318c600a4689405f815e473c9b4829701fa0dac2b38bf3061a2fea01ec03d1df610b48ef403d884a10fc77c4033807a00cc1298033224a00f476f807d214e017c8968065226e203c19d832b2252062420d84470896214442c9127000a1a740858797006e4e84276816b011e445482f811f022a044c0418f631fb601343b44189a25a00f476f8065226e0cec8948033260e0922032c033007a3b7c89682490312417c0c5806504f1062e01e80331dbe1e1432b81e30896062a0f1c03d1dbe01f4853805f225a092c8948447224e00dc1a28093226a1e4c97784390bd613ec2b24189807a00cc03e886080cb00f476f912d06de376421f842d015e00148949127092e122c9a388ec806700f476f807d214e017c89680652252065482f803302420624220843f015e44bc002912726d24d447b18fdb014a043c118888503c644520c4c07d214e065482f803d1dbe00cc032912900be44b414e8447224e140c0c48438853b00f476f819520be00cc032912900fa429c02f912d225e28ec8938445000a0a7440780930f264bbc21c85050d5e1df489a856322610a7601e8edf032a417c019807d214e017c896841b031321643cb809280fb00f476f818b225a00f476f8189224e0204057807d225e112c002829d1ec62134292841b10b21e5c9ca811308990a760578115272a1e4c977841b0a4a21320c4c07d225e00f476f912d031200f476f807d225e111c0c5c24b22510626216935d225101f6896807d224e062414e905f007a19240c582528313192401e8edf225a110422e8621019e44da03ec03d1dbe44b4220824b225211147b44065807a092c76f403d85ba00f4224912908aa44bc3118065225a0624853841b10a237cc03e418985ba00f4224912908aa0194036859c80fb01940c4800505ba101420584b7096a01bc7ed9133222a0b1496f403da24e019416e912d007a3d8c03e912907c6113c2db882e889f01940c4800505ba44b43a78405214e12dc226d3291fb50f8e16e8189224e01f422c91290c62) (ReplayFast.packedGroup 6 0x9e4156842b2451017e91c92750842495202cc31b060a251a029d21d241602bc7884043874a014c30586570006010c1168233260e0efc8e840438c0e182432a8f6d1a3a195432b83a500be014c02c86070c121834002860b0baa174c041808b048a377402187cf0d3a01ec7288db702120a942a791de811716cc30386090c1a0e94029800500be182c32b86550ba617c414e808b103e1e6c9ae84af0b8216640cc81d505da1b040fb93150f9e394434e807a8117014c1d2860b0cae091a041d189231e46c42e291a88087474402191c3265e47d203dc29f000a153c03d920f2446493c2e2924680f70a7c7b68ddd063e207c3cd935d104612bc00d801100b60b5445a80e10416044494e832721d60364683405380a601640244035806a4d8c99740598c0e18247b68655154d014e02f860d0c16182432b85f109ca1384237859500a60164068810300f6207c9ae80831d7e3fbc0578ff48107175405480831dda3bd477585c51db9020e045810f015e3dcc8c28deb233244646f690bd01064d1c0f9832b233502a62ea8ef10116043c6fc918b223e37dc8db90c31eee020c0f99347065646e203dc0a900f64642054c0a902164632081c4e108de08b498381e30152042c8e740d18cae182c02982450466174c6ee84c722f1016602c824504660344029917880b3195c08180d10ba60c7c029805900f73bc4211919e80b3195c27286070c123db430584e10b2a016432a828d00f6102c0738d1c82070344029860b232208b48e940d18ba6195c18f80530c160344081810b048a08cc8b9410b885a3bb411681e08207463411691ce81a3174c32b831f00a61384237805f0c1a182c30485f1083e02a41199187223617148d340a9815e034405440e5a3fa47a420f91da81a3107c2808ee311063c2a058d391065218bc35c82208153040c0bd4059816202a425840538caa195c02984e50c0e18247b68d1c80a7195c27283a90412014c30386091eda1384237805f0c1a182c32a85d50ba617c40e8813300b2042c068930d026e2e0c1788e51053e03942218d070a3e061c1ab872504161f7496e811d1e1210b4901411d80860fa2072cf0f01ca481a085c0590ba6017c32a86570266074427283a90c0e182430585d50bae0c84068873281cb108c90840d189ca12bc0298f6d09c2165406880831a0e03941e890172022140480d40e58ea606942e3828f098103461178d0680b304cc0e8865709ca1d4c30386091eda0e9430586550baa016440f935d07da1de40688c97064e3f3c76b810f19f607245d040d189ca12bc27085951a0e325c19380d90652371c06890f701064d1a06cc501015e3b6a068ced31eba043c7e440598ba6017c10486550cae04cc3c081d109ca014c30386091eda13841d2860d0c16016418d86c1262a1dac72882d501ca03440c3835881a304d42e985d70e66061c1048085029a13dc75580b501a20362081c1bd1e42107c79640d981b204743d087b917f209bc59340d9885a02bc06c90e881cb0c6c2728f6d0412076c0c380850bea03941e8810a81cb3b5c06cc327192d0166303865709ca138432a86090c16183402f8f6d0ea608240e881330ba61e0402980d905aa0f2c3d79221056201643bc8321053e11bc1d285f103b6075c0a982bf01ca13ec28f8847026a061c05a835704161f7496e930f020605ec0de81b1164d06f621680af245905ee91e925908463cea081c103011604740d8879f0f86154455b410387d24cbc8a18ee121564f148a340e589ca3db41d984e10b2a04dc10485d50bae13e41e880e50962161c1cb833f010a08c40858ec50a5a3b1a072c0830dfa0394692858880b3174c2eb873303b6075c1d986c7029a05ec17583970352016405a810302163492081c10306aa2d4c0c08cfa82072d8c0798c8281b31d4c2ca85d50ba6175c16b8e5101a60c3417893150e660e8c25781d70106036409581028267074432b84e10c1619542ea85d3048a377412481331b6e1692099c60b048a082430383cb037a0b241c582650132075c04e8193031a03740168eab026509268039001083e400a0e8c65709ca0824029860709c2165402f860d0c16074498a8e5105760b041248e1703b6102e86392e909611016317855e87c7164c0014395865e0e52123c24724623c5c2169222848f091c0578423248d091e791841f1e5d017e30682430066091c30586090cae017c8fe83e326ba43540ca87a3020e41f21f1c05f03c7078c8f043d1974203cc67d43c9a68e3b3a0dec1bd0bb50efe77d842323bd0ea618687af1ca10e9630386090cae000c7b6846108ca2a321cdc5d9235e0a562e9829500361e6a1cac7070c5e0f24448436f9e6e10a492a43658cee0fc42a386ed0a46186a1a8cbb50f062fa21a2d3071d9e42bc3bd92b8868349542829096867748ec915842d1e3d0cce8578ecf0ee10c3e818805c86030c04187842b085e3cda187cf2908824952180cf3d24ea10b492d42fb85e63cdc78e84371e790bce179923908824902179c43b015e49d216ec2dd1e523cdc20f8f1c85bb0b7491c842d24510b76057842324a90b3621a843f24710b16932926d0856492a156c27924810a7600287eb00863c5a14ac5d507e211b2145c7790516000c2cb8d1c85171c740be86f68343435c869843121a902ae05585930ade05f42b6854b0602))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc84a40e5a11a10ac844406b821a15341d6846f0a4a091411f82330e720c6c083806b01ca051c831908f20aa41b484482f706b9051e20f909920de4194150905681cb420c20f908480d701ac24285050ab2214c96e930f028e08a489c406b80d606bc072406ba19e01ac8cc84bf223101ae03583270a724e1c31887b1228648b49878228820f0c6c83e8107042e464487693c92449041e242913f21ca1fe40834217835e496488793c9236d06be17c850718ad046e04c809d0142044c0d78003005a10ec2668193075a0884017818d032e075c0ed8087090e44f4635879b260e1d2418685df0ba60ecc01d84a1042e1be4243830d227a1d2426680871552046c11b84d11931046e19280b301d2046c3cf87c317463ee467e42178e920e8410b837d016603a4554811b0f421ee43d443b3890e31ac186913d0e923472089c0a1013202740c683b318d61e6c08981e287670274050840d08761794110802f031a065c0ed808707660b3c94a875b0e962a9c5d08cfb1c56325a0d7c18b087602840c6829d0fde06bc2a443c1a40e10ac9014003831a000a12ac25507821124210861f242243ec8498539233d112690d910b213a494c8d986290a71095620f8437242643f484a91a104aa4972223c6ad2436442c84e9253279246ca001c4f7035e000a21dc40d01421382206c0a10819105e20f92488817050c215843724450db611081a92569062e14e840b03150a660788837107a1f0c3e0836c8317062c20b81d708760a646708b2707760e7c0fd8cfa8877105c554841705822a9a0c5c41703b6288420d81db0cd6075c21d8abb16fa2e240c58ff28877105c0ed82c11741106e14e840a835f0a7463581ae882f076c14e8359021a2e9420b810d053a0d640eb8b2b07760e7c67f81fb0816339220cc1db1749105e086829d06b22aaa1d6c4ef075910360c6829d104e09e2205c22104f10c2614e83088803010c04887d687db0a3c19943e5853a0c421eac3d507ca499c215924c87cb10c4213925687ab49dc92e842524dd0f4606c91f8878349dc21092568287050c9189225084e48da0a1c143248e10849314143883a10cc92940038286000a1dfd2e3000501fe03f8002876723fc00141b5836a000a0b5c16b00050eb67a380028753157400140a7814e000a134c26900050e9643f8002871b42a400141018202000a0d6c1ad00050e2e34b80028407080c001426d84da000a0e2c1c500050a6614c8002812b0254001435f8782000a131c26300050d6e394800286b317f400143578992000a1a3c7ed00050ce63d780028657106400143298e0a000a189c74d00050c3618680028617187400141d983b2000a182c5ef00050bae8aa800285d33db400142e78aae000a170d22100050b7e255800285970eb400142c98a12000a160c2df00050afe4d580028563223c00142ada166000a152c3e500050a7e7b58002853b16c4001428f8b66000a146c5b50005076e0ed80028517137400142798b82000a137c5bf000508ee2de800284631664001422f8b2e000a110c5950005083e2d78cf28417082c8e9843b1df9082e22084371ded040e1e5810284130c2c00141e38ba64e720f0c0771ec904a622e812883bb1e2420b812883a3000c2bd82028087010c32d41bd83c606f40f091ce802f0f2c00b41bd83c607840578ef882fb1c443dd417ba1c6439c21890e4807b00f477e842923c1054e77d91ed088200f440f91ee829b11048f1414389ee0532088c44108623bea068ceff23de10fc8fc40798352069c016402f81a20444272811100f21c7c0be85b107aa23fc43584af260e31ac017838d058e050c245863d0ab9050e98384af10d64d3412740d182fa1c7c03c811109ca03440cb8839028503460a981110b7e075c03c871f02fa05ec06881bd0ef2050c3cd872b0d9242a468e41438ef20ba42a6872b028506f619c8f6681a316c40be8199037a07440a681290afe160406841d1a60e21043cd41bd82fa044438f92d5012215320bdc77900f21c7c0bd415383ae1de403c871f02a607540bdc3a11a39054e0be835f0331050e270820f1a39044600185b10516170207fc43f084a09ac78a40aba49e10ac938409180864b0203cc0030e3e05f42d880ab0222164c11d934b1ede1c8c39593070f360044017819902a20b9c03c80912546093a03cd2e10bee1382017c4ef0b6205f49a5859306b603fc0ca802f00f104461af80ab0e3e05f40cc81dd26ce04440949307069a1cac3cd81d50626093a088c11102861f642a641438c1218dc32d41118b620444983904d069a07549718544822318242a685490e4615142b7803a81571c7c0be8513032e20e42a688ff0e4602ac088850d0fb200ea088c0ab02fa065c41c854d0e561c8c47f85130e3e04442fb92e100760dec1bc8615068e04ce11581c2822305f42d8851309c21702055c17d032e20e447f871f0d1205f41ad88390a9a1c8c05586450b62170438f84e1022217dc971411185c23472070c87d146d0126540804914920b6c54140499502038450b8049150a12ac0868a5b021700a404d40a98206010c1e592c101521d9a081c043090103860ed8048818f031c50140d981b209ac21b91ee81b3474421891d481a3209409540a98c66394432d408b82861002041c48b00aa46bc25c407b848a08cc165405f80be) (ReplayFast.packedGroup 6 0x10b40cc81db004e122c2c4831d00ae08e48f24057a4be425c90a82f900620c6c8a88a5503e6043c190902f00ab0a440534027a4be48544398407011205ac8a888310309007e02d803700aa08ec92a8057213e4da47d380c9003e21cc0449167059604dc298910d031e487417a888d03ae009c8da822d052d007e1378e8724aa0324023846f0916162400f82cb062204dc3a28531031e443200fc057213e4da47d3803101924e5c25c91670026007c09b810d0a9a4db481f80a5021e018490e82f500ba019c3c891b50f32033411680fc80c31cfc1748aaa803f12e400a8013272e459c9b48fa724aa0324292853109f2443435f936d24f21d1481f82430c06043c07e801e80af3a1c02b405580c201549b3823d0e89015602d842d006e01840648055059604dc29790ff044e468c439848b031e425c7358047242a21e4041925e80af011c02b4061806e016c216915101920154735804700c2101c245805709f6425c06e814924bd03767358047010708ec188406187e6138202ac42d272e12e48a88055212e018492f873f242a0bd444691a3045a4792030d0970682052202dc03700b60c041218f00804f166c01381c080b713840238d4b006e0b74180823b00a63b341378f290916162402d90cb0266142c09b81df1e223b347a182f91e0208e418d8c5080b73c4401b830105ba4e5c25c8ee70026004417a81db104a041418e8ec90192019c779822d1e01015e11d80538106086201bc05707be0bec40f829d0c6e0c7c9ae904d00ae0f7c03080f904de00dc02184e1052a12c201bd04d006e075c2c5403780ae018431b831f035a413440f829d01f209bc01b935d1db24c1c02d804708de123c06e83a900864d1c064805304723c02029cef3065e18bc79b83df1dce18140298f43066e140444492dd0239014e023873f0fea014c1768806806f207c14e852526ba41349838637008e02bc01b91b5221a47ec11c916700861384302829501ba0ea49a380c90bc210143ee86b9261e49e40fb82ed0fe903e60df827901f2078a0dfc3df059a06fa0f1cf33015e4a7207cc2310442162a030d04d00ae0f7c07c8231044209bc024858b064609ac03041ad9a9602bc74340f9a09a207c14e863726ba015c1ef804304da09e4270829509622aac06ec0110036454c1e280dc80c302bc7994057835a078c02b821d00c203e498391bb0442011c93a843f24da122c17980c905421dec09b852f22210a8631780470a4a0a742c4853b22220cbc2f087df25e620d44a5833721424d9c93e40f980c206b40f18057008e207c826801109720ea424580f880c3078c920863726ba43c440f8525043a4c1c8ca8061035a088402b804700860a549a3839501910a5614e841108d219541ec41ad83c6015c10e8047035a0b342709234835b1a7c14e8295035a004c008879b07ae174c1fa83110715015e7498e5b0c16015a10ec1e31e3a3cf43058637054208741fc42a18442182c6a58047103e413414e8011273a0ea4245827883c7011c0f18f1d1a963cdc2188f3305423d0c9b38ecd061e088424582f3260e032477982fd0a4a0a742c4853b0a363b62187c6150d9e0fe400980110d3e0f5c1f242a19e6e10c47998d4b008e0a84064853f05e6190476782950f3600440d642f38442122c1e442a19e6e10c47998d4b008e1ae4179822109164c1c77982fd0a4a0a742c4853b05423b6217ec1370ef614bc76c42f39a96011c4398ee70cfe13ec17e8ecd0d3e0a7414a41e383c60bca14ac39b0a81078e21e844124ca078c47691b50ef63b3c34f849d221a032424d903f0bc20c3c7d341e3888210f49328e87008e0a740f183e309de1624245829510f5078e33f9307236a0b647d3829d0a4a3a1c0238221091616249a3853b0192443419785e10fbe1f84979932b1296017484f903f00aa078c18f4325a0e64c342e9833085e7192417941538c66181c4c28103262500f601e815285431ae4202414d87a210cc8e940a3829a028a12ac7510b11091e2e98655008508a63198042829b08a4216814c84533be42158efe844b11d418641338ea20c443ad411b82360cec20f8132842f02a468e420b861a0ce423841af845e4b82051d1f91dfa10bc8f0406d814601b20a3c20b23aa47e40578efe81af132c06b852b0a5a43da06bc0d721d1050e08980f90d3d044e04483f507120fdc2e9821d02e10106020814281ff091c07f824702263c6420e8f248267108c79c411ba4ae0cec0578f2a8227091c21484352449040e14783570205041e072909c8147028c90d841f2411028e1ff8421078101b6036921280cf019c403406da40610dc908406b89ae012202fd19d0d521a9493a4041808210c420540418082109413592268083105c9194003831a065c0c98525013a0264050843b08de044c001802d0146046c02f8401008201ac0368147212501b6036921121f6494c0998377233d01ae083908a80bf15342378525021a1c64035804100be424c84581478842427202fc10702660954223931300bd01b6210921b2216048403693c90ec646cc11284da820f481c8769225279204cc8c8404181ca0104083842b241243bc9e481332325041e913920321d2041c1bb918c820f08ac8e740418082107c281843721fa484c2ac885310a24b74987869d07d2090438584db044a4682072c0e5083e)) (q (ReplayFast.packedGroup 6 0x1a2c3a18aee81fb0eec14e81d7051e02240438fb90f86205474d84d7026e079403980f916560b6c57285a115de084c0f68b1701f6077c22180930476491a07dc29d0af215b414582d1027607aa07ccfb90f8620543e287b907760b945fe82db176e16849548bc503da2faa06dc28b0401036632683fa814b08ec81c4093853a022e1b585c280ff32840b087c90f8e129442587870ad208d429b868b0dfe0c32011c07f00460b0203fc1d70cd621540ed83bf0cda28a40228bab165a2eec1dd84948047076c0eb809308de037406c822f08de0ce41e582e10d22008c28685550115008e1708691067218ec0ec83ab08de075c04980dd071e0a3c117875101c603e43ac85e307ba01fc7d48f9b1f4e149401180db014a3d5a07cc2e10d2207641d583cb067211bc0eb809301ba13841c7828f045e1d44174808b15a22e0c050812910de008c06780a503320d4c576825d17810376270865901ba03961ab86e10ff903760eb80e305ae3e147c181270d4e26147c340d9899a2bb46048b610e62299204fc09f1a79034637d84f904a9018e2708062811f023c40f40c9851e0bc2063c27703c2116205ec7510bda0b0c17480b7891602aa01dc17104de04a416582090bda13d40598749016e0ba430a803a816f02cc3a4812902e20b2c2f682d900ae08ec1638d1d05ce0ce41d182d7014502ce0c7854c8157200430a858906221452036d277145a40f202bc06d00ae10ac2178d4080db3a046a2842d1cc9015e73084411a7900fe094819700da064c09481c3007e041c02b9253246e02ac26d82410f9e1a7411591b310ba06348854057807e041c0e1813700ae107c29690ef031a04a202bc129244e02ac26d82f504821f5497393bb00ad02ae11b8128807f04a40e180ab01ca10dc215803f046e450a01fc42b026e110c09487ff05ea00fc3ea92e70282048402bc18d00ad02ae09481c3016602ac05b914d0ffe1f3c05e818d21f502f634e81291ec208ac8cf40b7825208dc0e140ab884202cc09b8129038608dc11580ab02964642059d08b0842424a055c4210c46100c8a3919106064eb2049c843018d020e145841a809f020c068404188b603fa003c00719ca3384024828f05be0434101813719a2013c2308443022609b4923804101fe077c0cb818d04661b4c63a404f8cb20a3c101810d06d61ff43a4871302b5001e0eb8ce119ca043409b82df160a31f41cf83b703b62dec0148ca1188e1f143dc84e106d20b7c63e89af009219640278cc919a20604044858f017a02dc00381b3012604e43b040a58326055c0948013055e4d1a045c2e906521a0a041c1111dfa10f48f6405b819e1e5497d400581420174266819700b6000c0458005014a1094218808323c5029602e84cd00b6022c0028003032e47e421391e101070d3c476818d09a2020c052408b899a03640a6405d8142016c001813700ba4b3c04591f923c614b40c690d68117016c00192cf0386179404586ad23f5022e00192cf00b6070c2f2842b04a50176001813700b647b48f7842b23be0d3c0c691f70a5e068202dc0ab00670284292827f032e064c0c68585011618d404882470e7208fc11980330636032417a80b304fa017402d86b721a20f6420f81df219e1724066c1b518a102ce01f81f3016647a2064d1c500b64332059c03f05ea07cc3d691808157000c09b40a786f60e0c16440a588c22992044c4d70695020e0cb834c80f70244114830c80e72fec0608b2880e3077c2d581c7046901ae1dd8b8880cf0a2c22987a480c709dc0a1817080c32bb45e080c114c9017e2be857b06860cfc1cb405d80b6074c86e405b8a5a048407d91e88097076c0254057a1fa10dc874405580aa015c7ce842d1d71015e21f84251d6d01567d18f9f08523aea029c29d0825012e5d08b2719f633840fd8aa6807300e4267806a8073133401c82c1151e136466540398072012426b8cc88073133c26c8a8c800b001403b800320e5001602b800504420bac23285ba800b063410f81370312001431a80390c761a9c1ea403980a6498a002c057026e062411082eb0326065c002804b00b600e2025c04b059e01549ce403980ae08841758193032e00140ed84ad026e45ac0af817715562e94079835a800b015c110813703120bac02590b5094e1844989805b0bee1cdc1ec8005028a198c0598626800b0c8427e8057094e138c01c804b216a0744248822103b60bac04380e9251e01c408492c504ca0f0c039807b046e001402e850b101602ac25f81f302f501762c485a915562e941dd882880b713c435e83a480af012c1c4840707f21b9c2c64055a5760b141ea86a100be014e924852d2209010e16b8146806f1d742ad4035845e1432013c1d7140d007e00f8027006a10a42169264806b009c01b801f249610fc1b74027803e00dc7948f33084a0dba00fc037060200dc16e803700b6007c0138567008e09bc11d81d7006a010c048830d1a3a4b8417487270b3500d6305848b0086085c2ef81330075009e9b48026803f4da402d8037003e009e7d0842d1f4d007e00f8739004e011c30586350eaa08ec029873d006e4954137805b0332076c01a83f5063a4df201ad21d00c649e4018805722ce00d40f9810f0642015481f4057847247ea013c0470c16007c31a87550476014c137805b006200dc39c82e90e7a) (q (ReplayFast.packedGroup 6 0x162407e84e901360194074802b004200ec028807b02060b7c1b587450fce1bfc0ed8199144605642d68c9f0f8e1e1c29b81df15190196007848b004200ec07e809b0ea60c4424d849907e200ac02892cf01d208fc0818a8d146a0b5c0324051801e08841c782c100a21264245813280a3014404a808c80a303dc04a804f103e040c01e404f801e04a402183cb066500ee01580210076013c0868401061201440eb802f012e0b041828043060e1a0400c8a93141a29942fb80ef0c360a2452940978042013c0868aa680a3000c027c051011a0b3c3238097009d0236967803f010309140024051801e00ac010801100a20ccc1e58325008501460078021005600443a9822102e2015c0948499091602ac027c2e901d1004640f804f002100ee015802100761dec0c68081011a00461058011067200f616b81bc8023003c3a982210c1612e402881030a2a004416b819126fa00f2046c00f004200ac01d877b031a02043a9822102e2015c094848b0b1204bc10584f88103003c3a98221063a0204027c0910caa18d416f836b06ae0b5c04681bc8077000c0078021005604340278753044200ec048853d010304840b8403b8042043404082290075020600787670041013e00787530442033c040935d0a761e6c41583070ee20b5c1c38003009e16242458146805700ac08e8021078a04e416f810d01362a3454a8a6703be01f40804143801e4e5c0288515204a0a6a05bc00f044200fc1968057016d04ee25182248153195433a8153044900ae007802b004204ec08e80a88283061c1f38193010900ae007813b023a00ac0dc809b00420f1416f836b0b8e1d1451186eb14aa00a4533413b8056149c09cc3c5154d00ae1e28aa7005600841e282df021a1bac093809a81f71ce4048402b823a00841e280fb01220b7c086809b024e0544015412794aa299c014810183b6288a07dc3c501d30cb4553402180422aa4555805f801e088412c81770dc61e2c1ac837f0ce20cb41b5848d183a18d41304021952e00840eb8a1115562aa400782db06be295c01792a914d21ee440b85a08043003c08081d7001e076c54b8a8f144a03ec04d8443024e017c07481df08ca0884508807d14d20d14730924715522aac1b582db017a484452b803f00420bdc8f082392299017e04d81df09d6110c512805f04ce29a46a887c50f8e1ee43c385330a6a1bfc0ac81d706321c0a093c10906e21a6c3d39040824304a402b937c80fb110c03e411d801e0402088ca3314421d7c520410787760672075c0eb092503fe324840a80b307e402c40fd87c6086a07dc5ad041d03de1f1836481df08bc2a340ed814e222a075c22f07b5036e1f187da817308bc0b640b1845e0a8a052c3e30a31024e11084b0811f02841064075876e01d202fc3bb1449015638c8641007d003e146828f001e2e8c146800f051e2e940eb856d014a2e2455d805516fa3fcc43e87bd167620ec0b382a280ab0a34007828f03ae2aec0528ba50ada15dc1e2836b1676030402f819d0dc605dc177851d0a32457c25381930932023c02a405f851e0a340078ba5078a2cec1b580a500be2e2407782db16aa0a740eb8abb0f4e04dc2d484eb10661edc3dc8849102e16845b2821301d6024c0ef844303fe14cc90880b1233d017e052805f0d560a34007828f174a0a740eb81370b522e2455d81e9073e2df41e28b3b0182224c08c85610b1e1e7c3d0819d107e1ee406d8286814b003c146828f1449017e146800f051e2e9416d81d70b522e2455d8b550a86135c5be83c50f1a2cea007c05f051a0a3c00783bb0b521e9c0e687c91096029454783710b4e2aac1e28048814b0a3c146800f03ae1a6c08480b91622029456c40b98172017c146828f001e0eec2d487a7039a1f2442587c50f723fcc082828f051a1e9c34d8109053a04dc67f84c318660e6414590388173017c146828f001e0eec2d487a7039a1f143dc83c51fe6041202fc28d051e003c3d3869b02120b5c806823b0d564012007c29d03ae04dc14785a9001e2a3c5088aa915560eec1cf82db14ae017c51b887d0052012453481ed152e13ac95487b70f72084c07587c31092205c0ef8093088635441e781ff0a66467c07b80b080bf0a3c0078aab15520b6c52b829d03ae284409b856d054612f42e78335055a19cc54b86cb0446008453480d90885003e14e828f026e15b405c8cfd19fe0b6c6298029190e0d8c007825f075e12f42ee805f054d003e14780b9053a04dc67f8cfd05b6314c0148c870426003c01c85bb01d7028407d400f851e02e414e813719fe33f416d8c530052321c0eb8be507762c4406082130b5215b42bb82ab001e332c0b481ef03d618b40db400f81d603b405c828f053a04dc67f8cfd05b6314c0148c8701fa075c5888be501820eec4e6819f0b5211bc0f68ceb09d6163c41982150f6e1ef43e0837504b61f0c3f4856b039609d4233815d03e2003a07ec28f053a075c5888be5018233fc67e82db18a60e7c09b856d0cd61ac433681770eb6332c67586cb027a008410981b10886021c07d40b981e60eec7dc87c50f921f0c74d87b91096205405a80fd04be0af4147829d03ae03fc0f48105078a0e7c09b8c650f56168406d8c9b01720e62082cce3000e0b6c19a83d3189103fe0eb828f0b522cac59483c505b62c1c57281650b42) (ReplayFast.packedGroup 6 0x76c02f83c5023a000c2928221003e063402b8751011602dc008878b0c9e12241bc837d06fe02f401e81bd045a00840b7831704ae13e406c881c80430dac11080030a4a0acc1698ed5005603143a2401f80be1e2c0018525023a022c1b5801f033202749ce803f048a00ca00fc0030a4a047404583c500be0b6c3a8836b0442015c0c980b70022193c244837b06fe06ec05e8115007a22640eb81db00be0f1408e801f01822f9400b8b3a803f000c58b86df157601f4577400383ae00b40018021023a0dac00f878b078a04dc0e282db0ea208bc08681db005e012c0ea81870296014c2bf812b104a013404986710bee1ad440680548097012c0318abb15de013c093406386d6005c0ce8b3b16ca04f403a83551b55012e572801716a900b600f8021078a000c08e8137038a0b6c0868b1117ca314c67580e50f72205c2d0802f190d0086001801f02b60b6c09b810d09c200840eb802d19962c445f28c530cda09741aa80f1190d00b601081d70006007c0ad84e1026e076c08682db005a07140f2804b032a03c47d786010d9603bc0ce8abb017e2d92025c10d01e20dac38b81730c021bfc0ac80ef06922d92016cae5176e21f46244021800604dc00f815b09c202c433983470b9e02e4329840f0e3202cc401401f8006007c1108057099a04dc08e802f021a076c5d281d716560eec64d8cff002e03b406181670f921f0c42588150b42319495581090d36130c820842d0469007e0018137021a00660ed8ba503ae2cac0038121018633fa001c0030032075c59340198006093468e8779192e0064110808302ca01ec1cf83b719f6076c5d080f301a2030c07b80fd0f921f0c5fc80b5010e212c40a85a1079e31841a9805703f2008400f829309321cd409440218d461ab411a83ff085a01b401640199a3a1de464b81ab073e0edc0254003826e076c00c8003174633f406185af077600e40eb81310249000e00c80a7027e02c41d786730cf200841c681d90a42032c9df869908e24bac001818b01d6018c0948269057e063c18a413f8ef200640eb80958b36010c1dd80ef198e2f846418b0d02c612a460f835503b20eac6274043970a2de459c887d156d0066041822f078a04fc03d877902da05c40b58c8303ae000c04a8057161a33a41828e7500861ee400c88170b42313a0b8c08300f61de41e2822f16c2075c001809500ae2adc0ce83051cea010c3dc8019102e16845a9416d878a04fc0b6816b1672075c0608ab682db2f840eb80c1161905ae1dd808302ca030c0b380ed010e1f24425806f80f605941e2822f00ae0144182804302520b841ff806e827f2e8c013c3bb19fa03bc0eb802682632ca40558ce2823f45bc0984115822a04fc057811e827f04fc7cc413184de024202ac36b00aa1d22078c65904e503860708ea301e103e6098827a802f03e400b40d185ca005a007c00f01a10226044801682cf0d2c00b40bd801e02f20b2c461002d00de01b801682c3003c1b6415d8532005a0adc00f06b1055e0f3801682a30e6400b414d83ea005a0a5c00f082105261de8016828f210c00b40f181e2005a0a2c00f040504e61d88016826b084400b4117822e005a099c3b9002d04be0e480168257003c095400b8016005a093cfb9002d04961558016824307a400b4119801e1a1a088c00f0249043e00783108217003c43a41018de2005a07ece2b002d03de0c0801681e7457400b40ef9d36005a076cdbd002d03a6414801681cb20cc00b40e18bf2005a06ec00f1059036e5c0801681b3003c98440c5801e226a060c0c1002d030e07980168177031400b40ab8186005a051c00f2629026e08c8016812f043c00b4091801e1622039c893002d019626b801680af003c13c4049801e0f141ac806509c100b600280a2804f01cc00b4023868e173c058867301b1005e013802d05b6008c0ed8017033a293454b82df021a042c52f4017801e00b401386e306b2005c3fe84e0804f2aa40eb81db00ae2a2a011c023151e075c0118aa9001e008c00b802d06b20b6c2708091035e0e3430786cb004e0d1c339864d07f628443b98a56804f005c0138048812300b400b8049075e009e0708a108047076c27d802d002e0e3c01381d70582138402b810d0cb2008c1bc83af053e0b9c07680e5011b003c31d82db007208bc16b89851ca201a402e82e90cca4c2494281dd003a0342011c10d01360b7c01682db002e0b042708049035e19ac032802301ba066c01481c080cb0d1c389871680af00b402b8065075e0762032c017009228842e58a40804f076c0168a1915160b6c16f810d1496297404d8223004d015e00b8049141a21f4519402d83b6075c5078a23002e01242c8877f15562a9c16f810d14ce026c65087c50f7206cc4a1862b026a28d405a8029005a2952027c7c3102a1682016c00f06d60e9c0fc820501760c544108383262900ae33286948043003c1d784ef0b99005e01083130056008400b802d021a09b4046803f007a19541ab402d804200ac016403b811a013c40f80910452216c01e40178442008400b82ea805b00ec0288aa6802f00ec1f883f300ca06940d481a7005a005c04c8056802f00ac010810d002e044202bc00f00420e1c2c1802b0076014404d833300ae01ec16f80db024d01960078221091600ec1f88021005601443a9824b0622)))) (q (q (ReplayFast.packedGroup 6 0x1a4400886c506ae186419c8573000614948b7801d002f065c0ee4011801e004400282e1056e07aa008c36b001e0b84348808f0009003e00287fd000a196400787170e7643cc00880e7021202840f5801704a1004600780050e2e43cc39d801f0022002432c8753000201a433280a1030e4b7c0ed872d025203d427d810f087234946cd8d871b0221643cb84b2803f00143a980030a4a08bc1c786e30dc203142bf801f0cca11d438b401f845e0c343898118801f001432c82df0006149400f822f05b60e3c37186e10daa0084186829f044a1c4c39d81af05c619cc00782d7002a081c3744021803e1b54371836b071e001432c8001000614943a48713068e023200fc1db06d60014050801f000a19643a480690cce1d94389810901ea00840009113000e0b7c3a980030a4a094412782d705060a040fc8155028a019c0ee801d067a0e5c6aa81cf1b210086002865905be000401c80030a4a10542d1863f02ea057c094931100cd007e002865905be000401c80030a4a0c34073873b021203d400f84150da2057c0338128803f001405080e702120c3439d80050cb20944127801785ae0a0c14281488013001432c80030a4a00242358415002e4bec03b802105c200ac39d8251049e0b5c14280b101ea007a015c7fd0009008600480030a4a005c97d8077082a001432c802106ae1ff439d83cc804b1b841744021802e1d9400486410006149420a846b000a19644c2801f01ea0b6c19482e905ae1cec1b9401f8012000c292801725f601dc2dc8415000a19640008039206a40f47fa8ec7088a102481040178e2e0012008c0030a4a04b4067830c8013001432c817f00120d5c00286150ff900260eb8009028a001432c8753000202841f781290022048c06f80ad021e1ff2008c0050cb2076c0508129021200241f1800102020b5c19a87fd01ea142c8158d99207a3b1c7a7810b0062218c81f4009800a19643a980010006149400480110252005c0d280e70b8e36dc728866507fa005408f40178012001432c801102520afc000810903ae005c07a804905ae038c0804017a05640f47f284731d8d004605080048013001432c80011036065c0c14005800200e4001852509c2022c0a28113008203fc04387e5000213840a28113000614940458041001200e422181db031a00dc084815e8003000c2928221023a015c04584cd0022000400281db002e1d4c004810901ea11c472880210886007c0ce81070b5a400c07482d701aa02bc1318153203e122c0a14021800a04740ed801700123944238801101ea042400080030a4a022c1b5900705ae00843a4874505ce05d411c86fb0706061c0124021823a076c00b80090212004407a900705ae36640028e5108e21d4c00082210006149423a876526f603648b7851501f23aaa002c1db000200441108057099a000c292811d0116005c004830d0146042407a870d0e26001400f900705ae04ec33d81fd0caa0e8c24d803e803f000c0ef8443085a14a40ce81351831001600b80a3076a004408e800901ea0424000822100ae13340018525011640ac221819d000a16b416b80e90276195406a4017802204740018cff03be000c292811d011600440008d0b08860dac8f08221174a01f464d8e611cc616b402b84cd024e030c3e4902b109604247e982b5057213140be846309f20242004c2df00061494045835706720b8432a832d0bd200fa000c001023a1954004814f0442076c0eb8011000614940458057003e008424d80a50a3e13cc0c98187037a046c1168a2d010a0f8416b835716562e9400b8cfe8043076c008811d0006007c0108ba519fe049c061931d02a1008600f8001023a0dac32a80090e8a1bfc11081db0022015c26680030a4a022c16f810308ea042407a8005048a0b5c11680d302820e940cc84e902b201c46428349015201640664005800a401c801842d1d81007e08e80010caa08840ed80110006149404580570d16007c1128103014604ec234810901ea0e1416b86690932092200fc6a3023a08840ed81d70022015c26680030a4a022c5958ba519fe130c1dd81df02ce005c16a8087037a12648f240098002075c00880030a4a047404586d701f6007c010864f02f211a40048093022a197c33d830d165603045fe4009804204741b5800304421494045800101f6004432a8009003e193c0bc8469005a06640ac81db00ae133405a802b061a0ce4173868b076a03d4001809b0f3e1f0c41f8c9f02a22e1a016c50f030e024406b809f015e108c730402b80420dac0cc822102b200440ed8ba5016a015c266812f19fd00860408000803f0044000811d0caa002407d86eb0442015c245849926ca145c285811102c20dfc1c880db04720a6c122801103ae0e1c1738b2b0442076c0018525023a022c1b58199013e4ac400f81df085a2f8c06080dc803f365404b8d6c8013193c3aa40018006149408e808b06d6088402b832d007e1d2437386eb0a2e0fcc285801f016e06640008009049d007e1108057023a000c292808b007e4d9424c848b06d61d241968011031a007c01081110eae20442a9842b1cda1a847354021813201e200fc11d0442015c0018525011600fc24c848b065a004406e801f0222011c3568e80803f00440018525023a022c1c083930002398c1f58e870536077c1388be28023) (ReplayFast.packedGroup 5 0xac439080c9054a2f843458139183e120c01a822f00ae001466384e102d202840f787f68023002c002800100220f14058866b024e05743e18ce3102a0a942d08c7a8023030c00a80130021005600080030b5a075c01c859b07760492009c00101860eec09380890f92021c4258012800b002c00081d703b6000c5868ab7000a0eec09380c30052022407787c915da021c42582a50b36004e08e806e801700040eb81db00160f140098b0d156e2b8c00285e70756076456b40138002002c1e281db00262e145d18b53167201943c183ab033a07642c7836100e5004e00583c50002000c2d68013002a2f846278783075633a40ec858f029a307a00ac0130002002c1e281d703b6000c0618065002a2ed41a883bb075603bc0ec830b00c2042416b82670516401200ac3bb01a1004e00583c500230004013400b8002076c00583bf0cd6004467e8ba3000a05746714011877e0eac3c180390002075c0ed800307420d9c36e81d906160ed41b0800f198e2de45818ccf182e31ec2d5839f012a03a409982670ce60aa404383530ca20cac744400f8002075c0078b0d156e172c56b400f80020d840ab400b83ae00045a98c4f15c63114004c0c3024100160eb8b290003076c008800b000a004c5f280bb001e0b6c62980010012015c2708039000614945c4806b0b5a00a40928c870f4e0d8c0eb80a10cb21c5c10982ef00b61cb2009c00b000a003c16d8c530002002402b84e10006076c5c480290046321a008c00b000a0004665400b83b60004002800b03ae2c1c5be8871024e03443e28bdb0f720412005c00f05b600140eb800b02ee0cd4335839d028e03840ed8abb077603ba005c1d7001e0b6c002800300160ba4156866b073a038458b804509d6045c0ed8aba8017075c00782db000a000c005839d03b6004458b8abb008a13ac08b4011824221f40618b3a8017003c058800b050a0d1c004800100ae138438b864303d5002e000800900ae138400783470daa00e40018525001613e400a801080170004005800900ae1384007834701621d4401c80912502004c008c05d0d861c5a007c001000a0062004c22f000a0004003803904622cac67f815701861062002c0050cb2003c170869100221b140ca8001001e0d5c0088613004a001c002865905c21a4436286190c2e15cc00480030a4a147c00e801b002e06940d1800b032e011c15d81dd0b16007c055847f161e36440618ab8803f355c6b58a3b1ae9006e00782e100061494002865906ae004430c826f018d005e00782e100061494002865906ae004430c86910d8a15cc3a9800101220abc00d8016803b001432c800f05c2)) (q (ReplayFast.packedGroup 2 0x76c0028b85174601941c780a700160f141d782ff001e2de2005c00103b600145d181d7045e000c2928043023a015c0288305007500160058001045e000c292801119fa00a464180c9054a0f1c158868b17c21c8402b8139183e120c01a8005023a00341f68305007d001600880010016000c0148c8319fa) (q (ReplayFast.packedGroup 1 0x1a001c2210006133402b40038016001400081db1742030c00185ab1a3a04740ef807f192e03243458151108a1f34093400b800a000467d40058002) (ReplayFast.packedGroup 0 0x3ae00040028b270016076c5d080030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34949 : (runProg 6 (evenMask 217) (s34949,get4 s34949 0) p34949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h32 h56 h64 h72 h76 h80 h84 h96 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u56 (R u32 Z3273 32) 56) 64)
  have u62 := (R u64 (R u56 (R u32 Z3279 32) 56) 64)
  have u60 := (R u64 (R u56 (R u32 Z3282 32) 56) 64)
  have u48 := (R u64 (R u56 (R u32 Z3284 32) 56) 64)
  have good : Claims4 f s34949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R Z7108 u24 24),(R u1 Z3 1)⟩,⟨(R u84 Z924 84),(R Z4755 u72 72),(R Z7680 u24 24),(R u84 Z924 84)⟩,⟨Z1770,(R Z5516 u48 48),Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z6434,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3843,(R Z7235 u24 24),(R u65 Z129 65)⟩,⟨Z1132,(R (R Z4873 u60 60) u72 72),Z7844,Z1132⟩,⟨Z1945,(R (R Z5682 u48 48) u103 103),Z1945,Z1945⟩,⟨(R Z2782 u120 120),(R Z6630 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z343,(R Z4172 u48 48),Z7366,Z343⟩,⟨Z1329,(R Z5160 u48 48),Z1329,Z1329⟩,⟨Z2150,(R (R Z5844 u48 48) u60 60),Z2150,Z2150⟩,⟨Z3015,(R Z6824 u24 24),Z3015,Z3015⟩⟩,⟨⟨Z555,(R Z4496 u48 48),(R Z7575 u24 24),Z555⟩,⟨(R u93 Z1488 93),(R Z5286 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6102,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R (R Z6975 u24 24) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R Z7130 u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z1016 84),(R (R Z4781 u60 60) u72 72),Z7725,(R u84 Z1016 84)⟩,⟨Z1821,(R (R Z5564 u62 62) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2577 49),(R (R Z6468 u24 24) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z3982 u72 72),Z7278,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1160,(R (R (R Z4895 u48 48) u60 60) u72 72),Z1160,Z1160⟩,⟨Z1966,Z5755,Z1966,Z1966⟩,⟨(R u56 Z2841 56),Z6680,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4218,Z7495,(R u1 Z408 1)⟩,⟨Z1360,(R (R Z5184 u48 48) u60 60),Z1360,Z1360⟩,⟨Z2187,Z5935,Z2187,Z2187⟩,⟨Z3038,Z6845,Z3038,Z3038⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4585 u63 63),Z7599,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5310 u60 60) u62 62),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6164,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3393,Z7004,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R Z7154 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z1032 84),(R (R Z4823 u60 60) u72 72),Z7754,(R u84 Z1032 84)⟩,⟨Z1837,Z5619,Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z6514,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z261,(R (R Z4018 u72 72) u103 103),Z7324,Z261⟩,⟨Z1190,Z5090,Z1190,Z1190⟩,⟨Z1996,(R (R Z5788 u62 62) u63 63),Z1996,Z1996⟩,⟨(R u113 Z2928 113),(R Z6736 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4252 u63 63),Z7520,(R Z483 u12 12)⟩,⟨Z1404,Z5229,Z1404,Z1404⟩,⟨Z2233,(R Z6002 u108 108),Z2233,Z2233⟩,⟨(R (R Z3099 u108 108) u128 128),Z6874,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4632 u48 48) u103 103),(R Z7634 u24 24),Z724⟩,⟨(R u29 Z1567 29),(R Z5451 u60 60),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6246 u24 24),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3458,Z7054,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z7204,(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R Z4843 u72 72),Z7789,(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),(R (R Z5650 u60 60) u62 62),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),(R Z6574 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4122,Z7343,(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5122 u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5814 u60 60) u62 62),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2983,Z6796,Z2983,Z2983⟩⟩,⟨⟨Z531,Z4432,Z7543,Z531⟩,⟨(R u84 Z1448 84),(R Z5255 u60 60),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2299 45),Z6052,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3208 u128 128),Z6946,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4686 u62 62),(R (R Z7653 u24 24) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R (R Z5485 u60 60) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2513 113),(R Z6376 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z7086,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z7112 u24 24),(R u1 Z9 1)⟩,⟨Z936,(R Z4762 u72 72),Z7691,Z936⟩,⟨Z1788,(R Z5529 u60 60),Z1788,Z1788⟩,⟨(R u113 Z2550 113),Z6444,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z148,Z3852,Z7248,Z148⟩,⟨Z1136,(R (R (R Z4878 u48 48) u72 72) u103 103),Z1136,Z1136⟩,⟨Z1950,(R Z5693 u48 48),Z1950,Z1950⟩,⟨(R Z2786 u120 120),(R Z6638 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4183 u62 62),Z7375,(R (R Z350 u72 72) u103 103)⟩,⟨Z1343,(R Z5166 u103 103),Z1343,Z1343⟩,⟨Z2159,(R (R Z5851 u60 60) u63 63),Z2159,Z2159⟩,⟨(R Z3023 u60 60),Z6829,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4510 u63 63),Z7580,(R u76 Z593 76)⟩,⟨(R u93 Z1492 93),(R (R Z5291 u63 63) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6120,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,(R Z6980 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7137,(R u65 Z31 65)⟩,⟨(R u84 Z1020 84),(R Z4801 u72 72),Z7736,(R u84 Z1020 84)⟩,⟨Z1825,(R Z5575 u62 62),Z1825,Z1825⟩,⟨(R u49 Z2587 49),(R Z6476 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3994 u72 72),Z7309,(R u65 Z221 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z4902 u60 60) u63 63) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1971,(R Z5762 u103 103),Z1971,Z1971⟩,⟨(R u56 Z2846 56),Z6684,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4226,(R Z7503 u24 24),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z5191 u60 60) u63 63),Z1369,Z1369⟩,⟨Z2194,Z5964,Z2194,Z2194⟩,⟨Z3044,Z6851,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4594,(R Z7605 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5426 u48 48),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,(R Z6188 u24 24),Z2382,Z2382⟩,⟨Z3410,Z7022,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,Z7163,(R u65 Z64 65)⟩,⟨(R u84 Z1036 84),(R Z4829 u72 72),Z7770,(R u84 Z1036 84)⟩,⟨Z1848,(R Z5624 u63 63),Z1848,Z1848⟩,⟨Z2628,Z6528,Z2628,Z2628⟩⟩,⟨⟨Z268,(R Z4027 u72 72),Z7328,Z268⟩,⟨Z1195,(R Z5099 u60 60),Z1195,Z1195⟩,⟨Z2001,(R (R Z5794 u62 62) u103 103),Z2001,Z2001⟩,⟨Z2942,Z6743,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z497 76),Z4332,Z7525,(R u76 Z497 76)⟩,⟨Z1408,(R Z5234 u63 63),Z1408,Z1408⟩,⟨(R Z2237 u108 108),Z6010,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6889 u24 24),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4643 u62 62) u103 103),(R Z7638 u24 24),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5465 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),Z6256,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3464,Z7058,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R Z7208 u108 108),(R u1 Z101 1)⟩,⟨Z1091,(R (R Z4848 u63 63) u72 72),(R Z7800 u108 108),Z1091⟩,⟨(R u109 Z1905 109),(R Z5664 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6582,Z2731,Z2731⟩⟩,⟨⟨Z300,Z4138,Z7353,Z300⟩,⟨(R u93 Z1293 93),Z5132,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R (R Z5820 u60 60) u103 103),Z2083,Z2083⟩,⟨Z2987,(R Z6806 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R Z535 u12 12),Z4442,(R Z7549 u108 108),(R Z535 u12 12)⟩,⟨(R u76 Z1455 76),(R Z5269 u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2306 45),(R Z6056 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3259 u128 128),Z6950,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4702 u48 48) u62 62),(R Z7657 u24 24),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R Z5491 u60 60),Z1737,Z1737⟩,⟨(R u113 Z2517 113),Z6408,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,Z7093,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z7118,(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R (R Z4767 u63 63) u72 72),(R Z7698 u108 108),(R Z960 u20 20)⟩,⟨(R Z1812 u103 103),(R Z5549 u62 62),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),(R Z6452 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3857,Z7257,(R Z164 u20 20)⟩,⟨Z1140,(R Z4883 u72 72),Z1140,Z1140⟩,⟨Z1956,(R (R Z5699 u48 48) u60 60),Z1956,Z1956⟩,⟨Z2828,Z6654,Z2828,Z2828⟩⟩,⟨⟨Z357,Z4194,Z7383,Z357⟩,⟨Z1351,(R (R Z5171 u63 63) u103 103),Z1351,Z1351⟩,⟨Z2179,(R (R Z5860 u60 60) u62 62),Z2179,Z2179⟩,⟨Z3029,Z6834,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z599 76),(R Z4559 u103 103),(R Z7590 u108 108),(R u76 Z599 76)⟩,⟨(R u93 Z1496 93),(R Z5296 u62 62),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6130,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3352,(R Z6985 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7141,(R u1 Z36 1)⟩,⟨(R u84 Z1024 84),(R (R Z4808 u48 48) u72 72),(R Z7741 u108 108),(R u84 Z1024 84)⟩,⟨Z1829,(R (R Z5580 u48 48) u63 63),Z1829,Z1829⟩,⟨(R u49 Z2591 49),(R Z6484 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4003 u72 72),(R Z7313 u108 108),(R u65 Z233 65)⟩,⟨Z1178,Z5064,Z1178,Z1178⟩,⟨Z1975,(R (R Z5767 u63 63) u103 103),Z1975,Z1975⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6719 u24 24),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4236 u48 48),(R Z7507 u24 24),(R u65 Z452 65)⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨Z2209,(R Z5982 u24 24),Z2209,Z2209⟩,⟨Z3048,Z6857,Z3048,Z3048⟩⟩,⟨⟨(R Z692 u16 16),(R Z4614 u62 62),Z7609,(R Z692 u16 16)⟩,⟨(R u93 Z1536 93),Z5437,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z6204,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3424,Z7039,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,Z7175,(R u65 Z68 65)⟩,⟨(R u84 Z1040 84),(R (R Z4833 u48 48) u72 72),Z7774,(R u84 Z1040 84)⟩,⟨Z1856,(R (R Z5630 u62 62) u103 103),Z1856,Z1856⟩,⟨(R u84 Z2664 84),(R Z6542 u108 108),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z282,(R (R Z4038 u60 60) u72 72),(R Z7334 u24 24),Z282⟩,⟨Z1199,Z5108,Z1199,Z1199⟩,⟨Z2034,(R Z5800 u62 62),Z2034,Z2034⟩,⟨(R Z2970 u60 60),(R Z6767 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4342,Z7534,(R u76 Z501 76)⟩,⟨Z1412,(R Z5242 u48 48),Z1412,Z1412⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6905 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4647 u63 63) u103 103),(R Z7644 u24 24),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5471 u62 62),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6274,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,Z7062,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,Z7219,(R u65 Z115 65)⟩,⟨Z1114,(R Z4862 u72 72),Z7805,Z1114⟩,⟨Z1928,(R Z5670 u62 62),Z1928,Z1928⟩,⟨Z2768,Z6596,Z2768,Z2768⟩⟩,⟨⟨Z308,Z4154,Z7357,Z308⟩,⟨Z1310,Z5148,Z1310,Z1310⟩,⟨(R u109 Z2115 109),(R (R Z5826 u62 62) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2991,(R Z6811 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z542 76),(R Z4458 u60 60),(R Z7567 u24 24),(R u76 Z542 76)⟩,⟨(R u29 Z1474 29),(R Z5275 u62 62),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R Z6074 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,(R Z6959 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z900,(R (R Z4708 u48 48) u63 63),(R Z7662 u24 24),Z900⟩,⟨Z1755,(R Z5498 u63 63),Z1755,Z1755⟩,⟨Z2522,Z6416,Z2522,Z2522⟩,⟨Z3538,Z7098,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z7122,(R u65 Z23 65)⟩,⟨(R u84 Z970 84),(R (R Z4776 u72 72) u103 103),(R Z7705 u108 108),(R u84 Z970 84)⟩,⟨(R Z1817 u103 103),(R Z5559 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6460 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3875,Z7262,(R u84 (R u76 Z175 76) 84)⟩,⟨Z1145,(R (R Z4889 u48 48) u72 72),Z1145,Z1145⟩,⟨Z1962,(R (R Z5706 u60 60) u63 63),Z1962,Z1962⟩,⟨(R (R Z2836 u103 103) u120 120),Z6668,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4206,Z7491,(R (R Z377 u16 16) u24 24)⟩,⟨Z1356,(R Z5178 u48 48),Z1356,Z1356⟩,⟨(R Z2183 u108 108),(R (R (R Z5867 u48 48) u60 60) u63 63),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3033,(R Z6841 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4568,Z7594,(R (R u76 Z615 76) u108 108)⟩,⟨Z1500,(R Z5302 u63 63),Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R Z6142 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3373,(R Z6994 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,Z7148,(R u1 Z40 1)⟩,⟨(R u84 Z1028 84),(R Z4814 u72 72),(R Z7749 u108 108),(R u84 Z1028 84)⟩,⟨Z1833,(R Z5612 u48 48),Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6498,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z251,(R Z4012 u72 72),Z7318,Z251⟩,⟨Z1182,(R Z5071 u62 62),Z1182,Z1182⟩,⟨Z1986,(R Z5777 u62 62),Z1986,Z1986⟩,⟨(R u49 Z2895 49),Z6723,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z466,(R Z4247 u62 62),Z7512,Z466⟩,⟨Z1395,(R Z5219 u60 60),Z1395,Z1395⟩,⟨Z2229,Z5990,Z2229,Z2229⟩,⟨Z3080,(R Z6865 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u80 Z708 80),(R Z4620 u63 63),(R Z7616 u108 108),(R u80 Z708 80)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5444,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u109 Z2421 109),Z6220,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3452,Z7043,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3732,Z7180,Z87⟩,⟨(R u29 Z1050 29),(R Z4839 u72 72),(R Z7779 u108 108),(R u29 Z1050 29)⟩,⟨(R Z1865 u108 108),(R Z5641 u62 62),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2674 84),Z6550,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z292,(R (R Z4044 u62 62) u72 72),(R Z7338 u24 24),Z292⟩,⟨Z1254,(R Z5114 u63 63),Z1254,Z1254⟩,⟨(R u56 Z2046 56),(R Z5806 u63 63),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2976,Z6774,Z2976,Z2976⟩⟩,⟨⟨Z512,(R Z4362 u62 62),(R Z7539 u108 108),Z512⟩,⟨(R u84 Z1441 84),(R Z5250 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R (R Z2265 u12 12) u48 48) u60 60),Z6036,(R (R (R Z2265 u12 12) u48 48) u60 60),(R (R (R Z2265 u12 12) u48 48) u60 60)⟩,⟨Z3202,Z6918,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z807 80),(R Z4666 u62 62),(R Z7648 u24 24),(R u80 Z807 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5478 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6354 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,Z7082,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R Z7229 u24 24),(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),(R (R Z4867 u63 63) u72 72),(R Z7824 u108 108),(R Z1121 u24 24)⟩,⟨Z1939,(R Z5675 u48 48),Z1939,Z1939⟩,⟨Z2778,Z6614,Z2778,Z2778⟩⟩,⟨⟨Z320,Z4162,Z7362,Z320⟩,⟨Z1323,(R Z5152 u48 48),Z1323,Z1323⟩,⟨Z2133,(R (R (R Z5831 u48 48) u63 63) u103 103),Z2133,Z2133⟩,⟨Z2996,(R Z6820 u24 24),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z546 76),(R Z4483 u103 103),(R (R Z7571 u24 24) u108 108),(R u76 Z546 76)⟩,⟨(R u93 Z1484 93),(R Z5282 u60 60),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6082,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R Z6971 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4730 u62 62) u63 63),(R (R Z7667 u24 24) u108 108),(R u84 Z920 84)⟩,⟨Z1761,(R (R Z5506 u60 60) u62 62),Z1761,Z1761⟩,⟨(R u49 Z2526 49),(R Z6424 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,Z7102,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R Z7109 u24 24),(R u1 Z5 1)⟩,⟨Z926,(R Z4756 u72 72),Z7688,Z926⟩,⟨Z1774,Z5522,Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z6436,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3847,Z7238,(R u65 Z130 65)⟩,⟨Z1133,(R (R Z4874 u62 62) u72 72),Z7846,Z1133⟩,⟨Z1946,(R (R Z5684 u60 60) u103 103),Z1946,Z1946⟩,⟨(R Z2783 u120 120),(R Z6632 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4178 u60 60),(R Z7370 u108 108),(R Z347 u72 72)⟩,⟨Z1330,(R Z5162 u60 60),Z1330,Z1330⟩,⟨Z2151,(R (R Z5845 u48 48) u62 62),Z2151,Z2151⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z6825 u24 24),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z557,(R Z4502 u60 60),(R Z7576 u24 24),Z557⟩,⟨(R u93 Z1489 93),(R (R Z5287 u48 48) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6104,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,(R Z6976 u24 24),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z7131,(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),(R (R Z4782 u62 62) u72 72),Z7733,(R u84 Z1017 84)⟩,⟨Z1822,(R (R Z5565 u63 63) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2578 49),(R Z6470 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,(R Z3983 u72 72),Z7285,Z194⟩,⟨Z1165,(R (R (R Z4896 u48 48) u62 62) u72 72),Z1165,Z1165⟩,⟨Z1967,(R Z5758 u60 60),Z1967,Z1967⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6681,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u1 Z415 1),Z4219,Z7499,(R u1 Z415 1)⟩,⟨Z1362,(R (R Z5185 u48 48) u62 62),Z1362,Z1362⟩,⟨(R Z2188 u108 108),Z5956,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3041,Z6848,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4588 u63 63),Z7600,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5311 u60 60) u63 63),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6184,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3395,(R Z7009 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R Z7156 u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z1033 84),(R (R Z4824 u62 62) u72 72),Z7760,(R u84 Z1033 84)⟩,⟨Z1838,(R Z5620 u48 48),Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6516,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z262,(R (R Z4019 u72 72) u103 103),(R Z7325 u108 108),Z262⟩,⟨Z1191,Z5092,Z1191,Z1191⟩,⟨Z1998,(R Z5790 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2933 113),Z6737,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4314,Z7522,(R u76 Z488 76)⟩,⟨Z1405,(R Z5230 u48 48),Z1405,Z1405⟩,⟨Z2234,(R Z6004 u108 108),Z2234,Z2234⟩,⟨(R Z3100 u128 128),Z6875,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z741,(R (R Z4638 u60 60) u103 103),(R Z7635 u24 24),Z741⟩,⟨(R u93 Z1590 93),(R Z5452 u62 62),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z6248 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,Z7055,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,Z7205,(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R (R Z4844 u48 48) u72 72),(R Z7797 u108 108),(R u93 Z1077 93)⟩,⟨Z1871,(R (R Z5651 u60 60) u63 63),Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z6576 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4123,Z7345,(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5124 u60 60),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5815 u60 60) u63 63),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2984,Z6797,Z2984,Z2984⟩⟩,⟨⟨Z532,Z4434,Z7544,Z532⟩,⟨(R u76 Z1449 76),(R Z5256 u62 62),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2300 45),(R Z6053 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3209,(R Z6947 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4698 u48 48) u60 60),(R Z7654 u24 24),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,(R (R Z5486 u62 62) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z6382,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,Z7087,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R Z7113 u24 24),(R u1 Z10 1)⟩,⟨(R Z957 u20 20),(R (R Z4763 u48 48) u72 72),Z7692,(R Z957 u20 20)⟩,⟨Z1789,Z5544,Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R Z6449 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z154,Z3854,(R Z7250 u108 108),Z154⟩,⟨Z1137,(R (R (R Z4880 u60 60) u72 72) u103 103),Z1137,Z1137⟩,⟨Z1951,(R Z5695 u60 60),Z1951,Z1951⟩,⟨Z2787,(R Z6640 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4184 u62 62),(R Z7377 u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1347,(R (R Z5167 u48 48) u103 103),Z1347,Z1347⟩,⟨Z2170,(R (R Z5852 u62 62) u63 63),Z2170,Z2170⟩,⟨(R (R Z3024 u60 60) u63 63),Z6830,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4512 u63 63),(R Z7581 u108 108),(R u76 Z594 76)⟩,⟨(R u93 Z1493 93),Z5292,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,(R Z6122 u24 24),Z2329,Z2329⟩,⟨Z3337,Z6982,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7138 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z1021 84),(R Z4803 u72 72),Z7737,(R u84 Z1021 84)⟩,⟨Z1826,(R Z5576 u63 63),Z1826,Z1826⟩,⟨(R u49 Z2588 49),(R Z6478 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3995 u72 72),Z7310,(R u65 Z226 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z4903 u62 62) u63 63) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1972,(R (R Z5763 u48 48) u103 103),Z1972,Z1972⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6694,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4227,(R Z7504 u24 24),(R u65 Z441 65)⟩,⟨Z1370,(R (R Z5192 u62 62) u63 63),Z1370,Z1370⟩,⟨Z2197,Z5968,Z2197,Z2197⟩,⟨Z3045,Z6852,Z3045,Z3045⟩⟩,⟨⟨Z671,(R Z4604 u48 48),Z7606,Z671⟩,⟨(R u93 Z1533 93),Z5431,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),Z6191,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3413,Z7023,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,Z7165,(R u65 Z65 65)⟩,⟨(R u84 Z1037 84),(R (R Z4830 u72 72) u103 103),Z7771,(R u84 Z1037 84)⟩,⟨Z1850,(R Z5626 u103 103),Z1850,Z1850⟩,⟨(R (R Z2652 u20 20) u60 60),Z6534,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z269,(R (R Z4030 u48 48) u72 72),Z7329,Z269⟩,⟨Z1196,(R Z5100 u62 62),Z1196,Z1196⟩,⟨Z2002,(R (R Z5795 u63 63) u103 103),Z2002,Z2002⟩,⟨Z2946,(R Z6752 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z498 76),Z4334,Z7531,(R u76 Z498 76)⟩,⟨Z1409,Z5237,Z1409,Z1409⟩,⟨(R Z2238 u108 108),Z6012,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6890,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4644 u62 62) u103 103),(R Z7640 u24 24),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),Z5466,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2495 49),Z6260,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3465,Z7059,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R Z7215 u24 24),(R u1 Z102 1)⟩,⟨Z1095,(R Z4859 u72 72),(R Z7801 u108 108),Z1095⟩,⟨(R u109 Z1906 109),Z5666,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6584,Z2734,Z2734⟩⟩,⟨⟨Z302,Z4142,Z7354,Z302⟩,⟨Z1304,(R Z5133 u48 48),Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R Z5822 u63 63) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2988,Z6807,Z2988,Z2988⟩⟩,⟨⟨(R Z536 u12 12),Z4446,(R Z7550 u108 108),(R Z536 u12 12)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5270,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u45 Z2312 45),Z6062,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3260 u128 128),Z6951,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4703 u48 48) u62 62),(R Z7658 u24 24),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R Z5493 u63 63),Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z6410,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3533,(R Z7095 u24 24),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7119,(R u65 Z20 65)⟩,⟨(R u84 Z967 84),(R Z4769 u72 72),Z7699,(R u84 Z967 84)⟩,⟨(R Z1813 u103 103),(R Z5550 u63 63),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6454 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3861,(R Z7258 u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨Z1142,(R (R Z4886 u60 60) u72 72),Z1142,Z1142⟩,⟨Z1957,(R (R Z5700 u48 48) u62 62),Z1957,Z1957⟩,⟨Z2831,Z6656,Z2831,Z2831⟩⟩,⟨⟨Z360,Z4199,Z7390,Z360⟩,⟨Z1353,(R Z5173 u48 48),Z1353,Z1353⟩,⟨Z2180,(R (R Z5861 u60 60) u63 63),Z2180,Z2180⟩,⟨Z3030,Z6836,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4560 u103 103),Z7591,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1497 93),(R Z5297 u63 63),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6132,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3355,Z6989,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7143,(R u1 Z37 1)⟩,⟨(R u84 Z1025 84),(R (R Z4810 u60 60) u72 72),Z7742,(R u84 Z1025 84)⟩,⟨Z1830,(R (R Z5586 u62 62) u63 63),Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R Z6486 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,(R Z4009 u72 72),Z7314,Z244⟩,⟨Z1179,Z5066,Z1179,Z1179⟩,⟨Z1976,Z5768,Z1976,Z1976⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6720,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z455,(R Z4242 u60 60),(R Z7508 u24 24),Z455⟩,⟨Z1382,Z5215,Z1382,Z1382⟩,⟨Z2210,(R Z5983 u24 24),Z2210,Z2210⟩,⟨Z3049,Z6858,Z3049,Z3049⟩⟩,⟨⟨(R Z694 u16 16),(R Z4615 u62 62),(R Z7612 u108 108),(R Z694 u16 16)⟩,⟨(R Z1552 u96 96),(R Z5438 u48 48),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2411 109),(R Z6208 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3427,Z7040,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3726,(R Z7176 u24 24),(R u65 Z69 65)⟩,⟨(R u84 Z1041 84),(R (R Z4835 u60 60) u72 72),(R Z7776 u108 108),(R u84 Z1041 84)⟩,⟨Z1857,(R (R Z5631 u63 63) u103 103),Z1857,Z1857⟩,⟨Z2668,(R Z6544 u108 108),Z2668,Z2668⟩⟩,⟨⟨Z283,(R (R Z4039 u60 60) u72 72),(R Z7335 u24 24),Z283⟩,⟨Z1200,Z5109,Z1200,Z1200⟩,⟨(R u56 Z2036 56),(R Z5801 u63 63),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z2972 u60 60) u62 62),Z6769,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z503,(R Z4350 u48 48),Z7535,Z503⟩,⟨Z1413,(R Z5244 u60 60),Z1413,Z1413⟩,⟨Z2244,Z6024,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6906,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4648 u63 63) u103 103),(R (R Z7645 u24 24) u108 108),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5472 u63 63),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6280,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,Z7063,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,Z7221,(R u65 Z116 65)⟩,⟨(R Z1116 u24 24),(R (R Z4863 u48 48) u72 72),Z7810,(R Z1116 u24 24)⟩,⟨Z1931,(R Z5671 u63 63),Z1931,Z1931⟩,⟨Z2769,Z6608,Z2769,Z2769⟩⟩,⟨⟨Z309,Z4156,Z7358,Z309⟩,⟨Z1315,(R Z5149 u103 103),Z1315,Z1315⟩,⟨(R u109 Z2116 109),(R (R Z5827 u63 63) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2993,Z6813,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z543 76),(R Z4462 u62 62),(R Z7568 u24 24),(R u76 Z543 76)⟩,⟨(R u29 Z1477 29),(R Z5276 u63 63),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R Z6076 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,Z6961,Z3317,Z3317⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4722 u60 60) u62 62),(R Z7663 u24 24),(R Z904 u20 20)⟩,⟨Z1756,(R (R Z5500 u48 48) u60 60),Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z6418,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,Z7099,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,Z7125,(R u65 Z24 65)⟩,⟨(R u84 Z971 84),(R Z4777 u72 72),(R Z7712 u108 108),(R u84 Z971 84)⟩,⟨Z1818,(R Z5560 u103 103),Z1818,Z1818⟩,⟨Z2574,(R Z6462 u24 24),Z2574,Z2574⟩⟩,⟨⟨(R u84 Z177 84),Z3881,(R Z7265 u108 108),(R u84 Z177 84)⟩,⟨Z1146,(R (R Z4891 u60 60) u72 72),Z1146,Z1146⟩,⟨Z1963,(R (R Z5707 u62 62) u63 63),Z1963,Z1963⟩,⟨(R (R Z2837 u103 103) u120 120),Z6674,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4207,Z7492,(R (R Z378 u16 16) u24 24)⟩,⟨Z1357,(R Z5180 u60 60),Z1357,Z1357⟩,⟨(R Z2184 u108 108),(R (R (R Z5868 u48 48) u62 62) u63 63),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3034,Z6842,Z3034,Z3034⟩⟩,⟨⟨Z618,(R Z4579 u60 60),Z7595,Z618⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z5304 u48 48) u60 60),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u109 Z2360 109),Z6146,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3375,Z6996,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,Z7150,(R u1 Z41 1)⟩,⟨(R u84 Z1029 84),(R Z4819 u72 72),(R Z7750 u108 108),(R u84 Z1029 84)⟩,⟨Z1834,(R Z5615 u62 62),Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6500,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z257,(R Z4014 u72 72),(R Z7320 u24 24),Z257⟩,⟨Z1184,(R Z5072 u63 63),Z1184,Z1184⟩,⟨Z1987,(R (R Z5780 u48 48) u60 60),Z1987,Z1987⟩,⟨Z2916,(R Z6724 u108 108),Z2916,Z2916⟩⟩,⟨⟨Z476,(R Z4248 u62 62),Z7513,Z476⟩,⟨Z1396,(R Z5221 u63 63),Z1396,Z1396⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨Z3082,(R Z6866 u108 108),Z3082,Z3082⟩⟩,⟨⟨Z714,(R Z4622 u103 103),Z7618,Z714⟩,⟨(R u32 (R u29 Z1556 29) 32),(R Z5446 u103 103),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u109 Z2424 109),Z6228,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3454,Z7044,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7182,Z88⟩,⟨(R u29 Z1051 29),(R Z4840 u72 72),Z7782,(R u29 Z1051 29)⟩,⟨(R Z1866 u108 108),(R (R Z5644 u48 48) u60 60),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2675 u120 120),Z6552,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z293,(R (R Z4046 u63 63) u72 72),(R Z7339 u24 24),Z293⟩,⟨(R u29 Z1255 29),Z5117,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2049 56),(R (R Z5808 u48 48) u60 60),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2978,Z6776,Z2978,Z2978⟩⟩,⟨⟨Z524,(R Z4391 u103 103),Z7540,Z524⟩,⟨(R u76 Z1442 76),Z5251,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6038,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3205 u128 128),(R Z6920 u24 24),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4668 u62 62),(R Z7649 u24 24),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5480 u63 63),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6356 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,(R Z7083 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R Z7230 u24 24),(R u65 Z126 65)⟩,⟨Z1124,(R (R Z4868 u72 72) u103 103),(R Z7825 u108 108),Z1124⟩,⟨Z1940,(R Z5677 u60 60),Z1940,Z1940⟩,⟨Z2779,Z6618,Z2779,Z2779⟩⟩,⟨⟨Z321,(R Z4169 u48 48),(R Z7363 u108 108),Z321⟩,⟨Z1324,(R Z5154 u60 60),Z1324,Z1324⟩,⟨Z2136,(R (R (R Z5835 u60 60) u62 62) u103 103),Z2136,Z2136⟩,⟨Z2997,(R Z6821 u24 24),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z547 76),Z4486,(R Z7572 u24 24),(R u76 Z547 76)⟩,⟨(R u93 Z1485 93),(R Z5283 u62 62),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6084,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,(R Z6972 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4731 u62 62) u63 63),(R (R Z7668 u24 24) u108 108),(R u84 Z921 84)⟩,⟨Z1762,(R (R Z5507 u60 60) u63 63),Z1762,Z1762⟩,⟨(R u49 Z2527 49),Z6428,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,Z7103,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,(R Z7110 u24 24),(R u1 Z7 1)⟩,⟨Z927,(R Z4758 u72 72),Z7689,Z927⟩,⟨Z1786,Z5526,Z1786,Z1786⟩,⟨(R u49 Z2532 49),Z6440,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z139,Z3848,Z7239,Z139⟩,⟨Z1134,(R (R Z4875 u63 63) u72 72),Z1134,Z1134⟩,⟨Z1947,(R (R Z5685 u62 62) u103 103),Z1947,Z1947⟩,⟨(R Z2784 u120 120),(R Z6634 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4179 u60 60),Z7371,(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,(R Z5163 u62 62),Z1341,Z1341⟩,⟨Z2152,(R (R Z5846 u48 48) u63 63),Z2152,Z2152⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z6826 u24 24),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z564,(R Z4503 u60 60),Z7578,Z564⟩,⟨(R u93 Z1490 93),(R (R Z5289 u60 60) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6106,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R Z6977 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,Z7133,(R u65 Z29 65)⟩,⟨(R u84 Z1018 84),(R (R Z4783 u63 63) u72 72),(R Z7734 u108 108),(R u84 Z1018 84)⟩,⟨Z1823,(R Z5567 u48 48),Z1823,Z1823⟩,⟨(R u49 Z2579 49),(R Z6472 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3990 u72 72),Z7307,(R u1 Z195 1)⟩,⟨Z1167,(R (R (R Z4897 u48 48) u63 63) u72 72),Z1167,Z1167⟩,⟨Z1968,(R Z5759 u62 62),Z1968,Z1968⟩,⟨(R u56 Z2843 56),Z6682,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z429,(R Z4222 u103 103),(R Z7501 u24 24),Z429⟩,⟨Z1365,(R (R Z5186 u48 48) u63 63),Z1365,Z1365⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨Z3042,(R Z6849 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4590 u103 103),Z7601,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5312 u62 62) u63 63),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),(R Z6186 u24 24),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3399,Z7010,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,Z7158,(R u65 Z62 65)⟩,⟨(R u84 Z1034 84),(R (R Z4825 u63 63) u72 72),Z7761,(R u84 Z1034 84)⟩,⟨Z1845,(R Z5622 u60 60),Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z6520,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,(R Z4022 u72 72),Z7326,Z263⟩,⟨Z1193,Z5096,Z1193,Z1193⟩,⟨Z1999,(R (R Z5791 u48 48) u103 103),Z1999,Z1999⟩,⟨(R u113 Z2934 113),Z6739,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4318,Z7523,(R u76 Z489 76)⟩,⟨Z1406,(R Z5232 u60 60),Z1406,Z1406⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨(R (R Z3101 u108 108) u128 128),Z6876,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z742,(R (R Z4639 u60 60) u103 103),(R (R Z7636 u24 24) u108 108),Z742⟩,⟨(R u93 Z1591 93),(R Z5453 u63 63),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z6252,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3462,(R Z7056 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,Z7206,(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R (R Z4846 u60 60) u72 72),(R Z7798 u108 108),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),(R (R Z5652 u62 62) u63 63),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z6578,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z298,Z4130,(R Z7346 u108 108),Z298⟩,⟨(R u93 Z1287 93),(R Z5126 u63 63),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5816 u62 62) u63 63),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2985,Z6798,Z2985,Z2985⟩⟩,⟨⟨(R Z533 u12 12),(R Z4438 u103 103),(R Z7546 u108 108),(R Z533 u12 12)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z5257 u63 63),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2303 45),(R Z6054 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3255,Z6948,Z3255,Z3255⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4700 u48 48) u60 60),(R Z7655 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R (R Z5487 u63 63) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R Z6402 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3527,(R Z7088 u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R Z7114 u24 24),(R u1 Z11 1)⟩,⟨(R Z958 u20 20),(R (R Z4765 u60 60) u72 72),Z7694,(R Z958 u20 20)⟩,⟨Z1791,Z5545,Z1791,Z1791⟩,⟨(R u113 Z2552 113),(R Z6450 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3855,Z7251,(R (R Z162 u12 12) u20 20)⟩,⟨Z1138,(R (R (R Z4881 u62 62) u72 72) u103 103),Z1138,Z1138⟩,⟨Z1953,(R Z5696 u62 62),Z1953,Z1953⟩,⟨(R u56 Z2797 56),(R Z6646 u108 108),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4186 u63 63),(R Z7378 u108 108),(R Z352 u103 103)⟩,⟨Z1348,(R (R Z5169 u60 60) u103 103),Z1348,Z1348⟩,⟨Z2171,(R (R Z5855 u48 48) u62 62),Z2171,Z2171⟩,⟨Z3026,Z6831,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4553,Z7588,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1494 93),(R Z5293 u48 48),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R Z6124 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,Z6983,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7139,(R u65 Z34 65)⟩,⟨(R u84 Z1022 84),(R (R Z4805 u72 72) u103 103),Z7738,(R u84 Z1022 84)⟩,⟨Z1827,(R (R Z5578 u48 48) u60 60),Z1827,Z1827⟩,⟨(R u49 Z2589 49),(R Z6480 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3998 u72 72),Z7311,(R u65 Z227 65)⟩,⟨(R Z1173 u24 24),Z5058,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1973,(R (R Z5765 u60 60) u103 103),Z1973,Z1973⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6696,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4230,(R (R Z7505 u24 24) u108 108),(R u65 Z446 65)⟩,⟨Z1374,Z5210,Z1374,Z1374⟩,⟨Z2198,Z5980,Z2198,Z2198⟩,⟨Z3046,Z6853,Z3046,Z3046⟩⟩,⟨⟨Z688,(R Z4610 u60 60),Z7607,Z688⟩,⟨(R u93 Z1534 93),Z5433,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),Z6192,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,Z7027,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,Z7168,(R u65 Z66 65)⟩,⟨(R u84 Z1038 84),(R Z4831 u72 72),Z7772,(R u84 Z1038 84)⟩,⟨Z1851,(R (R Z5627 u48 48) u103 103),Z1851,Z1851⟩,⟨Z2662,Z6536,Z2662,Z2662⟩⟩,⟨⟨Z270,(R (R Z4031 u48 48) u72 72),(R Z7332 u24 24),Z270⟩,⟨Z1197,(R Z5101 u63 63),Z1197,Z1197⟩,⟨Z2030,(R Z5797 u48 48),Z2030,Z2030⟩,⟨(R (R Z2967 u60 60) u62 62),Z6759,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u76 Z499 76),Z4336,(R Z7532 u108 108),(R u76 Z499 76)⟩,⟨Z1410,Z5240,Z1410,Z1410⟩,⟨(R Z2239 u108 108),Z6016,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3105,Z6893,Z3105,Z3105⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4645 u63 63) u103 103),(R Z7641 u24 24),(R Z748 u16 16)⟩,⟨(R u93 Z1595 93),Z5467,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2496 49),(R Z6268 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3467,Z7060,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,Z7217,(R u1 Z103 1)⟩,⟨Z1101,(R (R Z4860 u72 72) u103 103),Z7803,Z1101⟩,⟨(R Z1920 u103 103),(R Z5667 u48 48),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2750 56),Z6588,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z305,Z4150,(R Z7355 u108 108),Z305⟩,⟨Z1307,(R Z5135 u60 60),Z1307,Z1307⟩,⟨(R u45 Z2095 45),(R (R Z5823 u48 48) u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2989,Z6808,Z2989,Z2989⟩⟩,⟨⟨(R Z537 u12 12),(R Z4450 u48 48),Z7555,(R Z537 u12 12)⟩,⟨(R u29 Z1468 29),Z5271,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6066,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3261 u128 128),(R Z6952 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4704 u48 48) u62 62),(R (R Z7660 u24 24) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,(R Z5496 u60 60),Z1751,Z1751⟩,⟨(R u113 Z2519 113),Z6412,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3534,Z7096,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7120,(R u65 Z21 65)⟩,⟨(R u84 Z968 84),(R Z4774 u72 72),Z7700,(R u84 Z968 84)⟩,⟨(R Z1814 u103 103),(R Z5554 u48 48),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),(R Z6456 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3866,Z7259,(R (R Z166 u12 12) u20 20)⟩,⟨Z1143,(R (R Z4887 u62 62) u72 72),Z1143,Z1143⟩,⟨Z1960,(R (R Z5701 u48 48) u63 63),Z1960,Z1960⟩,⟨(R (R Z2834 u103 103) u120 120),Z6660,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z366,Z4202,(R Z7489 u24 24),Z366⟩,⟨Z1354,(R Z5175 u60 60),Z1354,Z1354⟩,⟨Z2181,(R (R Z5862 u62 62) u63 63),Z2181,Z2181⟩,⟨Z3031,Z6839,Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4561,Z7592,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1498 93),(R Z5300 u60 60),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z6134,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3357,Z6992,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R Z7145 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z1026 84),(R (R Z4811 u62 62) u72 72),Z7743,(R u84 Z1026 84)⟩,⟨Z1831,Z5608,Z1831,Z1831⟩,⟨(R u113 Z2603 113),(R Z6488 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,(R Z4010 u72 72),Z7315,Z247⟩,⟨Z1180,Z5067,Z1180,Z1180⟩,⟨Z1983,(R Z5772 u62 62),Z1983,Z1983⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6721,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z459,(R Z4243 u60 60),(R Z7509 u24 24),Z459⟩,⟨Z1383,Z5216,Z1383,Z1383⟩,⟨Z2211,(R Z5984 u24 24),Z2211,Z2211⟩,⟨Z3050,(R Z6863 u108 108),Z3050,Z3050⟩⟩,⟨⟨(R Z695 u16 16),(R Z4616 u62 62),(R Z7613 u108 108),(R Z695 u16 16)⟩,⟨Z1553,(R Z5440 u60 60),Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6212,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3430,(R Z7041 u24 24),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,Z7178,(R u65 Z70 65)⟩,⟨Z1042,(R (R Z4836 u62 62) u72 72),(R Z7777 u108 108),Z1042⟩,⟨Z1860,(R Z5633 u48 48),Z1860,Z1860⟩,⟨(R u84 Z2669 84),Z6546,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z290,(R (R Z4042 u62 62) u72 72),(R (R Z7336 u24 24) u108 108),Z290⟩,⟨(R u84 Z1228 84),(R Z5110 u48 48),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2037,(R Z5804 u60 60),Z2037,Z2037⟩,⟨Z2973,Z6770,Z2973,Z2973⟩⟩,⟨⟨Z504,(R Z4352 u48 48),Z7536,Z504⟩,⟨(R u32 Z1414 32),(R Z5246 u63 63),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2263 u48 48) u60 60),Z6030,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6909,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z776,(R Z4656 u48 48),(R Z7646 u24 24),Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5474,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6284,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,Z7064,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R Z7227 u24 24),(R u65 Z117 65)⟩,⟨(R Z1118 u24 24),(R (R Z4865 u60 60) u72 72),(R Z7818 u108 108),(R Z1118 u24 24)⟩,⟨Z1936,(R Z5672 u103 103),Z1936,Z1936⟩,⟨Z2770,Z6610,Z2770,Z2770⟩⟩,⟨⟨Z310,(R Z4158 u103 103),Z7359,Z310⟩,⟨Z1321,Z5150,Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R (R (R Z5829 u48 48) u60 60) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2994,Z6815,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z544 76),(R Z4466 u63 63),(R Z7569 u24 24),(R u76 Z544 76)⟩,⟨(R u29 Z1481 29),Z5278,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2317 109),Z6078,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,Z6963,Z3318,Z3318⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4726 u60 60) u63 63),(R Z7664 u24 24),(R Z906 u20 20)⟩,⟨Z1759,(R (R Z5501 u48 48) u62 62),Z1759,Z1759⟩,⟨(R u49 Z2524 49),Z6420,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,(R Z7100 u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7126,(R u65 Z25 65)⟩,⟨(R u84 Z972 84),(R Z4778 u72 72),(R Z7713 u108 108),(R u84 Z972 84)⟩,⟨Z1819,(R (R Z5561 u48 48) u103 103),Z1819,Z1819⟩,⟨Z2575,(R Z6464 u24 24),Z2575,Z2575⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z3978 u72 72),(R Z7272 u108 108),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1147,(R (R Z4892 u62 62) u72 72),Z1147,Z1147⟩,⟨Z1964,(R Z5753 u103 103),Z1964,Z1964⟩,⟨(R (R Z2838 u103 103) u120 120),Z6676,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4214,Z7493,(R (R Z379 u16 16) u24 24)⟩,⟨Z1358,(R Z5181 u62 62),Z1358,Z1358⟩,⟨(R Z2185 u108 108),(R (R (R Z5872 u60 60) u62 62) u63 63),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3035,Z6843,Z3035,Z3035⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4582 u62 62),Z7597,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z5305 u48 48) u62 62),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u109 Z2361 109),Z6148,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3382,Z7001,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,(R Z7152 u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1030 84),(R Z4820 u72 72),(R Z7751 u108 108),(R u84 Z1030 84)⟩,⟨Z1835,(R Z5616 u63 63),Z1835,Z1835⟩,⟨(R u113 Z2613 113),(R Z6508 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z258,(R Z4015 u72 72),Z7322,Z258⟩,⟨Z1186,Z5088,Z1186,Z1186⟩,⟨Z1989,(R (R Z5782 u48 48) u63 63),Z1989,Z1989⟩,⟨(R u113 Z2921 113),Z6732,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,(R Z4250 u63 63),Z7514,Z478⟩,⟨Z1401,Z5225,Z1401,Z1401⟩,⟨Z2231,Z5994,Z2231,Z2231⟩,⟨Z3087,Z6869,Z3087,Z3087⟩⟩,⟨⟨Z715,(R Z4627 u103 103),Z7625,Z715⟩,⟨(R u29 Z1564 29),Z5448,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2470 80),Z6242,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3455,Z7045,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,Z7202,(R u1 Z89 1)⟩,⟨(R u29 Z1056 29),(R (R Z4841 u72 72) u103 103),Z7783,(R u29 Z1056 29)⟩,⟨(R Z1868 u108 108),(R (R Z5645 u48 48) u62 62),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2681,Z6556,Z2681,Z2681⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4047 u63 63) u72 72),(R Z7340 u24 24),(R Z294 u72 72)⟩,⟨(R u29 Z1260 29),Z5118,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2067,(R (R Z5809 u48 48) u62 62),Z2067,Z2067⟩,⟨Z2979,Z6793,Z2979,Z2979⟩⟩,⟨⟨Z525,(R Z4410 u60 60),Z7541,Z525⟩,⟨Z1443,Z5252,Z1443,Z1443⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z6046,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨(R Z3206 u128 128),Z6922,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4670 u63 63),(R Z7650 u24 24),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6370,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,Z7084,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R (R Z7231 u24 24) u108 108),(R u65 Z127 65)⟩,⟨Z1125,(R Z4870 u72 72),Z7834,Z1125⟩,⟨Z1941,(R Z5678 u62 62),Z1941,Z1941⟩,⟨Z2780,Z6620,Z2780,Z2780⟩⟩,⟨⟨Z322,(R Z4170 u48 48),Z7364,Z322⟩,⟨Z1327,(R Z5155 u62 62),Z1327,Z1327⟩,⟨Z2138,(R (R (R Z5836 u60 60) u63 63) u103 103),Z2138,Z2138⟩,⟨Z2998,(R (R Z6822 u24 24) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z548 76),Z4492,(R Z7573 u24 24),(R u76 Z548 76)⟩,⟨(R u93 Z1486 93),(R Z5284 u63 63),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6092,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3322,(R Z6973 u24 24),Z3322,Z3322⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4732 u62 62) u63 63),(R (R Z7670 u24 24) u108 108),(R u84 Z922 84)⟩,⟨Z1763,(R (R Z5508 u62 62) u63 63),Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z6430,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3575,Z7105,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R (R Z7111 u24 24) u108 108),(R u1 Z8 1)⟩,⟨Z934,(R (R Z4760 u72 72) u103 103),(R Z7690 u108 108),Z934⟩,⟨Z1787,(R Z5527 u48 48),Z1787,Z1787⟩,⟨(R u113 Z2549 113),Z6442,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z141,Z3850,(R Z7241 u108 108),Z141⟩,⟨Z1135,(R (R Z4877 u72 72) u103 103),Z1135,Z1135⟩,⟨Z1948,(R (R Z5686 u63 63) u103 103),Z1948,Z1948⟩,⟨Z2785,(R Z6636 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4182 u62 62),Z7373,(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,(R Z5164 u63 63),Z1342,Z1342⟩,⟨Z2156,(R (R Z5850 u60 60) u62 62),Z2156,Z2156⟩,⟨(R (R Z3022 u60 60) u63 63),(R Z6827 u24 24),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4506 u62 62),Z7579,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1491 93),(R (R Z5290 u62 62) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,(R Z6978 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z7135,(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),(R Z4800 u72 72),Z7735,(R u84 Z1019 84)⟩,⟨Z1824,(R Z5574 u60 60),Z1824,Z1824⟩,⟨(R u49 Z2586 49),(R Z6474 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3991 u72 72),(R Z7308 u24 24),(R u1 Z206 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z4901 u60 60) u62 62) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,(R Z5760 u63 63),Z1969,Z1969⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6683,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4223 u103 103),(R Z7502 u24 24),(R u65 Z434 65)⟩,⟨Z1368,(R (R Z5190 u60 60) u62 62),Z1368,Z1368⟩,⟨Z2191,Z5960,Z2191,Z2191⟩,⟨Z3043,Z6850,Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4591 u103 103),Z7602,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5424,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2381,(R Z6187 u24 24),Z2381,Z2381⟩,⟨Z3405,(R Z7017 u108 108),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,Z7159,(R u65 Z63 65)⟩,⟨(R u84 Z1035 84),(R Z4828 u72 72),(R Z7769 u108 108),(R u84 Z1035 84)⟩,⟨Z1847,(R Z5623 u62 62),Z1847,Z1847⟩,⟨Z2626,Z6524,Z2626,Z2626⟩⟩,⟨⟨Z267,(R Z4026 u72 72),Z7327,Z267⟩,⟨Z1194,(R Z5097 u48 48),Z1194,Z1194⟩,⟨Z2000,(R (R Z5793 u60 60) u103 103),Z2000,Z2000⟩,⟨(R u113 Z2939 113),(R Z6741 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z491,Z4330,(R Z7524 u108 108),Z491⟩,⟨Z1407,(R Z5233 u62 62),Z1407,Z1407⟩,⟨(R Z2236 u108 108),Z6008,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3102 u108 108),Z6887,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4642 u62 62) u103 103),(R Z7637 u24 24),(R Z745 u16 16)⟩,⟨(R u93 Z1592 93),Z5464,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2493 49),Z6254,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3463,Z7057,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,Z7207,(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R (R Z4847 u62 62) u72 72),(R Z7799 u108 108),(R u93 Z1083 93)⟩,⟨Z1894,Z5663,Z1894,Z1894⟩,⟨(R u113 Z2720 113),Z6580,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4134,Z7347,(R Z299 u72 72)⟩,⟨(R u93 Z1292 93),Z5128,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5817 u103 103),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2986,Z6801,Z2986,Z2986⟩⟩,⟨⟨(R Z534 u12 12),(R Z4439 u103 103),(R Z7547 u108 108),(R Z534 u12 12)⟩,⟨(R u84 Z1454 84),Z5268,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2304 45),(R Z6055 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3258 u128 128),Z6949,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4701 u48 48) u62 62),(R Z7656 u24 24),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R Z5489 u48 48),Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R Z6404 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,Z7089,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z7116 u24 24),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),(R (R Z4766 u62 62) u72 72),Z7697,(R Z959 u20 20)⟩,⟨Z1799,(R Z5546 u48 48),Z1799,Z1799⟩,⟨(R u113 Z2553 113),(R Z6451 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3856,Z7254,(R Z163 u12 12)⟩,⟨Z1139,(R (R (R Z4882 u63 63) u72 72) u103 103),Z1139,Z1139⟩,⟨Z1954,(R Z5697 u63 63),Z1954,Z1954⟩,⟨Z2803,(R Z6648 u108 108),Z2803,Z2803⟩⟩,⟨⟨Z354,(R Z4188 u63 63),(R Z7380 u108 108),Z354⟩,⟨Z1349,(R (R Z5170 u62 62) u103 103),Z1349,Z1349⟩,⟨Z2172,(R (R Z5856 u48 48) u63 63),Z2172,Z2172⟩,⟨Z3028,(R Z6832 u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4558 u103 103),Z7589,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1495 93),(R Z5295 u60 60),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6127,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,Z6984,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z7140,Z35⟩,⟨(R u84 Z1023 84),(R Z4807 u72 72),Z7739,(R u84 Z1023 84)⟩,⟨Z1828,(R (R Z5579 u48 48) u62 62),Z1828,Z1828⟩,⟨(R u49 Z2590 49),(R Z6482 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4002 u72 72),Z7312,(R u65 Z232 65)⟩,⟨Z1177,Z5063,Z1177,Z1177⟩,⟨Z1974,(R (R Z5766 u62 62) u103 103),Z1974,Z1974⟩,⟨(R u56 Z2852 56),Z6704,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4231,(R Z7506 u24 24),(R u65 Z447 65)⟩,⟨Z1380,Z5212,Z1380,Z1380⟩,⟨Z2199,(R Z5981 u24 24),Z2199,Z2199⟩,⟨Z3047,(R Z6856 u108 108),Z3047,Z3047⟩⟩,⟨⟨Z689,(R Z4613 u62 62),Z7608,Z689⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),Z6200,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3422,Z7029,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,Z7174,(R u65 Z67 65)⟩,⟨(R u84 Z1039 84),(R Z4832 u72 72),Z7773,(R u84 Z1039 84)⟩,⟨Z1854,(R (R Z5629 u60 60) u103 103),Z1854,Z1854⟩,⟨(R u84 Z2663 84),Z6538,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z272,(R (R Z4032 u48 48) u72 72),(R Z7333 u24 24),Z272⟩,⟨Z1198,Z5105,Z1198,Z1198⟩,⟨(R u56 Z2033 56),(R Z5799 u60 60),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z2969 u60 60) u62 62),Z6766,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4338 u103 103),Z7533,(R u76 Z500 76)⟩,⟨Z1411,Z5241,Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z6020,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6894 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4646 u63 63) u103 103),(R Z7643 u24 24),(R u80 Z755 80)⟩,⟨(R u32 (R (R Z1627 u16 16) u24 24) 32),(R Z5470 u60 60),(R u32 (R (R Z1627 u16 16) u24 24) 32),(R u32 (R (R Z1627 u16 16) u24 24) 32)⟩,⟨(R u49 Z2497 49),Z6272,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3488,(R Z7061 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,Z7218,(R u1 Z104 1)⟩,⟨Z1102,(R Z4861 u72 72),Z7804,Z1102⟩,⟨Z1924,(R Z5669 u60 60),Z1924,Z1924⟩,⟨(R Z2759 u62 62),Z6592,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z307,Z4152,Z7356,Z307⟩,⟨Z1309,(R Z5137 u63 63),Z1309,Z1309⟩,⟨(R u109 Z2110 109),(R (R Z5825 u60 60) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2990,Z6809,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z541 76),(R Z4452 u48 48),Z7559,(R u76 Z541 76)⟩,⟨(R u29 Z1470 29),(R Z5274 u60 60),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z6071,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3262 u128 128),Z6957,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z883,(R (R Z4706 u48 48) u63 63),(R Z7661 u24 24),Z883⟩,⟨Z1753,(R Z5497 u62 62),Z1753,Z1753⟩,⟨(R u113 Z2521 113),Z6414,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3536,Z7097,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7121 u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z969 84),(R Z4775 u72 72),Z7702,(R u84 Z969 84)⟩,⟨Z1815,(R Z5556 u60 60),Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R Z6458 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3868,Z7260,(R (R Z167 u12 12) u20 20)⟩,⟨Z1144,(R (R Z4888 u63 63) u72 72),Z1144,Z1144⟩,⟨Z1961,(R (R Z5705 u60 60) u62 62),Z1961,Z1961⟩,⟨(R Z2835 u120 120),Z6664,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4203,Z7490,(R (R Z374 u16 16) u24 24)⟩,⟨Z1355,(R Z5177 u63 63),Z1355,Z1355⟩,⟨Z2182,(R (R (R Z5866 u48 48) u60 60) u62 62),Z2182,Z2182⟩,⟨Z3032,Z6840,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4564,Z7593,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5301 u62 62),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z6135,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3359,Z6993,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,Z7146,(R u1 Z39 1)⟩,⟨(R u84 Z1027 84),(R (R Z4812 u63 63) u72 72),(R Z7748 u108 108),(R u84 Z1027 84)⟩,⟨Z1832,(R Z5609 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2604 113),Z6496,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z249,(R Z4011 u72 72),Z7316,Z249⟩,⟨Z1181,(R Z5070 u60 60),Z1181,Z1181⟩,⟨Z1984,(R Z5776 u60 60),Z1984,Z1984⟩,⟨Z2893,Z6722,Z2893,Z2893⟩⟩,⟨⟨Z465,(R Z4246 u62 62),(R Z7510 u24 24),Z465⟩,⟨Z1386,(R Z5217 u48 48),Z1386,Z1386⟩,⟨Z2215,Z5988,Z2215,Z2215⟩,⟨Z3051,(R Z6864 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z696,(R Z4618 u63 63),(R Z7615 u108 108),Z696⟩,⟨(R u32 (R u29 Z1554 29) 32),(R Z5442 u63 63),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u109 Z2420 109),Z6214,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3451,Z7042,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3730,Z7179,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R (R Z4837 u63 63) u72 72),(R Z7778 u108 108),(R u29 Z1044 29)⟩,⟨Z1863,(R Z5637 u63 63),Z1863,Z1863⟩,⟨(R u84 Z2670 84),Z6548,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z291,(R (R Z4043 u62 62) u72 72),(R Z7337 u24 24),Z291⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z5112 u60 60),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u56 Z2040 56),(R Z5805 u62 62),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2975,(R Z6772 u108 108),Z2975,Z2975⟩⟩,⟨⟨Z510,(R Z4358 u60 60),Z7537,Z510⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5248,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6034,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6912,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4662 u60 60),(R Z7647 u24 24),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5476 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6288,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,Z7066,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R Z7228 u24 24),(R u65 Z118 65)⟩,⟨(R Z1119 u24 24),(R (R Z4866 u62 62) u72 72),(R Z7819 u108 108),(R Z1119 u24 24)⟩,⟨Z1937,Z5674,Z1937,Z1937⟩,⟨Z2777,Z6612,Z2777,Z2777⟩⟩,⟨⟨Z318,(R Z4159 u103 103),Z7360,Z318⟩,⟨Z1322,Z5151,Z1322,Z1322⟩,⟨(R u109 Z2122 109),(R (R (R Z5830 u48 48) u62 62) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2995,(R Z6819 u24 24),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z545 76),(R Z4482 u103 103),(R Z7570 u24 24),(R u76 Z545 76)⟩,⟨(R u29 Z1483 29),Z5279,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6080,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R Z6964 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4728 u60 60) u63 63),(R Z7665 u24 24),(R Z907 u20 20)⟩,⟨Z1760,(R (R Z5502 u48 48) u63 63),Z1760,Z1760⟩,⟨(R u49 Z2525 49),(R Z6422 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3564,Z7101,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7128,(R u65 Z26 65)⟩,⟨Z988,(R (R Z4779 u48 48) u72 72),(R Z7715 u108 108),Z988⟩,⟨Z1820,(R (R Z5563 u60 60) u103 103),Z1820,Z1820⟩,⟨(R u49 Z2576 49),(R (R Z6466 u24 24) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z183 84),(R Z3979 u72 72),(R Z7273 u108 108),(R u84 Z183 84)⟩,⟨Z1148,(R (R Z4893 u63 63) u72 72),Z1148,Z1148⟩,⟨Z1965,Z5754,Z1965,Z1965⟩,⟨(R Z2839 u103 103),Z6678,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z406,Z4216,(R Z7494 u108 108),Z406⟩,⟨Z1359,(R Z5182 u63 63),Z1359,Z1359⟩,⟨(R Z2186 u108 108),Z5874,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3037,Z6844,Z3037,Z3037⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4584 u62 62),(R Z7598 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z5306 u48 48) u63 63),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u109 Z2362 109),Z6150,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3392,(R Z7002 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R Z7153 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z1031 84),(R (R Z4821 u48 48) u72 72),(R Z7752 u108 108),(R u84 Z1031 84)⟩,⟨Z1836,Z5618,Z1836,Z1836⟩,⟨(R u113 Z2614 113),Z6512,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z260,(R Z4016 u72 72),Z7323,Z260⟩,⟨Z1187,Z5089,Z1187,Z1187⟩,⟨Z1990,(R (R Z5786 u60 60) u62 62),Z1990,Z1990⟩,⟨(R u113 Z2927 113),Z6735,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4251 u63 63),(R Z7515 u108 108),(R Z481 u12 12)⟩,⟨Z1402,Z5228,Z1402,Z1402⟩,⟨Z2232,Z5996,Z2232,Z2232⟩,⟨Z3093,Z6870,Z3093,Z3093⟩⟩,⟨⟨Z722,(R (R Z4630 u48 48) u103 103),(R Z7633 u24 24),Z722⟩,⟨(R u29 Z1565 29),(R Z5449 u48 48),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2476 80),Z6244,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3456,Z7047,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3738,(R Z7203 u24 24),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R Z4842 u72 72),Z7788,(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),(R (R Z5646 u48 48) u63 63),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4048 u63 63) u72 72),(R Z7341 u24 24),(R Z295 u72 72)⟩,⟨(R u29 Z1266 29),Z5121,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5810 u48 48) u63 63),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2982,(R Z6794 u24 24),Z2982,Z2982⟩⟩,⟨⟨Z528,Z4422,Z7542,Z528⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5253 u48 48),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),Z6050,(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,⟨(R Z3207 u128 128),Z6924,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4676 u48 48),(R Z7652 u24 24),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1712,(R (R Z5483 u48 48) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6372,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,Z7085,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3837,(R Z7232 u24 24),(R u65 Z128 65)⟩,⟨Z1127,(R (R Z4871 u48 48) u72 72),Z7835,Z1127⟩,⟨Z1943,(R Z5681 u103 103),Z1943,Z1943⟩,⟨(R Z2781 u120 120),Z6622,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z340,(R Z4171 u48 48),Z7365,Z340⟩,⟨Z1328,(R Z5156 u63 63),Z1328,Z1328⟩,⟨Z2140,(R (R (R Z5837 u62 62) u63 63) u103 103),Z2140,Z2140⟩,⟨Z2999,(R Z6823 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z550,(R Z4494 u48 48),(R Z7574 u24 24),Z550⟩,⟨(R u93 Z1487 93),(R Z5285 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6096,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R Z6974 u24 24),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z923 84),(R Z4751 u72 72),(R (R Z7671 u24 24) u108 108),(R u84 Z923 84)⟩,⟨Z1765,Z5511,Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z6432,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3581,(R Z7107 u24 24),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34949 ok34949)
