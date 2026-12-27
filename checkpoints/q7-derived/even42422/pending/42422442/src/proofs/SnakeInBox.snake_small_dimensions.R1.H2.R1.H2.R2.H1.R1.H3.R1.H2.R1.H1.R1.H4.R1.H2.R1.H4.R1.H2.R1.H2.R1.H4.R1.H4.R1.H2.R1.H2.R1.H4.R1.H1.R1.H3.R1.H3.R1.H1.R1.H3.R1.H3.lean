import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 1153030369411907652) (lf 57349)) (node (lf 8707709976289488486564) (lf 139650862661696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 1130533257969762312) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 140753864188020) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1122439) (lf 3342697) (lf 1122439) (lf 1122439)) (node (lf 12148170899) (lf 9371846796239801221150) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 698140415546802196) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107185) (lf 738667310071709708) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3691175943) (lf 783720904101576748) (lf 3691175943) (lf 3691175943)) (node (lf 16711688377) (lf 9150548926545760272430) (lf 16711688377) (lf 16711688377)) (node (lf 8389369933) (lf 1098968479434702884) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421719) (lf 101165002522644) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 56628540203047) (lf 98966650126366) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702576) (lf 9150548940839411433544) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 17181925560) (lf 15906676901) (lf 15906676901)) (node (lf 141304358887615) (lf 1153051257985663012) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1153051260267364422) (lf 1204363)) (node (lf 91277957880799342247591950) (lf 14362001492) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7181279307) (lf 792718755963994124) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590605) (lf 1153002877594271752) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472325) (lf 3342711) (lf 13758472325) (lf 13758472325)) (node (lf 101716973625493) (lf 7379508371979579588652) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1130512368053829652) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 1071933684510752780) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551422750854) (lf 918829992434565166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 963869282075836468) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 1044926383417786406) (lf 2089183) (lf 2089183)) (node (lf 8121147497) (lf 8781713109969049321492) (lf 8121147497) (lf 8121147497))) (node (node (lf 15637815463) (lf 109962706092076) (lf 15637815463) (lf 15637815463)) (node (lf 1630403) (lf 9298167931624653324364) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 140754334285892) (lf 16577798375) (lf 16577798375)) (node (lf 141304358772929) (lf 1062950678941237296) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 1098963530625744908) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735787) (lf 9002803816279254106120) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671480971) (lf 10940039198) (lf 10671480971) (lf 10671480971)) (node (lf 11437260579116744491030) (lf 918828887621337132) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 696393) (lf 1130500273559961622) (lf 696393) (lf 696393)) (node (lf 136905641320629) (lf 140749837549582) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671546511) (lf 900825489529700416) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 9150485880549023481910) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 891809493645049904) (lf 1892581) (lf 1892581)) (node (lf 1153058410315186360) (lf 882787995705966614) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1044931881714614408) (lf 123156980039726) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412634141899923931268) (lf 9298240000213807661152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196226605860044872) (lf 138004279394384) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162371) (lf 8781695110963702595632) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 132504104607919) (lf 9150368773764572102686) (lf 132504104607919) (lf 132504104607919)) (node (lf 130855441318030) (lf 1130511268139532302) (lf 130855441318030) (lf 130855441318030)) (node (lf 9372026984762366017710) (lf 1044909887320621064) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 688195) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 9371765740242601426990) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 792723704772952100) (lf 1827027) (lf 1827027)) (node (lf 69827109511255) (lf 6493992585651732906004) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1351717) (lf 1117002666804314179) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 8265105220901695832128) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 107764488822852) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719085) (lf 1153018272636338212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 26941055131685) (lf 109963377180726) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 1130493675550572552) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 1130538761970434152) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408153) (lf 127555697705040) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 90119) (lf 3457325) (lf 1098986069003206724) (lf 90119)) (node (lf 8707709976289488437388) (lf 123158724870216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028745) (lf 1130537656016338952) (lf 7047028745) (lf 7047028745)) (node (lf 139104396091627) (lf 5460866824533992112136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 16308920467) (lf 1116979577060229150) (lf 16308920467) (lf 16308920467)) (node (lf 5704818709) (lf 1130494775867523092) (lf 5704818709) (lf 5704818709)) (node (lf 141303419347177) (lf 792710505600253964) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615985488019) (lf 900814494413422636) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 9372062977818008420398) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 140748495478820) (lf 1826911) (lf 1826911)) (node (lf 140204310323383) (lf 882786896194338836) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10847144912192639614982) (lf 112160789856286) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559225) (lf 9150666034429723279432) (lf 12953559225) (lf 12953559225)) (node (lf 9003074085041038983332) (lf 138001863278660) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9445881521099733975230) (lf 101166210482214) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1071986461069115472) (lf 1089541)) (node (lf 131403519221927) (lf 16912449620) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925323) (lf 882790748511567884) (lf 1925323) (lf 1925323)) (node (lf 9298240007368016167116) (lf 8559964864919107715080) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 8264961094718503436332) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 1130531059751780372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880243) (lf 1153051256375050252) (lf 16577880243) (lf 16577880243))) (node (node (lf 172041) (lf 1080971124630487086) (lf 172041) (lf 172041)) (node (lf 1400987) (lf 8855446060660679245876) (lf 1400987) (lf 1400987)) (node (lf 6510338129) (lf 1071947981182058534) (lf 6510338129) (lf 6510338129)) (node (lf 136905775554745) (lf 1153055654958497812) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416589989) (lf 123156845821996) (lf 12416589989) (lf 12416589989)) (node (lf 46734412161093) (lf 1117010363385823316) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 1130531063107223622) (lf 16040911047) (lf 16040911047)) (node (lf 141304224686305) (lf 140749837828144) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446957) (lf 139654889193596) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062962225558880396) (lf 140747891376140) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 1062950676256882696) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745353871) (lf 13087653934) (lf 11745353871) (lf 11745353871)) (node (lf 11437512784544503480342) (lf 1080958476085788716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 991305) (lf 1130512368188047382) (lf 991305) (lf 991305)) (node (lf 136905641205941) (lf 1044913185855504398) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1581215) (lf 1080969474624847936) (lf 1581215) (lf 1581215)) (node (lf 16980091053) (lf 9150548930943806783542) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1044931880975925296) (lf 1876131) (lf 1876131)) (node (lf 1040507) (lf 1044917583902015510) (lf 1040507) (lf 1040507))) (node (node (lf 1400875) (lf 139649654702126) (lf 1400875) (lf 1400875)) (node (lf 12027736550504451858498) (lf 96767426125872) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136904835915977) (lf 138004682096720) (lf 136904835915977) (lf 136904835915977)) (node (lf 3383707) (lf 1153051258790969392) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 16174686381) (lf 7084369466302363254814) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395977) (lf 137998239399950) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 8781695088973470040072) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9371810776238875213870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 882795697320525860) (lf 1728715) (lf 1728715)) (node (lf 69826975162423) (lf 747678907372978196) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10773348927598900822020) (lf 1144024267454660680) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 9298239982621621616704) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 12349300816) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345131196) (lf 882795692287361060) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 59926672416781) (lf 131953610063926) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 1130500272620437512) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 1130534364192292972) (lf 16040960235) (lf 16040960235)) (node (lf 3440927) (lf 135252279214160) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 9076843027138708570180) (lf 1106053)) (node (lf 26941189316623) (lf 139651399532616) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 140754333794312) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 7231763262812585050120) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 3342703) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 9371954882630858309662) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1130500273425743892) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837160) (lf 1062950676525318156) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118208171532423) (lf 918841537910636588) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 8265006135112823734324) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 101166211096614) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968363702) (lf 1153029266679037972) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 100617059360903) (lf 131951999451166) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559289) (lf 9372062992111659581512) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 1130533261996294212) (lf 7047274567) (lf 7047274567)) (node (lf 141304359002353) (lf 891803991053746214) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 140753863868496) (lf 4630585349)) (node (lf 105015105872015) (lf 136353804124246) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 85221547048972) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 7231871349203642138632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480971) (lf 3539325) (lf 10671480971) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 8265006130714777223212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 712789) (lf 1098963531162615828) (lf 712789) (lf 712789)) (node (lf 66528306159701) (lf 1153003977508569102) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1302683) (lf 98966985932852) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 9372080995515052818484) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 1107976778201088038) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303956283625) (lf 1153012774138593302) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15637880997) (lf 139649520484396) (lf 15637880997) (lf 15637880997)) (node (lf 97926681115941660810297348) (lf 1135030259721961556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 1130534361642156102) (lf 15503777959) (lf 15503777959)) (node (lf 141303956250817) (lf 9002893910262034235440) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702701) (lf 8264916051025648255006) (lf 11879702701) (lf 11879702701)) (node (lf 16040681671) (lf 698140415144149006) (lf 16040681671) (lf 16040681671)) (node (lf 16175194287) (lf 8560172030501967134728) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171593) (lf 12885450816) (lf 1171593) (lf 1171593)) (node (lf 105015777091735) (lf 9298167914032467279916) (lf 105015777091735) (lf 105015777091735)) (node (lf 778267) (lf 1062934734277804054) (lf 778267) (lf 778267)) (node (lf 1135043461982863540) (lf 1153052356020912142) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 8855337980866691924032) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1071953478740197424) (lf 1892515) (lf 1892515)) (node (lf 2056435) (lf 9076861016248450646038) (lf 2056435) (lf 2056435))) (node (node (lf 7181033515) (lf 12080283700) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504384708614) (lf 138005084799003) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 17180524571) (lf 16175145189) (lf 16175145189)) (node (lf 3293449) (lf 891820490707484740) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 10134610055) (lf 10134610055)) (node (lf 1581233) (lf 7379562407478526738462) (lf 1581233) (lf 1581233)) (node (lf 12396716473473078755400) (lf 1130533258372415502) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 5460875833932270125068) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10000416900) (lf 16912769148) (lf 10000416900) (lf 10000416900)) (node (lf 12416639157) (lf 9298059828740921819182) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 90170356006948) (lf 1663131) (lf 1663131)) (node (lf 136905775538391) (lf 828759098391920660) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12148056197) (lf 136350381572180) (lf 12148056197) (lf 12148056197)) (node (lf 12819226783) (lf 8855355999663247949896) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 129754721378412) (lf 7852564517) (lf 7852564517)) (node (lf 2089087) (lf 1062939679261327396) (lf 2089087) (lf 2089087))) (node (node (lf 90673421238059478307651596) (lf 109964048269376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028807) (lf 1130511267736879112) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 140754334613612) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195173) (lf 1071986466035187820) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 1062958370958999622) (lf 1138823)) (node (lf 61026049810471) (lf 131955086458956) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044945627757707400) (lf 738675560435449868) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823917) (lf 666607517010395144) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887797121270128132100) (lf 3482023) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740181) (lf 8855220876281263800364) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 138001058529300) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731804336) (lf 1153029266142167052) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 963857191810515078) (lf 1135001675037114412) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056381) (lf 8855337974269622157364) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 891803996086911014) (lf 17114603743) (lf 17114603743)) (node (lf 9372058511608756486326) (lf 1062930883168305172) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12416508069) (lf 95669054717996) (lf 12416508069) (lf 12416508069)) (node (lf 581699) (lf 1135019264605585484) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1130537660042870852) (lf 7986798663) (lf 7986798663)) (node (lf 141304358969569) (lf 1153051258119880742) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 9076870070726705397868) (lf 4630683653)) (node (lf 8781442908838841073806) (lf 136354475212896) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 1062934733606715404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 7231916385199915925512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171591) (lf 3441023) (lf 1171591) (lf 1171591)) (node (lf 65424633258023) (lf 8855337969871575646252) (lf 65424633258023) (lf 65424633258023)) (node (lf 991319) (lf 738675561106538518) (lf 991319) (lf 991319)) (node (lf 66528305913909) (lf 828759097989267470) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551816850382935736334) (lf 1135006073083625524) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 900819986669961270) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 101166882185264) (lf 876647) (lf 876647)) (node (lf 1153058410315284712) (lf 101165136740374) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15637815433) (lf 109962840309806) (lf 15637815433) (lf 15637815433)) (node (lf 125907571875973) (lf 1144046255204073556) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807751488355205487820872) (lf 1130538759688732742) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9482770506747171569856) (lf 1062946276331094064) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (node (lf 12953460911) (lf 7379481342685233922078) (lf 12953460911) (lf 12953460911)) (node (lf 14966907023) (lf 792718756098211854) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 891787498379329544) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879424137) (lf 13691543628) (lf 11879424137) (lf 11879424137)) (node (lf 135802102669463) (lf 7527082325669036064814) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 1130538756467507222) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 8559964871516177481748) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 1080973872671359048) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 9298077853035035983936) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1107982275759226928) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347516) (lf 828759099465662500) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745452171) (lf 136351522422836) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 698136016694919176) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 1071984265065775208) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162383) (lf 1107993272821661764) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 900806792530427934) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756680) (lf 1107970730014720014) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13577312605488510795824) (lf 8781316788803793485836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12080816260) (lf 783715955963707422) (lf 12080816260) (lf 12080816260)) (node (lf 16711622839) (lf 9298077843139431333934) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 1062939682415673380) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672183) (lf 8707655917696434176020) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229502117) (lf 1135043456478969976) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1080973869248577608) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 134152767889524) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544365527102) (lf 140748494864420) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 137997836746760) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478797) (lf 1130538762373087342) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162407) (lf 140753864425588) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 1044942872669454404) (lf 90117)) (node (lf 8707655931444491223180) (lf 112163608428616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047094345) (lf 1071941932593037320) (lf 7047094345) (lf 7047094345)) (node (lf 62129722466349) (lf 140754334679156) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1122437) (lf 3359083) (lf 1122437) (lf 1122437)) (node (lf 16308936883) (lf 7896125284738862252062) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 738675560972320788) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419363561) (lf 1153011673955860492) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5838921751) (lf 878297596391964716) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780468) (lf 9150593962542034059310) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305037) (lf 1130537657895387172) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421687) (lf 1062950677062189076) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10846928735012479320070) (lf 100066161770526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 175926223028272) (lf 9298122893429356281928) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547845) (lf 891820488761327684) (lf 16443547845) (lf 16443547845)) (node (lf 140204310388927) (lf 828759099599880230) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335435) (lf 3408183) (lf 1062977062656868432) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 15033172052) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679563) (lf 1130500272888872972) (lf 1679563) (lf 1679563)) (node (lf 139104127590573) (lf 6493929528659879837704) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758734477) (lf 3449251) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025317) (lf 810742496564248620) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951430) (lf 85222083919892) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662547) (lf 140746884251660) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675913) (lf 918841538044854318) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 1008905279020630068) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 1130531060959739942) (lf 1826975) (lf 1826975)) (node (lf 8121131113) (lf 9076861015148939018260) (lf 8121131113) (lf 8121131113))) (node (node (lf 12416508041) (lf 112161729380396) (lf 12416508041) (lf 12416508041)) (node (lf 1663171) (lf 9372026965513663807564) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 108862053679174) (lf 15638257863) (lf 15638257863)) (node (lf 141304224751857) (lf 1071957878195994672) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622125) (lf 139654083887216) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 1130537656284774412) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 1153018270757289992) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 10603749406) (lf 11745222795) (lf 11745222795)) (node (lf 11437512784544503578662) (lf 8265060173910305767468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 991317) (lf 138001058545686) (lf 991317) (lf 991317)) (node (lf 139104664576181) (lf 882783597659455502) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12819095703) (lf 918839888039215168) (lf 12819095703) (lf 12819095703)) (node (lf 16980123837) (lf 9298059833138968330294) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 1130512369932877872) (lf 1925349) (lf 1925349)) (node (lf 1153058410180968632) (lf 8560172038198548529174) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1044936279761125512) (lf 131953073193006) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1026930679425286276) (lf 9298276029010826690656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860028488) (lf 129752774836304) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3350935) (lf 9003056039848619868208) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 2617434119) (lf 2617434119)) (node (lf 16174686383) (lf 9371729702649489375262) (lf 16174686383) (lf 16174686383)) (node (lf 130856783528078) (lf 891797947900542990) (lf 130856783528078) (lf 130856783528078)) (node (lf 1974385) (lf 1062924286098538504) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 7527136368864564609070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 1130500274499485732) (lf 1827019) (lf 1827019)) (node (lf 69827109511223) (lf 738671708118220820) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 55528894341157) (lf 1117002671837872200) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 8855401031261475225664) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 138001864130628) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653501) (lf 101166076264484) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33538393350181) (lf 12214501430) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453701) (lf 747682759421771784) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 140753058881640) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 129754720993360) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548871) (lf 3359023) (lf 1107993268392165444) (lf 548871)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 1107970729612066824) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873101) (lf 5534653800828964536328) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739467) (lf 3162479) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 1144001175227105310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433429) (lf 792714901499109396) (lf 7852433429) (lf 7852433429)) (node (lf 132507057856689) (lf 1153018271025725452) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118208171532435) (lf 900814488306475052) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 9372080992216517935150) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 140754334023716) (lf 8523620447) (lf 8523620447)) (node (lf 140204310192311) (lf 8560172037099036901396) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282355879) (lf 10603888670) (lf 12282355879) (lf 12282355879)) (node (lf 17248559293) (lf 9298239987019668127816) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 1044942876092203076) (lf 1892455) (lf 1892455)) (node (lf 9445881521099197104318) (lf 140749837746214) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 872488965) (lf 3391803) (lf 1108015258624950352) (lf 872488965)) (node (lf 131404458762415) (lf 17046683732) (lf 131404458762415) (lf 131404458762415)) (node (lf 1663115) (lf 1130511268005314572) (lf 1663115) (lf 1663115)) (node (lf 9298240007368016167084) (lf 1153003977105915912) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961448981879698046982) (lf 3391869) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 7527136367765052981292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 1062934734143586324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16309182643) (lf 6051198666989325418510) (lf 16309182643) (lf 16309182643))) (node (node (lf 153933104447496) (lf 1116988376039227438) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056363) (lf 9150593965840568942644) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 1130534359494672422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956300009) (lf 828752501456273430) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11879620745) (lf 131952938975276) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115943860034904130) (lf 1135024762163740756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 1062958374113345606) (lf 16040911015) (lf 16040911015)) (node (lf 141304224686273) (lf 7305793455477668479024) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 1369155862660497452) (lf 6420241643651337650206) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1062970472097464460) (lf 140754333827084) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 140749837500424) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9597722761) (lf 12080930868) (lf 9597722761) (lf 9597722761)) (node (lf 93696104730988573316399126) (lf 1135001672419541036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778333) (lf 85222218137622) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 140747018469390) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1843359) (lf 1116998271643877440) (lf 1843359) (lf 1843359)) (node (lf 1135012671898681516) (lf 9298167919530025418806) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925351) (lf 1130531061630828592) (lf 1925351) (lf 1925351)) (node (lf 1007723) (lf 1062931982679932950) (lf 1007723) (lf 1007723))) (node (node (lf 3154485291) (lf 105565196386356) (lf 3154485291) (lf 3154485291)) (node (lf 12027664485213765386246) (lf 138004279394331) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16712016103) (lf 134150821412944) (lf 16712016103) (lf 16712016103)) (node (lf 3178761) (lf 9003083061446384140336) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 12953460909) (lf 7379517371482252951582) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 1044920335231418382) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 9076861008551869251592) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 7527172397661583638574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 1130511269615927332) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 8707610881700160389140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12148121765) (lf 1144024264971190339) (lf 12148121765) (lf 12148121765)) (node (lf 12819292335) (lf 9372081002112122585152) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 16845832272) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345000124) (lf 1153029267752779812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 59926403915789) (lf 136351656640566) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416071) (lf 101165472743432) (lf 5436416071) (lf 5436416071)) (node (lf 15906726091) (lf 1130537662727225452) (lf 15906726091) (lf 15906726091)) (node (lf 3490079) (lf 17181376592) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 9076861041537218084932) (lf 1204357)) (node (lf 61026184060967) (lf 13690896460) (lf 61026184060967) (lf 61026184060967)) (node (lf 127556839325892) (lf 698136016963354636) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307900154029) (lf 6493920521460625080328) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363464594523139899412) (lf 9372062969021915398174) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 7986667591) (lf 101165002088468) (lf 7986667591) (lf 7986667591)) (node (lf 9445818464107210014896) (lf 140749837533196) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 118209782210711) (lf 94568939421740) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 9298023803242437673012) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 138001058676774) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968232630) (lf 891794095449096212) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127005875364007) (lf 136350046027806) (lf 127005875364007) (lf 127005875364007)) (node (lf 17248559281) (lf 9372081006510169096264) (lf 17248559281) (lf 17248559281)) (node (lf 7047274535) (lf 1071964473856475204) (lf 7047274535) (lf 7047274535)) (node (lf 141304359002337) (lf 1044926379995037734) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 8781713156148537688168) (lf 2483134469)) (node (lf 131403384938639) (lf 138552827412566) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 137998105182220) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007367613317292) (lf 747672310303211528) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745222795) (lf 3359103) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 8855301941074556616748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967255) (lf 1107970730417373204) (lf 8120967255) (lf 8120967255)) (node (lf 68727329415221) (lf 738668409583337486) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269907) (lf 1008905283517022260) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 7379562420672666271798) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1130538757541249062) (lf 843877) (lf 843877)) (node (lf 141303956283577) (lf 828759098526138390) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15637717129) (lf 98967723868206) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115943859833552900) (lf 1144037459110920276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 1098987171132375110) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956119745) (lf 891809488611885104) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 8855211861385427648542) (lf 106114751783085) (lf 106114751783085)) (node (lf 13624729743) (lf 738675560569667598) (lf 13624729743) (lf 13624729743)) (node (lf 17114718443) (lf 8781532959386884407304) (lf 17114718443) (lf 17114718443))) (node (node (lf 11879440521) (lf 13423108168) (lf 11879440521) (lf 11879440521)) (node (lf 135802505339063) (lf 9150666019036560490540) (lf 135802505339063) (lf 135802505339063)) (node (lf 614427) (lf 1071941933532561430) (lf 614427) (lf 614427)) (node (lf 1117027414004498612) (lf 6493929535256949604372) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 319523) (lf 109956800512067) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 9150485886046581620800) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1130534360165761072) (lf 1990891) (lf 1990891)) (node (lf 2056427) (lf 1153051257046138902) (lf 2056427) (lf 2056427))) (node (node (lf 11745468587) (lf 117659824472116) (lf 11745468587) (lf 11745468587)) (node (lf 14430052551) (lf 138005219033115) (lf 14430052551) (lf 14430052551)) (node (lf 136904835899593) (lf 17181925456) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326217) (lf 107764488208452) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 11208351879) (lf 11208351879)) (node (lf 16174817457) (lf 7896071241543333707806) (lf 16174817457) (lf 16174817457)) (node (lf 1513262256791060552) (lf 1071941932995690510) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129722695729) (lf 5534689831825006821388) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12080816274) (lf 16912449603) (lf 12080816274) (lf 12080816274)) (node (lf 136901614297269) (lf 9371846805035894243374) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956932425629850) (lf 137999715794980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775538359) (lf 7231916391796985692180) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15369412773) (lf 138549404860500) (lf 15369412773) (lf 15369412773)) (node (lf 17114325167) (lf 9150503904843137646664) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 138004548485228) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902529118) (lf 1071946878650286116) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 130303739125925) (lf 112163071557696) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899528713) (lf 891797947497889800) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 1099009161364930670) (lf 1941613) (lf 1941613)) (node (lf 3227941) (lf 1108015263054217324) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1098987168514834502) (lf 1204359)) (node (lf 34637770711055) (lf 136353133035596) (lf 34637770711055) (lf 34637770711055)) (node (lf 127556839325832) (lf 1130493675819008012) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104396091597) (lf 8559955857719852957704) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988683) (lf 3277173) (lf 11610988683) (lf 11610988683)) (node (lf 99517816152213) (lf 9150368781461153497132) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 882790749048438804) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011597586608) (lf 891789697402585100) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 963870386419851410) (lf 864786796906020910) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564851) (lf 9150485879449511854132) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 1130512369261789222) (lf 1827031) (lf 1827031)) (node (lf 2039929) (lf 1071938082557263892) (lf 2039929) (lf 2039929))) (node (node (lf 11208532105) (lf 98967589650476) (lf 11208532105) (lf 11208532105)) (node (lf 614467) (lf 1144026463994544204) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1107993270875504708) (lf 7986798631) (lf 7986798631)) (node (lf 141304358969537) (lf 1153052357631524902) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 9076897092324469669996) (lf 4630814725)) (node (lf 8781505959783715651726) (lf 138553498501216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 1130533258238197772) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324271) (lf 7305703361494888349704) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745353871) (lf 3473791) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258007) (lf 9150485875051465343020) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510256201) (lf 747682760361295894) (lf 6510256201) (lf 6510256201)) (node (lf 68727329169461) (lf 1153018271159943182) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960965571011592206) (lf 900819991971561526) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 7896107283534492270646) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 138001058758704) (lf 843843) (lf 843843)) (node (lf 9445854497302812360888) (lf 1062950677196406806) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15637880969) (lf 112161863598126) (lf 15637880969) (lf 15637880969)) (node (lf 125907840311429) (lf 1135043453861691476) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196226605860044900) (lf 140750777180230) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 9482770506746634698944) (lf 1071953475720052784) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 4764803079) (lf 4764803079)) (node (lf 1450159) (lf 7895990176750040891422) (lf 1450159) (lf 1450159)) (node (lf 16040648847) (lf 1130500273023090702) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 8560181037701221892104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1450125) (lf 13690830915) (lf 1450125) (lf 1450125)) (node (lf 135801968418967) (lf 8264952088618760306734) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 140754333909014) (lf 1810635) (lf 1810635)) (node (lf 69827109511283) (lf 8707538824106122330132) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1368227) (lf 1080973869248479299) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 963875879145603136) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 1130538758212337712) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675216444) (lf 792723699739787300) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15772016811) (lf 138550545711156) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 1130481580922486792) (lf 15503909063) (lf 15503909063)) (node (lf 16712081641) (lf 1130534363923857512) (lf 16712081641) (lf 16712081641)) (node (lf 3244303) (lf 140750643200068) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 8265042151815214858270) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078755400) (lf 1130538755930636302) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312604388730732592) (lf 828744804203675660) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 900809546275553310) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 963865983540953134) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 1130533259848810532) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 9002803822876323872788) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125905692565637) (lf 1144050655733727352) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047702576) (lf 1117002666804412488) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 138005085356148) (lf 15638241445) (lf 15638241445)) (node (lf 115457101795695841518534718) (lf 8707908128071660404772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 130304812884133) (lf 131954281152576) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 1044920334828765192) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 140753461534830) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211559) (lf 891820483728162884) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 1062957271447371844) (lf 286725)) (node (lf 8707709976289488486540) (lf 13422461000) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416009) (lf 1130534357481406472) (lf 5436416009) (lf 5436416009)) (node (lf 68726792233005) (lf 140753998405750) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004101) (lf 3391851) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 963857187447930910) (lf 12282388627) (lf 12282388627)) (node (lf 6241820741) (lf 1130493676355878932) (lf 6241820741) (lf 6241820741)) (node (lf 132507192074417) (lf 1153012773467504652) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 30238650327059) (lf 810742501865848876) (lf 30238650327059) (lf 30238650327059)) (node (lf 516157) (lf 9298167915131978907694) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 1107975678689460260) (lf 16980386013) (lf 16980386013)) (node (lf 135805995245751) (lf 1098979474081218580) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10847144912193109418018) (lf 105563719991326) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 175926223011888) (lf 9150593976835685220424) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443547813) (lf 1130512371275055172) (lf 16443547813) (lf 16443547813)) (node (lf 9445881521099734106334) (lf 1153018272770555942) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3424567) (lf 1071984262045827152) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 16107044948) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 101165472776204) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 828744803935240200) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 9297969755648862617644) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 1044916484389953556) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662515) (lf 8781713105571002810380) (lf 16443662515) (lf 16443662515))) (node (node (lf 188437) (lf 95668451049518) (lf 188437) (lf 188437)) (node (lf 1466523) (lf 1135006070466052148) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 1062940781927301158) (lf 17114587295) (lf 17114587295)) (node (lf 141303956300021) (lf 1153051256911921172) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15637880999) (lf 11543412780) (lf 15637880999) (lf 15637880999)) (node (lf 1728707) (lf 9372081008709192351820) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 138001997496390) (lf 15638257831) (lf 15638257831)) (node (lf 141304224751841) (lf 1098979475960266800) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 62125695688749) (lf 138555109113976) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097464516) (lf 1107970729880502284) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090799) (lf 882806691161735176) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671480967) (lf 11544059948) (lf 10671480967) (lf 10671480967)) (node (lf 11437512784544503578646) (lf 8855355984270085161004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794697) (lf 882790749182656534) (lf 794697) (lf 794697)) (node (lf 139104933028069) (lf 8560172033800502018062) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14966579351) (lf 105558753960000) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 9371846809433940754486) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 96767425773616) (lf 1990885) (lf 1990885)) (node (lf 2056315) (lf 1153029266813255702) (lf 2056315) (lf 2056315))) (node (node (lf 1044936280432230536) (lf 136351119769646) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1026932878448541828) (lf 9372063005305799114848) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803303) (lf 138004547862608) (lf 136905372803303) (lf 136905372803303)) (node (lf 3482023) (lf 8781713125362212110384) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 12953460909) (lf 7379508364282998194206) (lf 12953460909) (lf 12953460909)) (node (lf 130856783495310) (lf 1130512367651176462) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946281) (lf 1098953083654373384) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 7896071250339426730030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 101166076878884) (lf 2056415) (lf 2056415)) (node (lf 66528440148023) (lf 8781388850795878055956) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10773348927599370608674) (lf 1135017068199903304) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575599) (lf 9371954901322555981888) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 108864000450630) (lf 7047258181) (lf 7047258181)) (node (lf 139104664527069) (lf 1062950678135930916) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 26941055082509) (lf 117659958689846) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 1130494775062216712) (lf 4899528773) (lf 4899528773)) (node (lf 7449976939) (lf 140754334580840) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 130854232637520) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 140750642348100) (lf 155659)) (node (lf 26941189349415) (lf 136352864600136) (lf 26941189349415) (lf 26941189349415)) (node (lf 110514274869385) (lf 1130538755527983112) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 630578719991365640) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722763) (lf 3244399) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 8265105202209998159902) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 792718756500865044) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 882806691430170636) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 118209782145171) (lf 900827139401121836) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 8264961099116549947444) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 792724804284579878) (lf 6510338079) (lf 6510338079)) (node (lf 135805189939383) (lf 8707745989688981749780) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15503581351) (lf 117658348077086) (lf 15503581351) (lf 15503581351)) (node (lf 12953526449) (lf 9372026963314640552008) (lf 12953526449) (lf 12953526449)) (node (lf 7449944167) (lf 1130531062973005892) (lf 7449944167) (lf 7449944167)) (node (lf 9408965512754617893054) (lf 882796791798988838) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 140753326932048) (lf 1409359877)) (node (lf 96218744414351) (lf 123159664394326) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 891797947766325260) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 738665111048454152) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1215988393071165446) (lf 3416479) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9002857885867424759972) (lf 864785692092792876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1071941933398343700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 828743704826249230) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 1144009973803499566) (lf 1269787) (lf 1269787)) (node (lf 2056347) (lf 9298167918430513791028) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 1098969578946330662) (lf 17248821471) (lf 17248821471)) (node (lf 141303956299961) (lf 738672807629848598) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15637815461) (lf 136350985551916) (lf 15637815461) (lf 15637815461)) (node (lf 97926090784102505085681668) (lf 1144031961552699476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 1130533262130511942) (lf 16577781959) (lf 16577781959)) (node (lf 141304224555201) (lf 882802289357127728) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 1369155863667154990) (lf 7084324430306089467934) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8707854107422429315212) (lf 666610811988508686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 7305793433487435923464) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171597) (lf 12215148598) (lf 1171597) (lf 1171597)) (node (lf 101717107957911) (lf 8265105209906579554348) (lf 101717107957911) (lf 101717107957911)) (node (lf 761883) (lf 1044920335768289302) (lf 761883) (lf 761883)) (node (lf 1135043461982863588) (lf 9076861011850404134926) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1843393) (lf 1144019866924638272) (lf 1843393) (lf 1843393)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1062946279485440048) (lf 1990887) (lf 1990887)) (node (lf 2072827) (lf 140747555340310) (lf 2072827) (lf 2072827))) (node (node (lf 7181017131) (lf 109963242962996) (lf 7181017131) (lf 7181017131)) (node (lf 12027736542807803314182) (lf 129752774959212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257865) (lf 138005084799056) (lf 15638257865) (lf 15638257865)) (node (lf 3211529) (lf 1153052358302613552) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607917) (lf 7896026205547059920926) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 1130531059349127182) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 1153051256106614792) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704687637) (lf 16644333688) (lf 5704687637) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 900815588623450158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 891802896575283236) (lf 1728667) (lf 1728667)) (node (lf 113038991888536552793096246) (lf 8781397857995132813332) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11611185285) (lf 1080976071694614604) (lf 11611185285) (lf 11611185285)) (node (lf 12819292319) (lf 918844280784126024) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 127555698122856) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513899808129212) (lf 891802891542118436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 90671650296583557193433100) (lf 138550679928886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874311) (lf 138001058430984) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 1108015261108060268) (lf 15906726059) (lf 15906726059)) (node (lf 3522847) (lf 1062977067757174888) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1153051260133146692) (lf 1335429)) (node (lf 61026184060943) (lf 117661435084876) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514207752328) (lf 698139315498287116) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104396091621) (lf 828743704423596040) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 11363716799950764785700) (lf 7379481350381815316524) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5839052823) (lf 101165472841748) (lf 5839052823) (lf 5839052823)) (node (lf 1085498367919587504) (lf 882782498147827724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118209782145159) (lf 1080958479508570156) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 7896107282434980642868) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 882796796832153638) (lf 15101321431) (lf 15101321431)) (node (lf 9150697582724241866934) (lf 1153030366190682132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8486322024707295297670) (lf 138549069316126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933595545776) (lf 1080976068271833164) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927751) (lf 1130534361507938372) (lf 7449927751) (lf 7449927751)) (node (lf 141304359002305) (lf 140748629082150) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 9076861061328427384936) (lf 4630618117)) (node (lf 7010555477762724118670) (lf 139652339056726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 1044920335097200652) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1153012773199069192) (lf 1957999) (lf 1957999))) (node (node (lf 1171595) (lf 3383707) (lf 1171595) (lf 1171595)) (node (lf 9002857885867424645268) (lf 7527172396562072010796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794711) (lf 1130538756333289492) (lf 794711) (lf 794711)) (node (lf 68727597867093) (lf 747675608838094862) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269899) (lf 1080962877555081268) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 7896071254737473241142) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 140748629696550) (lf 876645) (lf 876645)) (node (lf 136905641238713) (lf 1153018271696814102) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416589961) (lf 100067235512366) (lf 12416589961) (lf 12416589961)) (node (lf 125907840344261) (lf 1117024657037197396) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 1130537660177088582) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171700960) (lf 9002902917461288992816) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 11879702701) (lf 9150359766565317345310) (lf 11879702701) (lf 11879702701)) (node (lf 16040681615) (lf 747682759824424974) (lf 16040681615) (lf 16040681615)) (node (lf 140203773485231) (lf 9002893888271801679880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1450127) (lf 13422362691) (lf 1450127) (lf 1450127)) (node (lf 101717107859607) (lf 9372026947921477763116) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 1130534358420930582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513980596) (lf 828744804740546580) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 352291) (lf 963880284506996808) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 9371846814931498893376) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1098975076504469552) (lf 1925315) (lf 1925315)) (node (lf 2072701) (lf 1153055655092715542) (lf 2072701) (lf 2072701))) (node (node (lf 11611234443) (lf 123157382692916) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 698134917183275016) (lf 15503794375) (lf 15503794375)) (node (lf 16712016101) (lf 1062977065811017832) (lf 16712016101) (lf 16712016101)) (node (lf 3195149) (lf 1044942878038360132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 1974449) (lf 8265006123018195828766) (lf 1974449) (lf 1974449)) (node (lf 1513271052884082760) (lf 1130534357884059662) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129722499121) (lf 6124985642184786214924) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 98966046916740) (lf 17046986878) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953526455) (lf 8855355985369596788782) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1044925283906158628) (lf 1810525) (lf 1810525)) (node (lf 140204444672231) (lf 792714903646765076) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15369281669) (lf 1080987066810892384) (lf 15369281669) (lf 15369281669)) (node (lf 17114325151) (lf 963880277192114248) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 130854233006190) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902529086) (lf 1098968476817162276) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 130303739125901) (lf 12885590080) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259986953) (lf 1130512367248523272) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722712141) (lf 1130537662861443182) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309861) (lf 140753327554668) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 140750776565830) (lf 1335431)) (node (lf 61026049777679) (lf 138552156323916) (lf 61026049777679) (lf 61026049777679)) (node (lf 127556839309448) (lf 747682759690207244) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104396091565) (lf 8707529810309797806088) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472331) (lf 3252619) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447573) (lf 9371729710346070769708) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164759) (lf 891794094777655316) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 1044912086343876620) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870385950048390) (lf 900815593925050414) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 9298059832039456702516) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 91269867634726) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393833) (lf 140747421122580) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15637733541) (lf 100067101294636) (lf 15637733541) (lf 15637733541)) (node (lf 680003) (lf 9371909871923351961676) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1130538759554515012) (lf 6912794663) (lf 6912794663)) (node (lf 141304358904033) (lf 882806693846089776) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 1153056760375722092) (lf 9463472261)) (node (lf 8781505959783715618958) (lf 139653010145376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 1071941932861472780) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567834670) (lf 792708306576998408) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302671) (lf 3506559) (lf 1302671) (lf 1302671)) (node (lf 65425170161703) (lf 9298059827641410191404) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120967253) (lf 1130494776001740822) (lf 8120967253) (lf 8120967253)) (node (lf 112434676557187077582389332) (lf 882806691564388366) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10551960982613777399830) (lf 900819985864613942) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 8265042165009354391606) (lf 8389107757) (lf 8389107757)) (node (lf 876579) (lf 882802294390292528) (lf 876579) (lf 876579)) (node (lf 1153058410315284664) (lf 1071957876451164182) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828759099600830600) (lf 11677630510) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026932878649893058) (lf 1144050653250650196) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13282160193960349040712) (lf 140754334302278) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 9482770504547611443392) (lf 140749300170800) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1543626759) (lf 3375445) (lf 1543626759) (lf 1543626759)) (node (lf 16174686383) (lf 8264925058224903012382) (lf 16174686383) (lf 16174686383)) (node (lf 130856783528134) (lf 138001058480142) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040911023) (lf 9002902895471056437256) (lf 16040911023) (lf 16040911023))) (node (node (lf 1450121) (lf 13691805772) (lf 1450121) (lf 1450121)) (node (lf 105015642742935) (lf 8264961095818015064110) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 747687708499165220) (lf 2056413) (lf 2056413)) (node (lf 66528440377399) (lf 1153003977911222292) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1400995) (lf 1080973874818842696) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 1116998268757901376) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 140749300785200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050138345532) (lf 8560081973902582349860) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8633859947400709554314) (lf 139650057355316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 698139315229851656) (lf 14430036103) (lf 14430036103)) (node (lf 16175145161) (lf 1099005862830047336) (lf 16175145161) (lf 16175145161)) (node (lf 3293455) (lf 108863999836230) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 9150485867354883948574) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 140747891392526) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 1153003977374351372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691241495) (lf 1116982328389730334) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184565) (lf 1008901980485746734) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241820749) (lf 1071946881670430756) (lf 6241820749) (lf 6241820749)) (node (lf 136905775440055) (lf 1153018271562596372) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702576) (lf 1135017065582329928) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 138005219573878) (lf 16443613413) (lf 16443613413)) (node (lf 141304358953199) (lf 8781695104366632828964) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028805) (lf 1130531058946473992) (lf 7047028805) (lf 7047028805)) (node (lf 62129722662957) (lf 140754334629998) (lf 62129722662957) (lf 62129722662957)) (node (lf 3227943) (lf 8560181070686570725444) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 1071964470836330564) (lf 548869)) (node (lf 8707709974640019669132) (lf 117661166649416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 1098963530357309448) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016382146554406048989228) (lf 140754334695542) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1646729) (lf 3195245) (lf 1646729) (lf 1646729)) (node (lf 16308953267) (lf 1080950779504394270) (lf 16308953267) (lf 16308953267)) (node (lf 7852433477) (lf 747682760227078164) (lf 7852433477) (lf 7852433477)) (node (lf 141303419363505) (lf 828759097855049740) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 47832447049751) (lf 864785697394393132) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 9298276001523035996206) (lf 499763) (lf 499763)) (node (lf 16980353229) (lf 1130538757407031332) (lf 16980353229) (lf 16980353229)) (node (lf 140204310323415) (lf 140749837598740) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10847144907794593103878) (lf 109961766567966) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575609) (lf 9371954905720602493000) (lf 12953575609) (lf 12953575609)) (node (lf 15369543845) (lf 107762542051396) (lf 15369543845) (lf 15369543845)) (node (lf 9445881521099734106302) (lf 882806693175001126) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 1108013059601662032) (lf 7158066364012550996100)) (node (lf 91277957943849737030778894) (lf 16643981396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980235) (lf 138001058463756) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 675614716265152520) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 3219847) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 7084369473998944649260) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951382) (lf 1044920335634071572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880275) (lf 9076861010750892507148) (lf 16577880275) (lf 16577880275))) (node (node (lf 188425) (lf 1080959579020197934) (lf 188425) (lf 188425)) (node (lf 2056371) (lf 8265105214304626065460) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1130533259983028262) (lf 1843297) (lf 1843297)) (node (lf 136905775554793) (lf 1153052356423565332) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15637733513) (lf 117659287601196) (lf 15637733513) (lf 15637733513)) (node (lf 1613893) (lf 1080981565829988436) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1044943975603830854) (lf 16577847527) (lf 16577847527)) (node (lf 141304224751809) (lf 1107986675215024176) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446959) (lf 139654620758136) (lf 62126769446959) (lf 62126769446959)) (node (lf 990904631520952460) (lf 1130538755796418572) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735783) (lf 101164197216264) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745222791) (lf 11678277678) (lf 11745222791) (lf 11745222791)) (node (lf 11437512780695877238806) (lf 9371864818334892130348) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 991329) (lf 891797948437413910) (lf 991329) (lf 991329)) (node (lf 139104933028021) (lf 891790796914212878) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191210140077751713934) (lf 963875879145463872) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 8265105215404137693238) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 138000521101360) (lf 1876163) (lf 1876163)) (node (lf 1024123) (lf 1153030366324899862) (lf 1024123) (lf 1024123))) (node (node (lf 1044936280432214152) (lf 138550143057966) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1630279) (lf 9372081028500401651824) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 130852286480464) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 9076861030542101807152) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 1450157) (lf 8264952079822667284510) (lf 1450157) (lf 1450157)) (node (lf 1071978770662473870) (lf 85221681266702) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946257) (lf 140746615816200) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8265006131814288850990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 138001058660388) (lf 1826971) (lf 1826971)) (node (lf 69826975260727) (lf 828753600833699860) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10773348923200854310916) (lf 1135017065582231619) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 9150666030031676768320) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 138001998348358) (lf 7047258149) (lf 7047258149)) (node (lf 9445872513900345131228) (lf 140749837729828) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 59926672416805) (lf 123157516910646) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 792718755695558664) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261412394) (lf 1071986464089030764) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408159) (lf 134152767570000) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 8781695121958818873412) (lf 77978150488493595035746308)) (node (lf 26941189349391) (lf 138551887888456) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147913) (lf 140747891343368) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 1152998479547695112) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 9371909846634584522782) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726246480931749908) (lf 792714906532446228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419314353) (lf 101164465651724) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 100615985488007) (lf 918828892922937388) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 7379562419573154644020) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 1130500274633703462) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 8781532965983954173972) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15503646887) (lf 123155906297886) (lf 15503646887) (lf 15503646887)) (node (lf 141300197695665) (lf 9298276015816687157320) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986815079) (lf 1062957274601717828) (lf 7986815079) (lf 7986815079)) (node (lf 141304359002361) (lf 8560172046994641551398) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 140753461166160) (lf 2483101701)) (node (lf 131403384971431) (lf 131955757547606) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 1130512367516958732) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368015970476) (lf 1153011673687425032) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1215997189164187654) (lf 3441021) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857885867424759956) (lf 7896071249239915102252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120885333) (lf 1130534358286712852) (lf 8120885333) (lf 8120885333)) (node (lf 2007157) (lf 8707529813608332689422) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 900818886352986164) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 9371954894725486215220) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821469) (lf 1130537658029604902) (lf 17248821469) (lf 17248821469)) (node (lf 136905775456441) (lf 1153011674626949142) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416491657) (lf 138550008840236) (lf 12416491657) (lf 12416491657)) (node (lf 97926681079912863791333380) (lf 1117015860944044116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1071965573368102982) (lf 16577781927) (lf 16577781927)) (node (lf 141303956250849) (lf 8560172052492199690288) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 1369155863667154988) (lf 7379472335485979164702) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1062970472097415308) (lf 698139315632504846) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735727) (lf 882780299124572168) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879440525) (lf 12886237248) (lf 11879440525) (lf 11879440525)) (node (lf 135802102669491) (lf 8855446056262632734764) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007711) (lf 1130531059885998102) (lf 1007711) (lf 1007711)) (node (lf 9298276040563618513076) (lf 1153051256509267982) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15033958558) (lf 918844286085726280) (lf 15033958558) (lf 15033958558)) (node (lf 4362592311) (lf 900825484228100160) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1130533260654116912) (lf 1892547) (lf 1892547)) (node (lf 2089211) (lf 1153049058022850582) (lf 2089211) (lf 2089211))) (node (node (lf 3154468875) (lf 112162266251316) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 138004682096667) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 138005219033168) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227913) (lf 1153055656837546032) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 16174686381) (lf 8264961087021922041886) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 1062934733740933134) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 1153052355618258952) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 98966046916740) (lf 16643981379) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288719541) (lf 9150485876150976970798) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 1130512369127571492) (lf 2056395) (lf 2056395)) (node (lf 140204444672243) (lf 1153012774004375572) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15369347237) (lf 1080976073842098252) (lf 15369347237) (lf 15369347237)) (node (lf 17114325175) (lf 8265060189303468556360) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 138004280049768) (lf 7852564549) (lf 7852564549)) (node (lf 9335178535360133824700) (lf 1044925280483409956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 90673421238059478307651620) (lf 139650191573046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453641) (lf 882790748243132424) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 140753327317100) (lf 16040943819) (lf 16040943819)) (node (lf 3178789) (lf 1071984267011932264) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1044943972181082182) (lf 1597573)) (node (lf 25841409253391) (lf 123158993305676) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 698140415009931276) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823949) (lf 7231790284410349322248) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1207006482449645572) (lf 3457393) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11363716799950764785684) (lf 8264925065921484406828) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7986667543) (lf 101165002874900) (lf 7986667543) (lf 7986667543)) (node (lf 1153054011731837104) (lf 8560172032700990390284) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 819742003734659206) (lf 1116987276527599660) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548443) (lf 8265042163909842763828) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 1130511269750145062) (lf 1843423) (lf 1843423)) (node (lf 9372063017957162926262) (lf 1044916484390387732) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11879637157) (lf 139648580960286) (lf 11879637157) (lf 11879637157)) (node (lf 565315) (lf 1117004865827668044) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1098986071620747332) (lf 7449927719) (lf 7449927719)) (node (lf 141304358969585) (lf 9076861025044543668262) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 9003083092232709718120) (lf 2483200005)) (node (lf 8781505959783715651750) (lf 131956428636256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 1130531059214909452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856929839) (lf 828759097586614280) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11745222791) (lf 3408255) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 900814489111822380) (lf 1499191) (lf 1499191)) (node (lf 712777) (lf 140754333892628) (lf 712777) (lf 712777)) (node (lf 68727597867061) (lf 1153012773601722382) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302559) (lf 1116991674574110772) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 8265006136212335362102) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 140754334040102) (lf 827427) (lf 827427)) (node (lf 141303956185273) (lf 882806692101259286) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15637881009) (lf 105564793733166) (lf 15637881009) (lf 15637881009)) (node (lf 112713432342661) (lf 1135039055815114836) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642313) (lf 1107994370387132486) (lf 66528037642313) (lf 66528037642313)) (node (lf 9482770506747171700928) (lf 1044931877553176624) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 1543577607) (lf 1543577607)) (node (lf 132503030849709) (lf 7084333437505344225310) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845511) (lf 1130494775464869902) (lf 16040845511) (lf 16040845511)) (node (lf 16040943791) (lf 1153029265873731592) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155209) (lf 13423370312) (lf 1155209) (lf 1155209)) (node (lf 135802102669479) (lf 9372080991117006307372) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 1098963531296833558) (lf 1827037) (lf 1827037)) (node (lf 1135043461982748852) (lf 675621313334919188) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 417827) (lf 1008916278633300040) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 918839882737614912) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1130537658700693552) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675347548) (lf 747687703466000420) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15772000427) (lf 131953475846196) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 1130480481410842632) (lf 13490512007) (lf 13490512007)) (node (lf 15638241481) (lf 1130533264412213352) (lf 15638241481) (lf 15638241481)) (node (lf 3244301) (lf 1062957276547874884) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 16174817457) (lf 8855301933377975222302) (lf 16174817457) (lf 16174817457)) (node (lf 1513271053890756684) (lf 1098963530759962638) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129454063665) (lf 7231790286609372577804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 98966046916740) (lf 17046683715) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184567) (lf 9150503890549486485550) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 1130531060825522212) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672215) (lf 8560081965106489327636) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517413499013) (lf 1117015863829921888) (lf 99517413499013) (lf 99517413499013)) (node (lf 9371810785588483047582) (lf 1008916274136907848) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443580645) (lf 138004682702958) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902398014) (lf 1107975676206120996) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 97318390243469) (lf 117660629778496) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 85221278613512) (lf 5436416069) (lf 5436416069)) (node (lf 62129722712109) (lf 1108016360619688046) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326245) (lf 140753461772398) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 9076861042636729712710) (lf 1597575)) (node (lf 91277957943850287122169894) (lf 139651667968076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 1130494775330652172) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 8781316786604770230280) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988677) (lf 3277175) (lf 11610988677) (lf 11610988677)) (node (lf 134702859493557) (lf 7084360466799689891884) (lf 134702859493557) (lf 134702859493557)) (node (lf 122609976533143) (lf 891797948303196180) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986896947) (lf 1062926485121794060) (lf 7986896947) (lf 7986896947))) (node (node (lf 963870386419851398) (lf 900827139535339566) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564827) (lf 9371846808334429126708) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 137999850012710) (lf 14967038111) (lf 14967038111)) (node (lf 8121147509) (lf 8781695095570539806740) (lf 8121147509) (lf 8121147509))) (node (node (lf 12416589991) (lf 105564659515436) (lf 12416589991) (lf 12416589991)) (node (lf 1614019) (lf 8855446073854818779212) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 140750642962500) (lf 16040927463) (lf 16040927463)) (node (lf 141304358904001) (lf 101166881570864) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 136355548954736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 1130534357749841932) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666995246) (lf 8560081958509419560968) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1433743) (lf 3539327) (lf 1433743) (lf 1433743)) (node (lf 65424633159703) (lf 9371846803936382615596) (lf 65424633159703) (lf 65424633159703)) (node (lf 794709) (lf 792718756635082774) (lf 794709) (lf 794709)) (node (lf 139104933028083) (lf 101164599869454) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551960982613777399822) (lf 1116992774085738550) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 8855337975369133785142) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 1130511270421233712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933496) (lf 140749837615126) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1044936280432230564) (lf 117659421818926) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 918844288368394372) (lf 1144052852273938516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282196222757368004680) (lf 127553751547984) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 9482761497348356702400) (lf 8707908134668730171440) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 12953460911) (lf 8855220868584682405918) (lf 12953460911) (lf 12953460911)) (node (lf 122059348295822) (lf 882790748645785614) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718383) (lf 1153030365385375752) (lf 17114718383) (lf 17114718383))) (node (node (lf 96766553849992) (lf 1335380) (lf 96766553849992) (lf 96766553849992)) (node (lf 135802505322647) (lf 9150404811357684154414) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810587) (lf 1130494776941264932) (lf 1810587) (lf 1810587)) (node (lf 69827109511271) (lf 6125057704176870785044) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1466531) (lf 1117002669690388552) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 1144019866924777536) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 140754334122032) (lf 1876069) (lf 1876069)) (node (lf 114852565098911132447113276) (lf 8781442902787499622436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 738675560167014408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016073) (lf 1130537662458789992) (lf 16712016073) (lf 16712016073)) (node (lf 3326223) (lf 140750777417798) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188989884648439812) (lf 3309929) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282405043) (lf 9298059819944828796958) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 140754333843470) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 828752500785184780) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838725143) (lf 1144003926154002462) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 8265105211006091182126) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 1130534359360454692) (lf 8389369941) (lf 8389369941)) (node (lf 136905775308983) (lf 882806691967041556) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368103) (lf 95668115193886) (lf 1368103) (lf 1368103)) (node (lf 175926223028284) (lf 1144024264971288648) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 17181376667) (lf 15906676933) (lf 15906676933)) (node (lf 141304358887647) (lf 9076861023945032040484) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6936768500368374268044) (lf 138551351017536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899512329) (lf 1062934733338279944) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930637) (lf 1130538762775740532) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260711) (lf 9002902928456405270596) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p32708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dd41528ee2a36b116c7598211236706dc7ad51b18e6e3de288cd119108946be0189170a35b00c48b88f750aee1c5a8d5c1530b360afc0c4517fa2fe3dba8d4c1530b3a06228d0d1a100fd469e0a08eb2a34b08440c3517fa33a3db48cf8f5700b646848bf51a390a6461c0c351a18fa620cc42a8780a33f06947b1519d824e3cb28cdc04521d146661cc859909260f3a8cbd169030d465634e86eca2d345a44015193a1263dd28c8c1291dc5463e08183cea31b420c427518b854a03d28c4c011003603c28c3c865100146160a9818922d6061c15b8f770416460e2d3877d226646062a98660a2ff45dc03f517d8ac216fa8bdc0070b7d45e61e68007a1f621e2002c0771eae01e47b6859d00e23acc0018001000a001c1089163030e04dc401883310aa0f3c248849302360b647bb5177805a3b8c070802901e114f629e853922eb084c0c351738c56154c3665171872e15bc24383b0a2df1f4c882c83310aa0f321e5c399079512ae1d0840d220912a625484e1095545b624483b0a09f0e7c827516b857e45628b4c833110216ea8b3c7231ec60a947ba512d805e00ac74044998b3212641e7408f808a0084047912d065d0bae43287d085d30ba418d82eaa2b3054c8ac5165817a046a8b1c1530422061c05591618ffa457e44e87daa2bb004c0088116a2b7004408c51598b26018c0c450938d421ca438a42b58dee1be408d42b1856a0c4c1584b138a360f4c2514aa58a4219343c2489986e6424a36bc6d116260cf454f46d1866e0ccc19a8aa4823f137426b836f0f11046e08f801b023518ce211845e8c5f1b5c2a286d08a8718cc2a1862e9013226440451578b2216fa8aac1cb0445454e2c3817ca2a317a4330514f86d60b8a8a6c55b004d452e0708118a29315042a18660a28f3f847f286651fc522ee1118749117545164198880a28715fc4575141914a21341e6416782a200cc0f58166a27f038407a513d8bd218c289dc74f0e9a1ee238bc6a10da51c4e389854d0e2d3eee7dc8fbb0cca3eda89cc15b032b16bc0ca50d986ca436289bc39f0a060f12418c8bf061e21044185135858a228e45c882591462092899c5a70efa1c42898c39f0b0e0f12897c7110e1e0b84252512d853203ba895c15d03aa009a894c77d0cc1443602d910ca24f00742ae47818b3a0f361cc83cc845708ac3c08660a24b0e6403383ce9137223c44d5123809a03c2890c15b0b56157288fd04d0f95447628b845ea23701fc3f8c7f12233229c3e6511790fa205e44e8816a22b16f4889c1872223413443c510f914a204a42cd0fb10b144361cc83cd221701fc42688a50f95442620383ed17e9441e0e98234a20b010c1e151038aba1d4435384f2a2030c3c41a88b5105143fe1a8837c844f02a41134811866e1d62113c8b11022089a87ec397075d39de019803b1ced43ee452884ca1f3137c2788446a1ef05440b347598e8e1d623abc7470ead43d63a3833b0eb143b63a890eca1e70e5c2b283f9075d43c63eb87f2a1df1dfc27986a30d9943b635184f2a1d715941fe85bea1d3038407850e78a4a0dd43c550e58e9e14743858788a1c704bc1ac80fd027943862ec869aa1830d4486050df867a18143ae50dd8a560e0486dc86b10da20f286cc1d304a608ea44ac5010bfe225286bc3690f151db6283876ca1ab10a43a985210ca61e2c18e85f081f31d343b5876d0d4215f42ae40f381e6004c07c50d3809a0efa868c52b0ef222cc43347e391461f8a867c3730f1943362bc83bca19719b42c685c0a193159c0b350c786de1e1a858c00b000242c2862c287065d430e13f82e4a1830cdc1c050bf809a03d285ec8a510f142ee070811c8f1b1d3c3c650b9873e05640278026a16f15fc21f83c4911722944454c7398ea31cc27950b58b0e013c1e0484990ca2122859c8a70fe11fde14683028f871f0c3fb4093826a024a858c5650b7e41dc1d850af8a0642b62118446a12f05b401347e5a12e1f92855c635047542a684f832e8f931f943e488670a55429e2c0862ca14b3cd41c88f32a1471d3c0ca85ab0b5e1e32850c15b0329427e0738116a13b038408b509b83a6094411d5099819208ea84bc8b510cd4256840852aa1271d3c290865f0f1542460ad85b103291f5e44e87d691132274444508f8a0a2872846c6a10d99422e2818446a1131e543138ab0a10f14141a390858e9a1db2841c8a71089201e4568806a10322ac434507f909221943fa507d8682419a83dc5df083941e60e9905e8f0f1d3c3c35077908a229c43d50758d6e0cec3ad48af8bd218aa40fc81f114622ba839c1d3046d41c62d085e0a0df1504388506d8b4e1c4244bc36114d51f163e28896a0d722cc454423f85da0c8c11f506982ba057c197506783a60812832c34f20a1418e829837ea0c3414c1be505f82d60d140ff505d852e20dc40ec8ad1039416e1d183a509e5416613f9054a0af0cdc507505583a60d141975053915620da828c27b0589413e2c183c2a09b22943fc483f870a0c123e3c7c7107d20463e3881091771de445d880f9132203a405c8b51015412e0708026912b19e43ae8895115722b44555049906a411e45a87e4a08b22f43f5c86d0fd522ce45a88b2a0870d141004ea187020e1645988b510690e0e74f8e890cd23a82182c385060a0e0a820c34f070540fe2f8832909e5) (ReplayFast.packedGroup 6 0x18f60a98591073219b41099115030e14d4401883310aa22441e791a70c79432e0a990cb0426444a8d3c4912361468e211844aa33703441e151918b4e474288ac153042619b488a5179a22216f28b6c005220b164488243b18ff221340c48187079e0adc1088491076142fe28e90cea17700e487590770fb138b688885be92ab45e42de484f800e16f23e8c42308b90f0e71680050812023a1d8d1a70235023e716920d1eae0164002920d1eae164c1d883a1011e38b442792151dc64824796849b093e25547b487d10785255600290eb0fa321fc43287d12335220639491f8909f001439091bf1eed1f661cb856522d90ec67b1808f092238b400285b51eda106c1cc859100b60f3c4278853114e2194422887f241604a47ba8ee30762455c875855f1ed20e7c8f743b182523b8c002871b0e423ddc8fc8f690aca00c426183b0878701340028cf319e216fc8be855f1ee20f1485b91b8811f023c7ad8e2d000a3d8c8d191e90fb23ddc2c7919101c20f0c03c819f21763d5c15b815300b206244018833110242fa1e1d191000a1f647bb858f23d2468c7b18e2d0b6a3db420d805b2332124c42989551702219417c887f217643ac2df80111ed2157c1e15191a32238b23ecd1e91ec6023c7ad8e2d05b2485477190bb00a601e47b687d923ed48560948e2ca413049c71651a39ec638b4002871b0e421c8c7bb8f751ef21a8490a8f570b2601640938f2d05b2424c89985ad1ee63db48d18eb300e24822901c399240548562d782d72125484e87684f301d2120a8fbc0db23ed48461cb83b0a41f054c0c4512d809244b2906cf63011e067c7ad51a382a646ec10e91a2a40b16448b751d18efa1c3a8d8c7710e25065603b815b05c20652896c39f000a16448ab917d0abe47447b848718afa46c23ecc7d310660a7642a8005028716441e6408f9ec638b4902849110e23db41d08005081209042da8cf319e207040ad807b024e3cb425082d51eee42442c78721041604a477180e1213a04dc0a181411d6601543ec807f005244b4013808f053a44fa3ecc0050fa61f2c41988a511021f6487580ab1ed20224026802690e3001420483990b22016c1e78853109a2194452887f0f96482c4388f74a417158c3919156a17f43ac2df8f690ac63dd415290bea41342ec8c852078186009a902c0051c5a09042da8f63038246440938f2d00ee0b5485d5203892a0f3a900c5b10b523d5c7b9917582a645d28ffc593234947f62b2858d0cda16f28fdc59122f147e6350853d8b0614f28cdd19b23ef44b403f51f5809a43a28f9c02d00fd47b62f487610c5145163e991450b7947ae8a287d29edf197c86740059ede3d8c8f580051ede47b42bc83ff1ed147b68f683a1000a0f841ff8f6923de464222cc45909e547c61d0807909420f7a8f7c04d0785434628590d0910f229c4434465884613ca230c46109c611928f6cf6d000a3dbc7b183f323d706ec71651d9914a1f62446c89d11194676887824a9d03054c8ec48298c7e200c41988908fb708440c387fd113a1f6c057808b1d01051645a8829061d00160a2800500de38b403c919ca37b17542ae51b38b4646f2002cf6f1ec606ec0024e8181ae3a028cfc0db040d00167b781451eda467c7ab859d1c5a3d8c8f4800523651bb634e871f0dd900160388eb300a646943fc88a50f96001403f51a582a646928f4d19d1c59479e28b8530a3cb15d42f4867d0c59478e1a382aaa3c31bfc2544145828a38b47b781bb1ec5477e1cf83c2a3bb13a427184a2a3b7034475951d9830e0934887d10f0ff1475e18a8234a3ab151438751d388be13a425151d188860f128e2c39f0092471214cc29d05320cba8e7c42308c547362f28606a3970a9407951c989221c4a2a7c54f0aa2009a24cc399057e12648d49187a30e214a8e3c3a10aea012420591c588860f028e1c441087a13ca8dec579238546ee2ca83cc8a6f229c4229170828b3dbc29b8144a20b441440151b9887613ca8bfc6ef0ab945de02d91988a6f14dc299917f22ed46b6299910ca2ef3db402d91ad22ee01fa8d6c53322dd45fe8bf8059233e3d5a8bfd1b90fa22194400919f1eae061c8dd8f6290e301fc093812900523d8c7968ee3054a44fa168c2d1065d1a2e45388710a7d14f615286d2875f008405341459ede33cc1d7917f0b4614f47b187370e5e3ddc0d28f5702a601642cd91b90fa221944008189030e049c09482b704163cb4771909d028605140a087891d66084410e8f5b1ee61a2c8a8453d8a7a3ddc7b181a51eae054c02c859b23721f444328801237914f62d18575233e3d5c02c91b90f9a1f4c3e888a710662194422889110023d8c8d68f6908161784331867d0d163dcc7ad85970a7a084c31f51c3881617828e0c39700620ec28bbc12722ee3cb28dbc491056e04728dac59d221946c635087610d990ebe7b78f7122fe467c7ab80591ec646e48d887d110ca20043e688a7108a46dc1d7805902a6168c1d083df036e3d6c8df8f770b36061c8da82131ee546fe250919c875f102c7b4839700620ec41d79171091246b421a8f751dc63ddc74082a5057e011489f8f2ca37b061c8ddd1b51ee606dc1098f5aa35b0e5c8d651b9874201fc01480311ed2102c2bc83c2a36f01640a987d110ca20040c481830b2e46d47b951ad80620ec48b88489235a)) (q (ReplayFast.packedGroup 6 0x148c1b68146a2ef010c2bc83c0a2e71944230516d811645a61088f6ca2cf157c1e05163879a001c2e051618d0617828a9c15b004d44c629990fca25f46341cc45c390b6211a2e0c5c30a661702896c57f2345445603788a6a22714940a350e7884e024a872cced19de13ca11fc36b047d437e21890fca1af41dc85b50d3a22242da866d0b70aca00e443d90832421432e823813ca193017c8ff50bb8b26061a85bc5650b7942d62d483dea1471c742dd50918b2219dc1e6908f90b211e27bec6770cde3df2844c78120eb461c771503f886243ca7bdc0611edd3da67b487809ef319dc33a8f7a9eef1384274845e9eeb0dac1724f738af2477a7b7c7810b3a08447b44f6d815e45840c34f6990aa46dc0c348a589ae229245ac5170c6522b62d883de914f168c1ef48a589b6117a44fd05b242522762d7912e912b1d1c44a488f8f264222442c5932229220e027913090ef056c85148758ea640fa439c3f1241521c602a91fe90db01648d2449980ce1262115c687045521ae0a890c88ebf1d1c86f4139825e04e209fc12f027d0f3e3a3875e82cb05440b2416982a205a21d5c39707550eb61cb83ac87670e5c1d9413d825e04f209dc12f0275060e0a9818287330e641e7418782a6061a0c2c15303091dd63a487748ef71d243bd47778e921dda3b9c7490ee521963a390748eb71d1c3ad43d187320f423aec7470eb91de63a48778853b0ff414e48418e4a21c23f6c8410fd920ce436886a8fbf20cc3ef47d390661f4a429c86510a51f7643287dc90c322b4430482b915a20aa3e0c8ad0f81215e45688568bcf22d42f3482d916a20b2410c8b51041218e447889e90b7227442d427d914e09f23eac8a70fa9003e452800e8bcf220c2f34861910a179a29fc8770a7d217e43a853e905f21cc29f44d590c61352416c85f09a920ae43084d4861f20bc1874819905a0c3a3e0c82b061d09f640c827c801f1f040074f638ec215f48b94f5b8aa618aa7abc06123753b8e03391a89d670fcc8bb4e7782b2454a0b3c56d02cd2a963a78aa48f03019c3c04cf3806e39da3b6c74d0ed921161cf90d290071d3c86b47f9873e42da3ecc39f21991e2e281908e81d704cc07546ad8ea21ab20eec15d03b91e163a787848f131d3c3c4476b8e9e1e2a0bec15902f90efe1cf83be878b0e7c1e245f18ea617c23b4c74d0ed51d9e3a6876889071d343b343df87420f7a145c15f05150e961d28482828f04c40a3476f8e9a1dba1e0c39f07810ef61cf83bc879314847b743c38b5a47c21d8c36f21c908263a790e6831301ec84840f5873e42d2031c323063a0b92001c3c300063db407a806123b500162c8839922f60f22001cf79078646e400283c3000610347b483e11eae164c03190bb21d63b8c43c80e1114a1fe4002859302a60f0c031806b07a6082408c81890282017c75940039eae3d8c8cd80050b260f0c031806b1d66017c679849109423ddc3ec88031ed20adc1fe90eb217621ec77188a7213a21140da813707623d6c001916299e73acc02f80050b260e841e1806300d60f7c06e91130b523d6c29a8f73042219b44149200816302c401347d980be0f0c86580050b26054c0da8f5b04221f648cb4803a19600142c9815307863dc4401818891430ff485d480387fa200c7b4883319e622848ca8f74a2270f0c031806b07420f7c2d48f73000a164c75980dd00be3d6c3369169240143be29a863ea1970f0c00285630aca3dd46798f68a17b1d8c3dd4f7980c6001439087231ec63ddc7ba84a10b5a0b6484943b180c603841e1803f07613dc62c981531c5a0622104c2b7078610347b483e1000a0f4c1ea82090e421c8c7b191931eed08260028593056e0f0c031806b023a038485d8ee280c7018c7b1420384060c541044f2d89b6118a679c58309551f6e32886948fb30f0c00286731ee215fc25540638786068c79683c31eae03747ad919b00c63aca1d8d171076118f633285b880c700141e180630b26054c3ed429d80721f6207ac0051eda0fc414e80f50e363db41e180051ec61c843918f771eea3de40d182d90d4218f47ab4cf18bd218a214ecf2d053a0494771429da2263db400283f11e5a03d438d8f6d000a46147ab84991eee0a742af85631eea1a848b386d2853b3db400280f50e3616441cc829d1066200c8d48103079e214c432887f22da3de2448c043082521362c891a7217a455a07ac89101e90ec68c58f7481eb00147b683f1237e16446798cf11eb6432c7b980f51dc642ec7b48f630762229443c85bf0b8245f49058f790abe198c7b88f750ec20e442f487330c521edc21f843b21dd0ec68df80051eb621347968f6d07e2054c2c88399076103d61e191bf000a3d6c4268f2d00d63db42c883f121963dcc01f80e1234e229443c85bf0b8245f4875920b1ef2157c3318f711ed23dd43b085e9073e18ac07a912d23d121360028f6d07e246fc092884d09323b8c7b185630aca3ddc7ba88811ed1463e2bf91c4909b054c2c8839922ae21e445287f9109a463c0c4505986d641628c2d1851ec547a61a2912b03fd474614680f4a37f0f0c7ab91b983463d8a8c2c1a3078545b60028591222a16f47b9866322da46128dbc833100546c63be8712a34f054c1cc87f9109a06248db83cea2273d6c448c0dd078518f61e1800522663dcc31e81b51eb5) (ReplayFast.packedGroup 6 0x404c018807f0f9a42cc92490391f2e14cc2c9903503623dfc3ead21702d114f604b92452025086e2b3802f0b2601543e687cb21664134435816910e242ec907827b0672085c10d8145100a07c204bd02b248e025c924804d23a239ac766805500fe049c0178f511fe649a47bf4097a0723e5c8e88e6b1d9a1f2c826853d206a21c404b8fc724ee3fca29ec7cb21f6492402690391f2e15e481592470f02498c80f409785d621fc3e5904d012e3a9c924804d20723e5c8e88e6b1d9a015429a8ded0b26102485d85bf0b7a082c38d87230cc63fcc81d903d0b0614f41e2854d0aa6110421e86610efe43b204bd293206a4924026929523a239ac766808b005601541df842d012e1f349384097a3a239ac01587d5012d4a561f08ff320723e5c8e88e6b1d9a015494990350b264a2c3e5904d241e0adc4368fc705d621fc9249277071a16fc38d872306060a9481d5293a3a239ac01590391f2e4a4c80f859d07e64432949d2490af201349315291805a0ffc918527f906a0e0293cc7f702d149de2b381a91efd49c693b807ea45b20041f0927ea07340e49169034a1a715cc86951e9808a03da81cd27923a239ac766805520723f1c8f49013006201fc175887f205619dc2e085650f9a420c90887cf10b612f423c51e9a3a239ac76690391f8e01548f4522b80920efa8f4d27923a239ac938807f05d621fc91585c10f9e216c3e690b30e463fcc81d81991efe4a24753902b0092160c8f45271a3a249c4735528f8b060f12938c02f24e14a262b39238a4e349c47bf5285902e092a93dc59107ea00bc93ac56722894906017807ea073067c7f94535a072490481a927b25123dfc29a85670b1a49d229ad2851ea24744735887f05d614d2946c5670b1a19b491a9238a51700ac02a807ea5134a2c3e5904d2072474473592711f2e01648ba92891f8d4a2e9428f5123a239ac29ac53500a6016402a8f971d9a05048e88e6b02523c8c7f982d5213914d693d91d11cd614d49418ea6a50b49ec8e88e6b0a6a3a9c015805700fe3fcc9428f7f23a239ac81c80570f9641340d481991f8e45d47cb52878b0e4a1a944c1a91fe54a1e02791dea50b4744735805724f614d47539039248240d42b3927d20554a0e015807ea50321fc93fc2eb00fd49f6015858d0cd645168a2807ea4f7490481a9279a3a249dc7354535a48240d48e88e6b0a6a49de203902aa4e710b487e4535a48240d429a8f7f0ace40e42c6927324d60bac43f92758b7a19ac8155273a3a239ac02a80cd1d9949ae935926fa3a201fc7354535a4d6474473580cd1d9a015403f80cd1d9a40e492090350b1a1f2c175926f111621fc7e3866d0a6a16f2938c1991fe549be8e88e6b00aa490481a90390f9641340cb8f9724db087485d526b80524744735802f1efe00b479181271ea23fcc934c0e124870a8407751e9a3d211d2427c58d109d49068e88e6b2486407c92090392486407c92f8fc724d2487c7cb5269a072490c80f859523a239ac0ce8f7f24cf00bc886504f809a413a921d1d11cd6490c02c922ea487490c924526583ca092a921d02b23a239ac9239243005200bc0188f7f202615ec931c40b23bd491e8e884051cd5490e92f8fc7207240ac33791d11cd601fc3e687cf2106216c92192471d4d490e921804b009a3dfc92c9012a48711d42168431202615e4921445988a611628bac59722e9491e066925f1f8e40e48e88e6b1d9a3fcc923904d24c606947cb52479fe649948e88e6b00aa1f2c03f91d1248e39aa922d1d1248a39aa932d1d11cd600bc0d88f7ea4c7165c43652618aee1cc42f0525f836e3fca92ec42d24b715cc87e52598ae6437a92bc5950056443292ac27f05cd494e8c687caa493492479152518b2e016410e807f249f447c0c3524d8b2a4432925c853079949268e881291cd5491e202902aa48b0fec815524388160f02920c3ef2055474606b91d0a47f19dc1f685bca3a34744753523d90b611d28e8cff301ba3f1c0d781bb03463dfc81a8f970ace07942c992390fde1fcc859904d102e21ec8648ecd205619dc2de824b07da474291dd0fd20ee16f28b6c05f22d948e601981e521ed445e12591170b8148de0518448a46b42cc43d85bca467212c3e18168a4631224908522f9f2e48b60d28ff2a45719dc81551618b3e45828e8c21323a2407a914c57321ee41fc9085227863a0812912c1691efd488e28d91cea443146c25151d188b640e2869c03b23a205a2227c59321a5112622484db089d487e2ce806704263da28ddc0392375487630f8694a2cf16441f683cd10a243ec42d887922cd486e11985ab2141435e86b903ea433120435480eaa42f0a34079520380ca480a90ac6bf0ab9484e09b814ea41b10b431451f186c60e5229ac53523e1482e2bf920988860f127afc6770cd63d7a900c27f055547fe27084e908c547e683b85c0a32743ec8c951f789ce13c422f51f1842a18fa8f7c523028d16e683b85b8a3d310b41e251db8a4e053a8e2c42f21e546fe2e18474a37712241d651b98e623d8a8d8c423088946a61b7832ea34f22948f3519b8ac219c42dc51978afe0f12166c2cd0239465639691b0a32721e485b50d3a19219dc869484f879a19ac427518da1f61e028c5c527085a11ea81fc035207d46162b79210a2fb040c1cc516788ea16f42169166a2f7))) (q (q (ReplayFast.packedGroup 6 0x4cb60f4933112054c9618f831706520814989896f046a492c278813309be04d499681e9264a240c013839f089a4cc64888435265f34541088c5ea65b30746098c190422079c4815325a49607a418b8329040a492c4b793130a9213c427384df0896117c488932526394c2627391418742117a4b7d24b062e0ca4102931309e2137c225845b026604d44b781e912224c74219839f217234746d1802700061674033854902ce0f043f783e1228125be0998135186219d44b78c1903ce244498e839f004e156c2a485510aae24541e08087261125be22d8c2d186204cc09a81592172009c614931d07c625bc4a880870bba105a995d11f00fd4ca61a9837e922304cc09a890f1222009a98ed31d086610bc614531d986210d46c3524b862e0ca41029313026604d4692924b004e05642a4931d1b1e4c946d5859d1872056467c80330a924c9c1e083e1221a021c5ff532789e2137c225532589e2137c98f844b07814c7e206840b03814c7618b8329040a056467c8c3903ca13c426f83a7089a4c6c487524b862e0ca41029313187213c426f839f089a363c925931d19f1492e69283a11b5616741cf8d8f006a492c6ea81b317fe0fa4886524b9a4a0e846d580670b3a0e7c6c783e70aca492c2ce887f247e370a989c4f10266137c09a815b004e0e7c1d0844d262630e46c78dab006a4c7c67c819b033a2ffc6ea932388024c862c8910ca63f0e7c6c7931d83ca244498dc4311b854c561cf8d8f0ae600d41d08dab034e2ffc1f49314921b0e846d5839f1b1e0f9c435890d0fea021c1758bff2633016c03f531389be13c41cf844d26264c4298bd23510d54c4e26f84f1073e11340f38911262630a42178c30a6270e7c989531580b63fca988c39f262207a44889313886a10cc6c35311a6163062987cc3d1872158418b8329040a3084099831f026a307411b82131206079c60c81592172009c61483a1185a019c1f38884920704cc09a89031202009a986c1e718314c2e0cc8c24a61317740e08159004e05d42ae460b8c16185c2ae530789f6418c3ae517387a603248b95305869e0b041bf8839904a20e2981c7530bde13ca980c15d02b608d297fc10b0222009a97ec1d904754bee30a86090ab91b2e36186cb0ab94be62a685410da54bde27484e3094d4bce12e92f2a5eb22cc8238361259a04fc31a80a908cd4bce0c58238a5e316140be52ef8cbe08e2976c373047b1bdc28e8788847308f418e8238a5d702fc328826304752a963cb86f715494ba60c582e8a5cf1e74972c64f25b94b8e0c592e180c608da96fc57b02f94b761b9876aa5b71b8c59952d9870a1dda96bc6b70d722df23d6c5050f594b5623f80eaa5a70f7431952d186864212967c639259b0d842898778a59709ec16052c98856024a3d6c7ad210946062a69180a58f14043ae48318e921b8c13d88310eed4b160f08292a5870b5403b909ca15702a485552c18a42200a95fc6f90f114af63e0882305814aee31c8774a573062c11b429584f60a5295bc3c308c107c60e5824503e11d7e280875ea56b194405f8462a5671e94958c6c70ed14abe31a8778a55b10ac05a8092a55706448a7460d8c3218342ae52678a1e499a954c3550eed4a9e2f4857d0c514a9619d86bb0eb5491e1a49246a53b027c94e52a383a6095405f865f06e608ea950c16b05554a7e31c8778a53b026c013529b84ce05ac0de52998afe477a94bd0610eb540ae289902aa52b0df4949d0530eb949de1a487a50a0a1da2451c8a30eed49c60bf82c2a4df0cec40f875aa4d720943f452478a0a1ea492352678dc21dda931c16b0559497e1ed855ca49301cc01350138a8a404a923c61d2109491630f80a3040948be152862e94b30d7c1b08a58a44b0d843bb9217a08a04fa8e8d0ed0da5207e40f8296a30b0c8c100511589fe1ad43ad504b8c0a290281ac6eb0eed40ae1ad86e30eed407e13d8144a027154c3144f7f81f61b641734ecd831608d2735c5732471206620791148a6b01c48254097a06a20648e88e6b012e00a401780311efe404c2bd91de812f461429a809708b6407c8e88e6b20560fbc766807ea30b14d404b845b203e4744735902b07de485c40c503590320f8481a840b203e461490bc7cb21f61e04917518587c23b34935516f80e2217607090b8891f20b442e848ea06b47447359013006220641f080970a6a116c80f910d0b3a48ba7f9d11b24713c8e29981869d9b14d404b91d11d9a39aa40cc0970a6a474473588191d9b016c7664819812e14d476691d11cd640d40168f2310323dfc7f982a101e540d68e88e6b206a0fd42c8916f24dd40f638d85c0a07701cc90d50398ace00bc3e687cb21664134435816921760ce40e5880e9033474473590351032407c1fa859124cd3f1e017911b2511206604b845b0a69203e2c980592176483c13d83570446203c40c4f978b26159c33b85bc9ea314643c44ecd88b6407a753c141024114f62469184812f3fcc29e91d11cd63b3402a8097202600c403f82eb10fe1f2c82690391f2e3a9c8d2920f1f8e0adc7a890350aca16fc38d903b071a0c0a81dcff30a7a47447358ecd00aa025c809803100fe1f348599249051a0a849124f51a0723e5c8e88e6b1d9a015429e8097202600c403f87cb209a3a9c8d2925f1f8d3a9e7f9853d23a239ac7668055012e) (ReplayFast.packedGroup 6 0x4c9446e932ca667100c6a2533188120ff45f380431a794c9665f9325007e4cb60928c8ca64b4c9465f53278b1e1c842df5325824e2f9a991c043007e34f414e8c8ca62b15942b38d3d009e33828a6c17703fd237609980f08ab304cc09a85592299232681f884710b610c41fc8474824313c409984df026a4c540908027073e35142238c21073e34f421888dc824330840ac8ce100660c5c19481ff0aae056c98a88290aea23241f085dd0c5a43e498f84111a822f9c02d81210f9601fa464c159062e0ca40ff85570aea232431691df21f14c760688462a63710448ef412182b63434033859d026604c487d920323320e6465f8d590922048416c8d388a9f04cc09a854ea633152c3185315a62a34f4610808317ce351498683ff005204c40258ce124b2212c3e9807f024e016469c8cbf258634328dfc7c30a7d23263448d5c9053232441491bf1a7a4c560268c8d008604a45f351bf905230846a688c9237e07ac670804100962f9c986c129191946fe26f84f1074e11344148c211a9a10d418b8329040a268a8a9c4e708bd20a641483170652081446491531b1e46fc5ff8041261a137c278844d1872370c21889a2a37f20a446491531b1e30e401491bf1baa100498a93231b56116c6f3866d0b1a435c6e15315905223248a98d8f005230e48df8dd5080231bc94587cd210640fc6e151bf9b1e46fc67c9313836235c28dfce6b0fea21248df92591b8546fe1fd8dc2a2a7010c5ff804d025232aa414c8c9062e0ca41028829237e021426f804309e211348a9804303d24c7455a84c1158146fe4648829237e454a988c08b013146fe0f483170652081427884df08962fdc21989a2a2a700a45ea8043008230a49868c1922a630d40dd8c24a2a721ac3fa8849238a30c248fd1bf21f920a648f9153185a01f49878828a2a7247c464915307de30c28a9c02900b601fc3e6908321664c4460c856d22a54c460148133026a42e4614856b263a43f28a9d30d21ee30628a2c05b0ce615841fa85912289247e03e882922a6247c2198da3261f116c06f491f89e2137c22583170652081448f524b880e116c6d3515389e2137c225915303d2232418b8329040a268c02d8433263a36fc027867324f6000a8a9c8291192454c2b692390fe61f5c0f48029249602640048ff300fa037c22d930b87e610146d1524b8ada00a4219931d24960f842058ff300b6368a925c42d0fb1454e41481e9062e0ca410284f10266137c09a9153217206c422689a3086a35828a9c1e9062e0ca4102924b09e2137c22580030cea2b143418d08a21f43f4662d11900fd20a6194831f105202fc11d4951998a3584494c2d522b92446641890d826604c40918ce51972221e16a81169053232418b8329040a20a4986890d0cd224448878bdf110e24a466e488790522444887895117be0c5c194820511922434334930d0052454c8508887034a3392443c02917be071c67a82d51972015c443807f0802048c674804d1905221e2b086690bca1f344438607249710cc00151538b1616c42d28ced19ea016c2b083f52289443e4a88317065208144648829121a179498686690ada059c3f988890c0e10cc40b824b042634749868317065208144d58695034a35a24a8c911062e0ca410288c910522434986802918322f542b690f70fde41344a88c1d12df01648ba49518cd230642b6802921ee42cc43d8951186a069461249518b1a10242de491181062322486d30d121a010c0268c03025232b2486cc3d09e2137c226890d1b2520a618b8329040a13c409984df026a42e422688291b26244461e491f83d2268a414c4df09e204d409990b9089a232418b8329040a19a40208135026642e441481e912222fbc48f8d151253084c2cb80590496443c0c3491f826a04cc85c81991ac124460f4890d886a268a414c6690bca01045ea882926163072414c2130b2e0164414818691930c5c194820509e204cc18f84df026a25bc486815902c242e44a88027089a0e8448888c903d24c4461e8c29185a307498782370cd2084c61a8929036617745ea83e9123d23261d08329063e30e46f38d8f1b56454c11b8d25042623228a9c595006a066c0ce8bff1baa0fa402d807f0cda47ac85b4911862e0ca4102890d026a04cc26f84f1217211344889315062e0ca410284df09e204d4099890d217211344888159004e25440b0896f063e4c4411b9153262524364b7831706520814099831f026a492c993930d1222243411b815b004e0e7c98e839f262b30e498d8d8e921b4c344888133026a240c98991531bce33e410980331a4a056c013890d262a37528a9c903122213c409984e7026a10cc6e3845d04260e848a98d1ca627240c0998135187230f41098c1d02b6009c1cf931ca61b4c4c9868c38a62707940f48cf898e731cc10a82111a5131ce27884e709be13b462a821318e5492e18b8329040a13c426f8d4d249630824b7c3170652081427884df12de353461089512497112c67081eb122210cc6a2495198423534278813309be04d40ac90b9004e113469e83a1086a15ac01a8d412496254487e808710962f9c3e99318a4970f9c1f48d4903662f9a4b7c317065208142788133063e137c09a9313249625bc11a932502b242e4013844d07424cb460e8c13185230b402f8f6f07ce0fa461a81b317a9)) (q (ReplayFast.packedGroup 6 0x1f563e690b30fa924460f28ce49117144c9124813826a04cc1d085e302b6009c0908329062e42e4205804d03fe18fc40981a5184a26840f28910902b02fc85048138bc618fc09a81330742056c013804d080a04a4651463f834a2faa2f1c121026604d42f18bd517ee2f8c31f930f1806084c2cb866f15d642e45ef803303ca092c40a88132166222c87790f695d72fdc1fb8bee8c7f4c3c2f18be317ee2f548e58121065204cc18b831f026a08dc60182130cde18fc85c840b03fe2f7c0f28a948c7f2fdc5ea84f109be111c5f7843115d6177457a45e38242472c1d084f109be178c60e80590c7e35e422390f100fe1f2c8269175212e30f26bcc63f0bc6307402c8121026604d485c930f1be630f4446c07f223e45d231fc5e3080a30c22f1d1bb0bc6101468e45e3a3760e848e585e3261e20a42ba863f080a371a31fc059062e0ca409a8133217207fc1f08121063e04c431a82130b2e45d411b87fd10b618fc3378e8106f2053c2938d7908ed18fe09a81332172000c0f289988bc7048441484f109be111c84b91ed264a016410991750ff61ff485988170bc618fc1fd8e6b000518fe6c38ce90cde49922f1c05922ea1ff44468597042604cc09a8159004e178c34481b11ad20fec6cf45e38aea05b431685e30c7e19bc1ff8d86a64b34741fd8d14a3db371c1fd8d92a12f20a42ba832902660c5c09a9096a37704848e588290aea0e84278832902660c5c26f813523da111c8dd90978bd219f431681ff02b2425a90dc6bf0d5a1cac3b451bb80560e84099813524360564013804b264a016403f87cd0f96420c82691751b8e364c656843123754c9690d813502660e840ac802700964a360948c86a43700ac90d8d1d1a2a337493dce6b20fe496290dc02b00b201fc3e687cb216641348ba8cfd1cd6364a8f6c121239620a41948133062e04d485c840b03fe4c3c8f68059243547b609a8133217247b490dcd1d1a52337433781e515721a2469a51ed805601fc3e5904d026a04cc85c917519fa07944d051cb8012048461a8bfb1b7e34848e5930f1bb1472e02c802b026604d4337821322ea1ff4400881705d6092c03f81e507f633d485c8d8a999b24a466650f1805600c46144099a1e202626fdc7370e6a1da26f9c02f005630626e5c3ff07e6360a6bcc42d077935666ac8401080e361a6accbf707f22fba004c0090812100c5fb4cd79b06221c6744cb9a642360a63bc5530c61312694090b6910f016c93d484189e2139c22e441980ce2212004c12110520ca40998317026a10640048bd517de15fc85c81ff17be4a2494690b3180621ec2f488410e46301c60787610cfe18aa420d3250b8100260908841001230a444385c10cee361a443c02b10f621fc85982eb251201fc67480591ac2066468a4009824220a41948133062e04d485c81ff001230642b3802f110e21ec8598169051a049c0948c17182a258e026913e910f170433b8c30801315fc0048135026642e444382eb10fe170433b8002910f00ac099813100fe049c02c8ce51972221c66e4009805607949448fc7251a1fcc3fa90b30012016c3eb82eb10f602642e0842d0cc619dc31691cb0bd236ba420c121105204cc09a87230e42258c85c8c49108231046bc8d011f8e4a3402c80551be634b463b82d7243531266228d051f8e4a3402d80551bee36dc22d8c78908304d409990b9073e21046248d091f8e4a3402c8d5892c7365c6cf88411b351066090882908321c8c3908963180e303c4208c0a92c720a409084190e421c8c38d80311b96335c421908321f621ec8fe8963216e19dc70291cb1bf612e49914dfb9bf636ca702c05900fd258e09088290832372c66b908310f647f439087230b22258a6fdc4e709da36bc6db8dbb1a321df4350889c92c720a46fd930f12c5372e01887210e4615943e682eb210621fc90891fd095e37ec99685910b26258c1d08dcb0cfe38146ac8e009b9700c42b28963074243f42168dcb23da40fc620532d85d621fc8fe8dfb0f9643ec85b93230cc619dc99689629bf737dc6fd88411be54cb62d485e907420bac43f91fd0f9641343e690830aca372c4388059030e082c22d866118fa1df463c532380b60e6220cd3230f9a0bac841887f0b8210648755323a65a159466b908310f617048fe90eb264e455c33b85931ad2472c6168daf1b6e346494582d72076318a8e5cc311b8e4a2c22d8c6699af00c41d3829d22e2335c612903f1ad1335e03f8cd700b234b48e58c8699af01fc02d8127026604d40ad819919ae327c028932299af04c496180f3054a335a996cbd517d64cb42c5858f0b26302c5f182d7214206641058bdf03ca4a2488b87f510921062996c0350aca04cc2df88a110f62f7484190b322e239ac6038bdf054a012c07b53258cee2fda991c3a1004d10662c985910b1e16342b285b50cc619dc20c8bf71b9700c48d790fd085a372c8f6c57d1ab237dc8f68e049ab315f435088411bf634d465fc5e92241258e6db8dbb108236ca20cc3a10832258c5f98db71b7646bc3928db28243048469c4419873e0e8420c4121824235240998131197e046408b82b705aa0b646868d59264a4cc498a87211ee24c9c02c887b17ce420c991532589da139c25183a11ab21c8409981352666009c0ac8ce10ace3dc402c805f17ce034462c4cbf997e) (q (ReplayFast.packedGroup 6 0x2ac6f3810519a200ac94587cd0f960bac841800f10fe08446a6818122b237540db8d708303082c01584f109be025422582b703020afc6b88097036e375481f8d8f110633e46c185670cc616fc6f7871b23050416692802b00aa101494587cd0f96420c87d87811b5614ec826920f056e041229dc5330b26166c6ea8ded0786102c86f8d8e820b1f2c87d813302621e046d58079022d02ae10e85971ed9003e0a991d9209a061c0c180ab0a7604140074d83880e164c93a4d798a2604fa669c06901a620a263ec3ef2495170e2e190fc989315842de4c299ab231246c34c199a8a371c8ba8d1c9827049c6694c0fa0920dfa404c80910752f7e1f6909097ab144c815904521c5248e1f79256911f002444780b917b1240e109919d22e9223e05480de902704cc0168df3248630522a7c03b0ae6248c73545478a8e1524013412180be45a2004c0090a9e04840d18d68824300242a7815b183204840998135111e069c0cd88131206362c67a8da7086200d40f2857321ee0f8c491d07f21f9240e27884e709be13b433b8903124640fc86b884b0b221f0c94490e49247360c67485912512159c91a490387da0fe46c1488f8012153c0d18c2490270e8460947d7a5124a143f9454f97aa204c18b832917be07fc4818009024220a418f8235181e248c6398c291a2200cc0f28d7925121fcc3fa87d71092153c81f932e8a9f15fc0218087078210b49888c630086153c60c857f081a2424447867f18f935e663582111a41223e2f4862b0cc2245433b824708de223c6f14d1199ba08446294c2989e2139c2ba91e521f212ac22f4923863e0ca411a88c70012248c60cc133026a0e7c02180269247240c409800909e204cc26f8135088e248c609c083004d303e1948813062e2f7c0ff89030012048441484f10266139c26f8135185a307460983a108c630640138043088e30a460791e5089e30d260cc82909ce13c40048903063e0ca411a8813185a2f7c0908c1d18260844231831703fe1524043891d0956303e27884df088e30a48f283f91869301e27883c722a52f7e00484f10266139c09a81590082009c1d0845f17ab03440044923874200240908c2d1b0610c406883a11a320ca418f823518c608444914903801204cc09a88131b460e8448181590082009a481cd1d186200240908329062e0c7c0ff800303ca034411a8c670422020c4814813878e002427884e701a2117a2f1c3c7108100265ea8bf70bc6368c02d8c07024230c40048d7917be46d468e819d1026000a5efc5e317aa4c2c5fb4bd59052048400485e31af213c41948133062e139c09a8bdf085a2f54603845d23ca07fc85c8dcb033a303c2188d83236a3452607cc2d236a3072603c133026a37cc85c90f097ab2f7c21681210012178c6bc882909e20ca4099831709ce04d45ea843117de42e40ff909697bf20a409080090bc635e42ba84f10266137c09a8c1917aa2fcc6888bdf2172111c5f7803507c621042f4867d0c52303c3b08c070ade43f442190fb0f0206745f14db3817e037a688c317065205840ff8c19024220a400485e31af204cc6888bdd1082479489190f89a23178c27884e708ba0c5c194816103fe2f5409081e5105200242f18d790aea04cc09a85e90cfa167c8f2862b21f246cc1cf8ce5076e009c489848b181e1d846034ce5862e137c2f08dfb037930662f1930b024200242f18d7919ca30b402d8133026a344460c90b921e230a46bfc07f0f9a420c8d690fc9a23016c414857502420ca418b8161005e07fc03f87cd0f961f3c84190fb10b6496c61491bb187a17a433e91e50c5646cc3c08c1c99cb048400485e31af220a42788329062e137c0158d1102c22bd40ff8ce5088e360c8f292571b2533966728d11062e0ca40b081ff13460e7c18b832902c207fc09088290012178c6bc8575026604d4877802702b6155c48485dd0c5635fc0158d191b7601643b08ff30ae236ca877c317065205840ff83b7134135fe015805b1025344609080090bc635e441484f106520c5c27384df09da34440ff90e500b600ac2ba925700fe33f43e585e90cfa479487d91ca9a23048400485e31af234440d88d649a2300ac02d910b024200242f18d79033a06c43c08d1099cb048441480090bc635e40f28d7f0f9643ec8778ce4a37719bc23a4ce589e2139c26f84ed21ca33940d291baa39718ac87c91b323771e0466e51b3873e167c099831709be0c94276813502b6448401383b724361782877c1df09e204cc27384df026a42e42239097a3ca11726bfc1210012178c6bc928300b6016468c81a51ac935e661a8bfb1b7e369c6bc83ef09e204cc26f81351afe33d485c8447082e280a1d6d119075935fe02d83ef0056204a6bcc05b07de00ac09981350862362c85c8cf5102746b47f945e38012178c4098bfb1af204d409983a102b6009c0268129194d35e6090800910262fec2f18d8b026a04cc1d0815b004e00a461a8dbf15ea33d40cc8d6c95eb0fec93d4813826a04cc1d085e302b6009c4148329062e0c942768575102617a433e9121033a07fc316862b21f20edc8d988ad0de21afc35648138bc60694409491187fe10146c348139052204c3448d7e902730946b484f109be204c22385e31ac210c409089110cde35d2488c12106520c5c0ce81ff12222b12575c1ff0a85) (ReplayFast.packedGroup 6 0x3076099813500a60164013815919b9305e20c8841182615541d08cd1182e0364221842d0f9a0bac841887f182a43cc7cb8d14982715541d08cd11082106409a80a703be304c43587f505d6305e03f805900aa033462a4c1381b204d405381fd03be0e846688ce119ba19dc02c8593120601fc67e87cb05d6413443f8871216e304a420c5550742106403e80d9005200c4017802d19a2482c4204c1388b6204a420cce9193616040fe817d054207122aac41901b221042f48555182600a4018802f005a307433b8c170886335c64d858103fa05f41508d60982f04d460b4c1d81b204d44408c17814e07f48cb8ce89827304c9908da29827304c60b87cd00fe016c02a80cd18c5305e06c84f109ce137c2768135210642cc60b8cb921e610b405381df03fa21ac99090e4982f482c06c4c1381b217a404f80a1008e0114024813118261f3403f805b00b2015c68c8cc712523592609c0d92166304c64d8cd719d2198c2b381690c5a0a442be8d96982742cc841856524224c8464f8ced10a303b40b4455581b204d46a0805b0b22214403f87cd05d6420c859887f182630540538049008a4c5469e8c8d0b7a455c29e86630e3635547b18554982b10b42218d4521e634f2609c0d903be07f44358ce090a304d4428488d83be029a440c4431b0d204e09a8c5f1026314a428c029006200bc69e8ce11027110c0fe80a6893300a488644198012332c69280731026353420c8c1d1a32495c6944419801234940398813199635344288071111a43c4015802d184230b424c8c3d182a10642b18c2511023102446c5930012014c03f87cb209a42ec4468213221a3502446c00900e2304a428c00900a6352461a8d211bb200ac4464813801234940398ccb182e204c6d38c351a4200ac8da48139996349460b800900a60044428880105d6204c03f4851999634946b88c17188a03642f4800900e201cc029801d003e0c5c26f8c7d0b2244341e690f1005621442bf8c211862126442d86770b4e363c07c920d08e931f66658d25188a0364004807100e63464663916b1b6e169c6c78dba988b02dc0044c1798fa36fc1fa8da2893330d460b8c1d188a0fd424c4d71801200446b888138056204c6124d718012332c692807301b219fc6dd8dc31ae246d46904de39baa363c07c4dd589ce0c7c19284ed0d5a1d843c44dc38b220fd48864dab8aca43f26c7c5e90efa19fc3304d4d9a9a0fd46b8c3ef1b7d35366d384071b45349666591f699f3348469491fd1a29332e03e8009195701d406f40f598ce332c6188d1d195600ac045821101e932ae03f928b102531be84a875c98730bcc08d4bff8ec22f361c787b68b331c2c1764547826604d42a34555862e137c2a1862d0afa1da20fbc133026a15542ab802680d301a48fb410581ae002207ac00f0f9503666e180d901ea035c61c40d99ae216645ff80d9080e353206cc0d9073e03d461c8049195633446928bff0b320414637805503ee33e40178bcd025a01fc10d8d4d836e37522cccbff080a35c407a8c3901b2012419481f719f235340828c6f00aa00bc1cf831f00fe1f2c82685991b5633446928235219208446ea840b13713346099813502b601ec013459983ee33e40178d4d020a31bc02a807f0f9643ec7b7910d1eae0f2c69285991bce12446f68def05ae4652655c10523ed03660fb8cf91b1e15cc01d84df09e211140828c6f01ea30e409a80d917fe0fec02a807f10521f340ef9083014e01149488caa81b30ca418b8135007a036410080a6905315cc01d853ba23643da0fbc0f5187204cc09a8159008e14ec692882903ee42e40138d8f074236ac66880cb17fe334e01891b499a303d461c8135008e13c409981f702b24c2401341f783ee13c4273845f00d22ffc29d8d2503ee36ac414925300a601fc0169189195507de414853b1a4a03d461c804709e2137c09a807518de33446c78445014e07dc6a6844f1bf5334603a806f17fe014c63788290a76349407a8c39008e4c4c6ea8d710352353410888710cee1ff4400881705d6092c03f81df005a39dc1508caa905320a42028bfe905320a40378dab07da06cc6ea482981ea30e40238159026604d485c80270742363c1f18daa8a7713c4273882900e614ea414c0f51872011c0ac84f10266139c09a80270742117c082c0f5019a30e207ac095020a31bc6f180f519a234940398197105103d66f18cd317fe13c426f809508960f841fd80f51b1d33466f18cd11bf74c4c6ea4cd199a62ffc015805900fe1f2c87d904d0f9a420c6f1810518de04cc09a8593207e483c6c790b900ea01c46d5917d19a1378e6698bff005604145e6812d19f2378c6ea84070ace37ec692805924fa01fc7e390389bf70414637809500e63db26f1c10518de02546f18d25034201cc0044de399f2378c6c78dfb09e2137c04a844b07c21f626fdccd317fe01642bc802b020a31bc27884df012a112c03f87cb21f637ec1e080111edb03544144dfb88161e046d54de399a62ffc01583fb15ea49646a6884b03421f4c7028d2499a70414637809519a506061fc90d6820b13c404a810517fe139c054845f00de03744144105815213c404a84e7020a0604004853b80f6117a0c0cd71033e041604a81812516447c082418189e2137c22583e1080e0fec6ea87d91b1d041604580551a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x34540178cc524b503d64818cdd1052345200fcccb025a0934446800901ea178c029801d003e03640478575185a00ac03f87cb209a47dc0398d1922ea36bc2f4867d0b3e18a424c855c81eb014c00f8da319a201e403a80f51ad1178e216800900fa178c655800900a62234126808f01b230b4440802b00fe1f3c42d89288bc743e4216800900a62234126808f01b2102c616802b00fe1f2c3e7904d10b624a42cf91f700e601c468c8cc71b76178c8d58db6925346ec6d7488d811e223401589291be606c4612488d911a24a61e38850921b007c8934499893217a418b84df1baa1df407c488d80120f1c8fb807100e6016c03f87cb21f6016c8da83cb092a32ea440c01d003e15d42f4867d0b3e15742f0849909db139c18f832509da1bbc3c492610d59126627884e709321982438d0fd20fe43da428c4f109ce2106066845e8bc713c42738d8f0933031c22f424d825a093220cc42d1119093646e930c825b00440048049025a34f412683fb1a890936096808f049a069469c424d825a09346a08011001200a404780d91a1a005c6a89251019a316200bc5a300220024194831f002e116c11a424d8022002409680d9011e016c69c81a51a1a178c2cf801704161c5a096c029011e04b420c8499049a06946b2924d1ae9204e06680088933036404784190b4a139c27880110012005c119812d08bd106620c812d0022002406c808f06520c7c24c859f002e1fde05f82348933004400480491a2a34641f48029249a34a220cc011001201240968dcb02fe011c06c808f0aea01f424c84150bd219f42cf8ce508311c5e2ce8f68893300a402c807f0f96413487d91750f0236ba126c011001201246e5412d80220024047824d00b2168c0238045009200a406c8911025a1264641807f10521f343e581df2106413492d9175085a479465644998092244402c802900fe1f343e59083209a45d4948804701b214cc2b9818719fa082c00bc015002e15d418b84df0bd219f42ae86611bc6106631480a50c550936094824c853b1a248dc424d811e0044004824d008a069464a424d80220024022928c84370334231412d8252326a047c07d01b2106404783e1231e3564047841901b20f848c78d8b07f636fa047c08f049a348414e8da7025a167424c412d811e09346908059083204b46c5803100fa036410d807f19ea1f342c081fd02fa420c0e282a10546329c29e8ddc853b023c1268d2100b210646a4812d1b1600c406c8135053a004403a821b18d601fc67a87cd0f9607f4841904d014e46942169130853b0e840478419026604d414e8cf50aab05640238026853b1064126808f1a4201640968d8b006201fc3e690b3210615cc10d921102d201140768ca6849b023c20c8131049a0e84668829d1ada015c666429d811e10640968d8b049a0e84668804719ea15cc0228ca700f600c403f87cd210642cc4289210849b04b46c5803101b204d46d3805b049a33d40fe8047014e10b46bf424d80b604b46c5821b008a329c2b9805b006201fc3e690832461086e0968d8b0ae600c409a807f10521f340ef908324e6029a096c0d9012b15fc0249208811f106403e80d9026a02540968029006200bc44080a703fa023a096c0950aaa1064096821b10260e8466880491b0d086e20c8555025a0e8410d8cd10092011438b421b8aaa0254096829d026604d410d90b90006371c6a28d1d0ace093210dc21b1a790a76029807b00ea35143fb8d1c825b04b404a8555053a204e68e80591a8a116c3fbcc67265621c214ec12d074e025410d8d44849b0164442421b80fa371c2c6866d1a3a0164614412d883215541d08cd1008a025465185550832159404a812d0f9a420c859921100f60e8466880470aca2142096c3a119a201140238565121a01fc096845b1b8e47f46a2412d80aa319a04ac555083221044098011009201140238095025a19dc10d845b0e2e159448691fd216e170467e8cad0b1e1c6c6fb8d7505ae44e4105829d108e212c40b87c3049a05a41bc87f6921b0044098887b10fe420c85982eb242201fc02b8851190224a464a485190a2243238bc1311936048c4a8421b8cee012402380450742036438b8ce91936317c2b3805500fe1f3417590b310fe05a42de82910b1e16346cb8d9b0436364a38bc677008e011438b81311096420c3e9887b00fe42dc02a80570b1e314463c82e122b91c5e2b2867724221c5c43d84c30b811c5e2b2921121661c5c43f82eb00fe01546298851189d1c5e85985652422036485b85c10b1e1c6c5e48c83196605a414686b9196215f438b4bc9a16e163c8fe90b30aca48441d080d90a7a214467e8d051a02086e2f486a10afa4482096c4191082204c0248047008a338469e9315191a033462c805500fe1f3484190b310a2484204ac41910260114420809500fe016494640958832204c0238045009200544208555012a0bac43f8c1304360164096421b85d621fc3e69083074203646868d1519f2321c33b85e90b5214f485b8d2d0b1e15f469886a10ab904b62b387cd216605a4435833905d621fc3e5904d025a3e5c6c190bb179219ac0e5821b101d304e6748ce119ba159433b85930b79204e42085550742106406c8133026a3344609842d0886305c60e807f0f9a1f2c841904d182a43cc6748d1502b221c401380751025) (ReplayFast.packedGroup 6 0xaba6c3c323046d34561a98d15180d360e1a98c0f180d123624690cc9aff17a41004d75868a0c8c14d81fe9ae30e942794d6d832a21dc03988709ad340ec43b8077028d35962908788968f0c8c18a82ac94df2d1c07f8a6e9ac313fc3ae4d5985061ab2561c601158535562808a169aa31bdc85f4d4d885217c267cc281004d1c263848cf89a9313a422e4d45809210726a0c353069e29ba698c3511a6134f60bf82c69a7349ac1634d3582d60702698c34f15b934b6141832e8e2b15142a087149a531bf41594d2591121fca690c07710ed34760bc82029a33303c8714d15a0920dea688c04907893436010811c9a0b05dc1014d018a4a0dd43c64cfd8cb6157267cc7030ab933d637c83c899db0d3c8314ce98f8e0dfa672c353027d338632782570d2533761b6832e99af075c2f84cd1820e144409e4ccd8bfe4b1a665c1d32085331e2ae86f303260b9237ec323040d1bce37986fd0ab9331632186490ab932ee0b581c69973146c2314cb383a60802325c3d309511916322864b0ab932c63a490d09817145c60542c987ce0b222dcc4090b7103661f680d88157017c0554bff8d1a2ffa624c593189132b619b9306909f0fb44274cab8b2248fa653c35f253d30b62118c2c8aab16342aa424d8ac6093207ac57101e92bd60178af4994709bc9224c9f868a498a64dc05924d932560199258991b00ec91442cd81ce0b323a5c05f2349179e3a585e690c31d2c430427d82ae09f20c6c2510319313e2898c4e98830d6c6204c878a2e473a641c517182d2f8e1a38be2925314844944c818a06468a63ec03b24b531e627f92a498e70ffc8d7453d807214f2635c06b2295319e83090f49863148c61848518b022142631c5830bc5317e1d08cd08f5b0d0c3d64411882245da456c07b115931660278e7698ab0d8482388b30a26313c09e86d901f6129a0c6c3730cb606348394c5389f211b42954c518a2622a4458904711661f1c09f92cd042a4302627c3610eed31160c5914e9883143c81a4c3d8a1e0d5437092d9060930d628c836f0f1130c61b880c9028d30b6896844697b30a045ec4c298f3e200a612c52106ea02f43c692b710e130863df8898983b1e5c1044c19822645ea60bc5030a61305645987790eea134415c814498270c7418882670401302e23184db0a61301e28880ff0279300e12390fe97e714343a4852b21a2219c31a904721b202a409f46278846141c313844a912f0d6c44b4bef86d63b325f5c52506ea1e225f3d0db0a552f8e363876697bb19341044bd9846e08ec046924897930d148c2926292a30cdc88a49298cb21bd43c24925809a4a62488c6530ab923763e4813e911f0dcc3278786911b1bd48bf488186ea149410487890c8e45fa438c3752225214602381fd02f910ee21d843f09e51f3e2be8cbe8593164401885650592455c26184b9225e4842164c03110f621e484190fb242212c499142c785920c241634717808a0ebc8f4463f80b242ea2dcc565235e1c8c2dc463da166434a2f1c04d078915562b0863c89db15e4255444f826604d42aa424d8b1e1c742df40f5852205a206cc067109d01a68bc8186803f38b40c3401781b213c4194813309ce0c7c09a801f00d2223c5f380f517b22fdc22784ed17e60e848e38bef07ee178c5f182350422005c31f891d049a009a31fc01f00d213b45f9844f111e03648e3831f01ea0ca42f1823517ce2f645f18211002e23745f783a1026604d45ee8489124a0f5c013401789e2139c00b84628bc7007c034863f089d13b607a8c06889f01a400f8bf701ea2f645f3888f01b22fec33b8403089e2fcc20d80610b22463c1e6919317dd113e00f806917ee2fec2018be70cee03d45ec888f01b204d41d084ed19a22f8c108844f21922fbc3fe8443102e029c2acc1df049513b65fb8bfb08062f9c33b888f002201240228bef083a2f742278beb09122f8c5bc90cd0b1e16346058c030ca20b5c89c40f5803e01a407a429d8ae60a72096c573007604b2034c06900de041224cc0a30c5101a6034801f10a2223a034c069020910660338716853b00ec438412d8a7a0a4491940f5819a223a047c03b0ae643da00fc01f261604b404780d909e20ca4273831f0742334407a800900ea08d4126c4ed08c503d600f83e101b2463c488401f81ea214400f40f5803e03341d0812d19a203d402c805518a903d618f83a1025a33441948235049a04d4099829d004e05640fb8559003e023c06c91c701ea19f420c8c5f1a2a33a4108802f123a01fc1e985df0f96367c8269191234a166c6cd441982b2023c06c91c7074204b4668824d006201fc3e687cb2106413420c8499085a496c87e8d111e45126609683a119a2023c06c91c702b21064018807f0f9641342d1824d0aea01f409a80a70c52077c672882907a634440c381830bbe166c15b87151a09106609a8cdd09321064414429d803e023c06c91c7074204b4668824d06520c7c09a805300ea08d42768c7301ea07f40d880a7085a3584018807f0f9a1f2c841904d21fa178c299829d030e34d22f1c03121fa14cc2b781871a5913b600e85a3074215d42f4867d0cc215741eb84ed0bc103d62f180f51b0e3064018932a8bc704d467e8d93005e20a403f81df0f9a029c841925c81eb04d433780f503be029c216849922ea48f43fe449999ba)) (q (ReplayFast.packedGroup 6 0x464a6eec36122f52f064558ccc97430dac0c583610a2631146ee82e495fb09ec9908afc973f22ac3ac81ef900e1f0414781ee959f13343ae48af915e17a49844ac395862e84568860317812b0e56785ff15852b3e5cf8ace90733f1c41c82c6858709ec1a78fc710720b0a99bc3490d7e1da299ac349065d43ce2e890f2a03f0d5c80f53338d6a2c8a5d8c6b917614cc6290855d0e1219643c652e186d21e6c97046ab8d5611fc145525786c2495a796c4d71e594cbe128818b06d641ca6f3c3551bcd4cb624086aca60b09ec982530186e20324980532b8ea20a241975325a08e22cc6db53218d7613fc076926e8ee718d43b9531586664c1a914c50f24514c4e1e9841aa623187c34d46b38d661a2a942c15902b606fa186c2f7072909e6186827925094c363d392e0a6171ec497053098a82198289ac10322694c1e1aa837e90631b8c41852d9869e0d545a6528b911a49c628392d8917306fc94581c490630d6c13d812f0a26313c4458831117202a40e4882524e208d2974c36504b24b861808394a5b3188436284829eff0dbc7bf52158a0e1db43b4860f0c424852964c36305ea0e52963c6b9052d4afe2d1855c991f141c30d91a29917322c64787c0a5771e3c84b423f831608fa912c18b17de08e41919224a56f177c0e2529f86d6062c12c82f5253e1fac45e8c4f259a1b6431a92e0a53f0bd412c83610a2635e409e80a901f64a7c5f752ab8f361e226c3c13b01f64ba4622877d1b0d35961b78d64a54b0d644109047058204e40bf80a904694a7e1918c44a5231944979528d8f2e425a945c04125e14a16172817f043d49f63cd8898a26b0d6c3759135188149ee1a9837aa4e7064411a526d850a0cba7fbd0471166372c1918db6861703b451142258c723fda110c22506160882935c57b04054996357873ca0cb419441c837a9b6f0d846db4cd186b23342931c6b71ff1041e0838511058a49ac09e426184c20d941ca525f8aee1b3a92ec047008a0aaa6ddc7911b7533f632a8cfca4b70abc02582aca4b3144c1b0813c9af30d846bc505b9b9620d25bbd05b16ee130c5c2525786fe412481f4b9f8c0a2e7a925c52501924926211865f08c549161e990398a3640e2546c10301fa2a32921c635015208e291fc57d0c55379e6f38778a44b1df4912523d83b24b2291ac15d02b608da8f6c191255601c411c40c7818e47b27accfa11eb207ac7435233a4d60b0290bd2cd06c2144c90b52318b0218aa914c6eb0ef5489611782e4a437143c3bc520d8cae19742ae520b916644343a48359025e411c4598d79057602a40a281c9047548260878109004d481e156804b21d147b611c92fd0322009a15dc35b0a26313c15d813c9a5b1d4469651e99472279c3718a3ca3b30dd4292878d239721c425084609bdf141c3b6860f1bdd471e2ee8698a37311fc2794385870a46ce19a8380a35f118c230842924bd0b9e1b682e69adb1abc6b64dcb8a260d8482388b31b9546b61b792bea3570aac2c282aea34b1b64256519d86da0b92898c0790239190e21184630c8644c266ec27f19b9465e43d85ba861f1fac1875195867a44523f1c7e90fc604aa8c9c1bf038e01b4850518581ca03c28bfc5070c361dba8bec02101e145ee93388bd0fd6301a6d1c35f1016368a8bcc071022d45de2d290a0a2d3147c0a3467b8bb21d0a111c35f0c72088a2dbc5b70cf5456629191cea2a716b4388514f8f2a446c960513986d21e7c1ca40c586d20312898c4630c9215743058583088944be3238786818b1e7c06250f18b3e43c2896c1d304a2080288dc653223537be3a68beb041214942d38dee9ed30d5c7b4512781f630c288fc5ab0cc1446e32c86ca9bbb1b6407d8ddca22713fc3ab510d8c6a4b32885c3d508c143f623e86f10d8235626a6c60d1a9a15726ecc3610a26376496650ab86c242aa87cc27f05c538860928e20a1eb1a0c23050f38b8e1572878c5a10f1943be1e990e58a36117286fc32303fd352628d8d48a1b703c415550d98b421c42488c521125224443b550d78a220d8462081071bb10a6e14d832ea1a718d496690d1917a1fac81f50ab83a608d483980a90c6a42ac6bc50cd82f22f2285fc3e10b7d42ee0e381bf00da44e2855d0452599425e37c8beaa12b143c653509184ae074c7b7507f86e241527b7c3711edd0b9e37f811305cd418607e82c4a0b713242608baea07f144c87150399eee129281ac3750f2e0312663c27f1b4e41643a88cc69f8f0d3c1bf4d698a4a0dd46b44f9785020384155475b866e1d6a7bfc70b0f193dbe32890989edb0cd44d44f698dc64aea663c27f20b20dac3a98cc69ec7146c4564f238c6a1dea766c5d9083539de30f82029103082432088809c5b0f5420a4dfb83b635326a4cd49094937de21486530be137ce1e984149bdf416c07c4d6d82c20ab26b4cd6d1ad23402062c64d018937b630d876c9bcf33a445f4de387a611825ecc31b06462f626eecc4f1bb3411409e4dcb989e3dfc09e4dc78a46194406491ce9b87057c67c4dbb8c9e08226dbd2cd215635e26d7c75303ae0cba6d3c34502f21b241564da3982a087a6b2c6f91ac9367e30081cb03dd366e36482b0818b14843b540b1818a02c267ac5db04d205ac0df4c2199ea30826cbc8ab0eb9031e06392069b2704cc14090549b1f1b341564d8b8d9a) (ReplayFast.packedGroup 6 0x3d9c2b8802f1fe63a4c024918f1fd60f047fa867503ce028c55c486d8e5e1cac929886d10aa1e02436c59d00b646dc91c8ec110da3ea492081ad1ecd48e603891b7028204a47718f07056e42727edc1291e0d15be395872f1fb61c9c7fc856f1c9631cc42587d300624eec03f805b00ae3f7c79f85df07852e560938f3e8adf1cac397856f01ba3ea22b7d3bb0e5e1c9c3958ff91fb615bc5ca8feb01ae3a4c21883ab10961f0c91c51258b3a449291cc1b324723d9a9ddc72f0e564eec7ed53bd9fba0f947e953bb87ee3faa71dce3907ca38ea5cacfdb090e3fe2564cac90c0a2e52270c4e10a613c0e78181291c914ee6051826b04054ede1a1876698cf0ccc124860118cd44d613d9134a36709248d953b586aa14ac674cce910dd2f66141920d17b14a4e19b82490c024a4c8d953b38f4e4b429cbc6c727252a363c78a8ca65b0d0c3d58deca47b0ccc1bf4dfb8f2a0ec26aad39708c133d617f8cf48593016c1644bff8e662ffa5efc06117bd1aa61a486a881eb13ec6aa4037806e03d2061c0c324790a26144932c8caf195c6fd43178652005c2f98317040930560178002909b019c4264bf386c22fca02ec35b1829003e02e800ea5eb144c97a4c6f89f631ba9d8c4c5275f12fc50253ad898a2d3e25f8b4ea65704cc99550cd8aee4332628c35118a145f68be80a6a7570d541a8834f15c14ea629180bd239d4df61d0815b26f9450606691a287470e8c8a04d97866e365a00cc0190022029a9d3c4e508bd4e961a98c06a74701dc8a553a1915a11829cfc4e509de118a9cec51b09494e6e03c83de8fcb1f9429553998b6215726cdc8831b360f129cbccb907bd4e5636493949a5334a41df539582f216226a6c55d03ae35329c9c3470edd4e46215845ea71f0c6c18882aca71b142c1aa90dca70f05649c3538b86aa32c29c4c4e509de117266ec13119b902960528d2908914e1e0ae820089ef13e427b8b56a70b4a1c224538397d24e060938cc0a6ff17cc00b537d8b62182a74fc1e703ca3a7a9bdd35f0d292f9e2858be691470bfc17d87b88597228c1655379a09246ca9bbc4bf14554dd61aa9062975712fc25a8baa977f12fc5df537389f213dc5094d29809e34a29b8c3470d961dba6b8c2811ae131de2a28c769ae30c9c1418d70832b0654251536f82b2056c0e1536186360aca3e4c15926c104ee28687c902754db61e080150ab94dae92e80a6a6d3028401353198a824c629b3c0250ab94d762638a0c9a2319342908d1126ba473a9adc4fb09ee28a2688cd110c9a30949ad4d118c9a4d7413a80870bba037c34a8d1108394d962ae9363804a045a9b0c15b03794d7e2bf83bc9a2315fc688535d817a4d6e293879f029d4d2621a8ab4a67b0cd419b89ae8fcb1f9409e51a98e9e09fc8d44d29868a01240268d28a667009400a80f0a52f0f7c2a683a4a517131c25f84c516f54856038807321f147a6209857f0c612d6627d84f916b146ae82390e299f341a467c832ea1a3414c18250978a9a15043664d8f82b2057c6c75063866e4a5a544c4c7097e2a226c7c55b0a92363a750c33506fd25464a8833720c538de455875e9b6f131c25f8b5c973313ec27c84f71731343615786a11a192ea625a84c7097e2ea26c5ce3702523bc2686d1ab1b152d2e00c8d0c95fb22cc82381d304aa0dac6db4add86ba04bc57e45b788d616da145c37505152a364948521151a183c86a4adb9d42329a548c35506a62a42546d21525160c443c4477b8262425c0a342b582fe42aa112c9d5029209c4112852106d21e2444c8a370ef60ad4537ca390986288a15ac2710db20da4180823d056a4b8453783411e662b6c1228aa9151a29423bdc899146e0bd496483412665089651e822502920c0417a8add0ef52c161ad933d14712b764c790d123d2313a3bdc2f513cd08961389349044a28f41a1839506ca052456e8a36844b28dc4ea8149160a0c4418a8341044a02fc11d8635147a263c96685130ef508961128a3c960b0e541b28add14792bf68238821028a04e410b82c095bb263c289877b194e27023bdc8bd0fd6438c4f34225931e2b741128b4b0ef62c1256ec513152e2aa48688ca6844b18041128afd15b91dee31c8513025e09ec1ad8749048a4cec0e588b70fce1dea9a4c27125920d8c18a834126924d560c587f6a0d741ac3ae5349946e4cce7d489a9101b09144e0477b901a1dec9a4821e95ff09ec99d4adb95b6297456e935515fd2a3613d8107159929be5468a6ea0c30d648304bb18b0a1b3a596d33317622cb2999c6b726654d6617c818b00c62fba9abc5850da9425e073832e85b70dd484b823d0239039e16d80e6a0cb0d3c8324def88b6104a354c6230d8a1d9a145c1310e9e41a46f740e781ce1aa4145535584f6041e1ac8106a6a704bc4c753518afa1b529a7cea118814d3619b8c792697414c87f4225844a22bc7fa52a581fa4a92914c35b24513fde1b58ff68fc70d6c28980fd0fc604f2186c36306194ce630093389f0b08747c2429786660a5a9a4c2bf02794d1e199838096e30cdc3ae481f885e2dc21e7c81f079d4d1623e84f2a6871bc423e84a2a6831bc437d860ca67f083416051038b5a440a99ed03f0dc641863f4882520c12d361ac836116994cee0e583390f814ce635b8758a0c309ec83043cf86760f3a8bdc5410b02))) (q (q (ReplayFast.packedGroup 6 0x4c6c02c8d43109e1f2c6ab484f8ac609346ad85a71aa6213c6a347cb8b0e1d443a6808d85461b52015d31b00b221e487d802b1aa616a40a18d428057326c62d887f05d6016403f802b019a308a016c0590746164c0d681b122ea21746e48677011a0a8c1508df5195e158c01685b3a7aa16f2046c05922ea432463a8587073e164c90782b70ea613bc19684e509ba1d3c0ac85b31bf2440c6d887cb250630fc4288de9189221e487d912502063354038808c8f971f2c17590fb10fe44942e084910e361c4a2d9c05922ea432463a931b0ea21d3436c916b0b66335403a808d187e4a0c175887f049a17046fa871b1761023602c8851011a37a485c8c4901c221fc65782eb23e521761d190c92636164c02c920f035a1d443a685a710ba48149418c4718ca2b641268c7b195221446198ca1188532a63a8874d1b8a37ac650c677207a2ec263dc5870ea61d34151816b1bd6310c221863098cb0e8c0d6805923f62172623c05925060adc63d8dcf188e19dc03f802d196a0a844288097189221e487d91250922040c7538cd890bb4c6c2d385a921921d443a68c651b7236948b5867719922174175887f049a17046da871b15ef0a8c5d8485d80e20164941807f185e00b4046885d19412b663398c488a7b16a46d443a399a614f40d681b103362ff469180590352352c3a8874f1b820e8c56c8ddb08b636a484491b5056e00c4015802d20da363461b8ca91bc2023415f916f199d2b663a6874f0b2e084c8ba866f1d021ff41bc885b08f2149c3dc8de4874706b40d881a91a96348c6e0853d0ea60cac277875109ca0c8426e874d02b208d4636939f08be0e8c10885a9263615746c685810b0a05cc6eb91b11bbe10bc57b8af90d6e2b62669c1ad0362066c5fe93c31ef6363229ec1ad036214f46698cce9d670ffc5fe4cd38362066c0938bfc8a7b06b417c82ff0362348c0cd8bfd0352352c7598d8d0062334c7bd8e050742066c5fe80590ea61d440ac87cd0f96420c82691751bb616a42ae853d02ea44fc6544f7b87f63702669cbfd1b1a348c6d492ab19a53ace62c8d231d6636a402c8d4b212e30dc6e083ef25063dec3e58c6d21f644942489164a12f3acc6d4804f073e05646a58dc107de3dec6368071011a009c0708ca9005a46d283ac66912053ace98d85a91bb6077c02c8d4b120619bc6e04ea780e203847534c5d8ea21d3c387871109220adc4aa46e18dc2381a4aad075224910663a9875107424afa0fcc45b180906b69e5819b17da344c20c8d63263606b46b385a30b5207146b78d7727b24c6c2d48d770b4635bc03c804f073e01640ac81f910f221fc82682eb19363174204812919320384013808d2506309a429c74d0e361c7484b8d7a83f34c6c2d18d6f278607e20d6c4191ac64c6c0cd8bed078e25546b781ad0b42167c69d8d7d278e20044298eb292ab066c5f68d1300b216d41fa81c5243e47ec0fccc491ae607e43468d808833344c0cd92311ace10640e28d6f0aca066c5f683e90b3a01644aa921f8cc607e46b986711ad510660cd8bed2462359c1f48d13035a34ec20c859f243d106669d8d130832487e90f8d76883310643418d8088331d4c3a7866104161062918c7530ea205641d092311ade15ec95f52319a2605649e5819b17da01649e98d7d0b360e842da8401038a48c42d48d7727ae42dc9ecc6630cca07e46b953d7880200c49eac059250148c62cd819b17da00c43a9875102b215742c081731ae648c443d9083238a35aa9e9c3a10ea613bc3a8832d09ca13743a783c3094216b488183e10e321c3c2af85d5056e1c6c7b88d6ea4631d443a68565080216fc126871b176235ea0fcc7530e9a07e491853d18e3643aa9e7d0fb02854f369438bf0a797066c5f6812719854f1e6898d77035645d29e0c3fd08063622959c08b0155066e9e0819b256606bc1fe8d62a7834f049e353c98e4235f29e3d2b303364f0c9e2d3c507da0fe46c253c59b4a0f9c6c453c387c24a1a959c1b3035e35ba0cdc1af0366066c6b741ab9ace019c689419b81a2066c0d581af256634ec8268d13219231729e0c58709551e063c08d42a56706bc0d592b31a754efe6a9866b1a8d4eee3358d430b52354a959c879035e066c0d992b31add14f63a9875102b24c6c2ae8d8d0b0a14f46ef531b8ea61d440ac839f0b0e15722b4c569090e10bc1d552b38ea613bc19684e509ba056495983a12636161c88193baa637344c6b18593263642da959d2b3277e359c6b18565195635aa9dfc7530ea205641cf85870aba169c9ddcd7d0e42170498dc6771ad54ace6b38d77243e344a955cda91b1a0fa45fe45c38aca158c6cc447b885e15ac2e1847aa4a7019c034523983ce43da8dbc05f042201a2800c7b105fa0982637c46d0bfe31ba7fcc59f0b5607027f9c5930b7d3f7e33385e503d6181a034c59300d13e2e1a9833304f60dec56e88349ecf18e46584ec18c3e1a5a749c33d0c0231ba5cac50d18dd21b61a38505256515be1b492aa89db13b472f83ff200113b61f283f31cad0f061e0856f0e5e1cac1f084ed1c960fcc7ef83c3172913b62768fdf07d63faa1e0c56f0e5e1cac2ea83c11c96010c98d43c18e561cbc5ca856f0e5e1cac1e08fdf08160f0a1e0c72b0e5e016c1e0886d1f150f062b7872f0e4e1cac7fc85d50bbe06842ed819d1f52) (ReplayFast.packedGroup 6 0xe52655c5050a321e4c298490384a641f246bc90311ad328628a84a496630d94883490392060e841cf8b3119560fac65081bb277932ae598890307420e7c65081bb1fa12cc61f283f7166132a62b6923899430e841cf8ca11ffa100c7fd4ca187e20fac8014c9b8a0a322628a853098f7079c0474c7586de4892632c3f308120ffc7fe4c478a3a13ca613c3e507e239425d8c25b017e4d623f2c50d06b21f92598c90307420e7c7fd83fd202e06ec7ee490392060e841cf8b3096d70adc3884b31960239341f58e4e96030fdc1f28e5892070ffc481426584fe0d14950415786820994970415582aa055c3e04af7867e4002577c24721812576133816b0405247e043841492070e841cf840507e63fea303c7350d9d00f601e8d448a9715042a5862c8a7319d43a585390c0d218602a840700fd14ee02d802f0a75217e2b385bc8a9f0cf430084fb0eb910c6218854e90bb1a541018ab890a7159c65546b18bd24c2431445b3807648422c2d203198515a66a184931ab5156602c90748a67164c33b85b2891b15a4391908310f6466a1fac7231af502368b8907701190f6627793a687570334630406180c2050a151c3930f6d08a606b8c26841b1d443a785af05ae1c420d6c7530e9e08a488f419ba2122fe41fa8da482eb05d41fb83e51b4905d66c283eb1b1100b6336805f120500ae0cd802b033a00b42ac85b1263605d47598401041905d65f88d8d080e3622016c02b005a06646b5402d805600b40ac81750b0a0e8c2994175835a00ac0cc819d02b20a8c1d585590b620e8c98d855f02ea05cc24686b10ce216f443d908307b2358a358cd8d199e00c42178057221d123689f8d6f1ac635ec64c867109191566016802b0a6706646b343d9806247121d5c02b03320eac2c08d72875700b4015819902b2359c1d1c7530ea20e849cc42a3835a00b40158199032e06743a9875102b2162c98d82a3074636a46eb83a10b0215721d1c02b033a065c0cc802d035a162c98d819b02b20a8c1d187530ea216346b985810aba0e8420b8db112ba19fc6de43a3805a00ac0cb875309de0cb427284dd02b20e8c33b858f1a86356c6a783a10b02440a1d1c02d0056065c0ce87511a9636a46eb866f0742160465f8dda85470a8c33a86711a950a8e6b18533006210bc48f41ad805606640cd8bec805b00ac0cc819b17da00ac0ce802d033235ba0c2c6770cd6354a016c02b005a4c6c2d787530ea2161c1cf912107ea164402d8199032e34ec6bb8d7d0cda214c8b1402d805606641648d62805700ac1d1819b17ca00b468b81ad0352343c0c282c91a3507e60259268830b0e84200875309de0cb427284dd02b2061469991030b0216146938d2f0ce631cc39191f8830b10042b280310ea21d342c78721264e228443d8c8921060a848b893571a5d00b60cd802b17ca06b40278127025232f49348c8880570e8c0cd802b030a2184015819b074600b443c818517ea019c9e741858056066c0d681a917d20e8c0168879209a43245ed845b0056066c6028c11033606b40d4802b17d200b443c904d22ea000410983a30cda061417f86b110fa205c43d90830e6630248b88bf10ab231620c2c19b0746164c01581ad03522fa40168879209a43245ed8185056e0a8c87d887b10be30242b1885d17ea07e41f083fd279907e660482b715b2303434e83a12106054c3a987510e9a05640fc931b0aba2fc42c08397090e30043458bbb0bf20eaa0fcc2b715b230345f4832b064216a411b8c0503f2084c1ec8aee95b31d443a7915290bb1d3c03383f1233244948e48c0c83f32fa419583210e9e08dc602821316121bac5804185830a3b8c10981f917e90a8e0cd81ad00560e8c38d885f0e463022016c19b035a06a40158be90746164c3a984ef065a139426e8159005a2fc41cf858710ba1c6c151885f1812158c38e85bd181a440c430d10917f1217e3a8874d15ed2176015819b035a06a45f483a30d620a8c2e046b18056066c1d185c388062fe2151c67717f100b60cd802b0746164c016808d181108361fc8bf8811b1c8c875402d8746164c0d687510e9a0a8c9e88bb080570e8c015802d07ea0164882402d8056413443c880105d60e8c2c981ad03521d443a6802d0b0e023498d8587073e1d4c277832d09ca13740ac86b10ac608346ab8db5080e19dc88185c10e4237fa016c02d0b8521463918d988d631ac420385bd0cee4eea358c75309de0cb427284dd1a8e36946e691030b52373c6e4871d0cda16ea2e1c5c30d62101c2008d888d63164c2de86b11a7e19dc6c4402b80b20e8c0d681a90056101c1fa884f9a8e43248ba87cb9b92369422d8c68841b158c6e6402b835a00b40d681a9074600ac3e5820d10fe0bac3588059035a06a41d1802b0f9621e48ba90c91b2a318422d918d1b091ac60188e04841b170c02c91750b26483c15b8ad90b7a16fc33b871b1b9a09344278031072e18fc123820d00b245d42c9920f02a638143e682eb210636ac35891c0909f1d443a78d9d20da3652358c74d0e9e1ae435a86b110be108443088b71ed22dac17d8b308f97164c02c8d3f0aca00b46ab87cb0e4616fa3e5c031250100b63a8874d05464d5a015c3a3035a06a43a984ef0ea20cb427284dd0e9a05641cf8587005a00ac3e591031ab609346ab82a317621ccc6af47cb8056)) (q (ReplayFast.packedGroup 6 0x1ccc04b90b710f642cc0b4828d0c5d025e2c78593012e08346934489873e375c01587530ea216246f584890b16164c2ae815b1a4d12260158cfb007602320dac1a503690f7e0f48c1a836b001c39b875306560c843a6874f036a0f7c2d1845b0d0619843db825904690f7e39b802b06560c64190874d0e9e06ec0db83df046e08043708497180a37246f48489080a19d448485591571125e24b802b0006347c6e281e7042619a42cb4497805619bc24b8be517c2300410981e70b2f2a644808558892f00ac20284971a4e33ec109859700b21bb69279240892f19bc27784dd0dda10642bc85d1088a207c24b46ed8056242448e81e70426337a370c1b7037600ac3a78d0f1a8e338c6a98be91a9e165c02c8405005e17942b6866724a2316c03a88a709224e041e18d5b0dc21bb4394871f0dc6355c4b4857708311ca64af855917111bb60a9920f127a2d145a087fb0db61a2a370c1b703762fa402c87510e9a0adc178920f24be1ffc6ab88630dd915662e88418892f00ac68b8d9117e233ac6ca81e70ab106d600387370e9a1d3c9c48683036912260158cff03ce37a21efc7370d1206d61c887b6800f06d46de83df000e37946c081bb18220fbc6e944858ea21d3c2d0870e87bf001c6f28d8107be069469b43df873e36040da8dbd000e37941ef86e10ea61d443a784851bfa167c0db8d5f0912157424b89688dc31cbc2498e06892f12443a8874f0e1e1b844af44898056342c2bc85751b4231ec6f84485836a18d49c4444d8076420c85985b30d7605a21efc0071bca06d46de8d810056342c0d281bb1a6e3044892802f01b321543e98e04800f06d46de802b1a16159c1f880071c0e124c3908004800f001c6fe81b51b7a36041ef820d1a6e06d46de80071bfa00ac685856701b10f7e1f885910056342c2b3871b0e5216fc701887b10f242cc87d803724063d5c65b8cdb18fe038416c8071109a047469b849103464c8c6084007836a36f41f885911b021d44272874f09d60f7c69b85ab089a227416b81a30e521c646088e0309224c8c0038872889b0e7c3a88753036a36f41ef8d3722420fc42da8d8109ca1d342758e070946124c3908b8317021ce436486af0b062c545ba8da1090a1224937827b05f22cea1efc3f10056342c2b3806707be381c993800723310f7e033802b1a160fc42c885670b4e317438d8ff31ee221e415b90fb2429036606c8dd2854b15f436641b5a43e381c2728321064e13ac0da8da1054a336c2538497115a34dc17682bf16760ff41ff8de510323042152c1b51b4241641cf8079243e381c0da82a51bca168c3a9875109ca13741ef855d0a62255a1efcda10aee380c38f84870baa2dea152c02b1a16368401d8d810ea21d342c7872107fa023445090eb1c0632dc43d82a501c218f40229351089906d61ef85a31bca489490f83df0b62168c486802b1a1637942b381b51c0d24367038de50e4234dc2728321064e13ac66d84a705da125c15f8b49024a413c39c43dfa43e381c0158d0b09ca13ac1ef8de50ace24349938879209a258c66d84a722d622b469b4963a43e381c1ef8de50056342c2b3890d036b4c9c43c904d10f642cc0da8c110056342c7038de50ace4c9c43d90b3005e05a4146812912c632da0dacd810056342c0d18d37036a357c864928918fe032c625490d87be48946f243df873e487c6c087530ea213942758579121a15749b683df1906129c4ab81bb2461255e0128d8112ae06dc6af84c712be0be42ed8301022e25644a09301048e247290fc3c319b6487c6f28d810376049c6085231982210146e9521fa43e48962018dd2a43f360490f8c11034634dc0158d0b0ace48947f9887b216603746af80d72512312a912cd810786336c3a6871b0e46380c092922f196d487e1e1812719b5413e8278cb6a1b31d443a790d8a42b169c3a8874f20da1c64248839907e20f046f2505987ee374a226cda11be200ac685832b09de0c6426e8c4b040e11340f59348826b0e7c1b581d304fe41646c98135062e4974013921524e51f5e0f287d6a423150c2bf8446a40b0e7c04e9368a3f70e7c2c08cbea3f30e7c2278008875b00c41d6807ea2b7004c8ad51f38176053a8f8c1d32131472682393a4a38b02ec1b8909aa1330dc484c51c18a321e12165c27b059545d61b19174a0eb0bbc8614fcd8a16329a7b3c35f1ecd3e161b490749d773aec7c28fcca36b176c34c47e581fa1f928cdc795100546363d38be2a2eb0bbc92a516f86c2301a8b2c7b10bb21d028b1c3432619454e05f823891af176434c439f873e235a7dcc1eb03ca3ee2884c02b19d6121c68151078056000c0f38d46a0fb0cac83e5105805607fa6a2c33f1a89440e0f38e82a1730d6c65850978aca00ec91d506ba0d64b32409c0d51025424e8498788a1130d4c8d94c7ba31a1fbc63d507d8056080283bc347256141d61a18795072940f61298b309f4b141c315491f866e33321d0c3331f8d0e7e1d0839f123d3a0619f8e8097832f0441b4f7b8f1e3592759c379029d3a9e1ba823c9d030bf41ca4dff869218743b34df98d6e3e926dac795044936ae3d5861d25a132ce30e8cb29b33414c9944d4585de47c266cc3371b0533563638347055d334e35a9062820f09ec37281069993403421a8ea2997b0cdc7e34cb585fe05ac1584caf8f36) (q (ReplayFast.packedGroup 6 0x92c0018dc517f2159c017867310d61fbc859904d10f6015c68f815b0746160c6e687230b76163c152424b83c2090401c80530cee092c22d869508062ae2125c1e1048200e4029829d075622b42d8807b04950eae12082d780560702125c39f273e1d4c3a891210b06302439182d70496428216bc6770416100c88b424b89ca13ac125429d8cee090401584e509d6101c55c81c10d2a01ec45685b1049f1944850824b85ae0b5425341e18302014c0158cf71b82375c5fe86750ada00bc87b87ef0fe64134444881710b6093c1258379041648ac21691cd1bb6116c2d48c6d0a7211dc691852700f6428417c913a8303014c120803909de1374225828f030237046eb8c370cea10cc562930f0d29060602981810cee0a3c120802b08060782147c02b051e0f7c67d428f83ce079461d41e1a61e21720c0c3c7048200ac0018dc517f230cc2b6867325121f5c3f790b30416413443d80571a3e056c03d85b121420e8c17c8583092e37342c790a280af01644274053848200e401587530ea21d342bf862b0c624df40e0403980560cac18c81ff231e41f2016c1b5005600b467b8dc11b1a15cc01c81df03022ff41fd88290a76014c02a805700b236a46368ccf1a460b542d8881483030cac12083190056035c0ff4039836a00b46c68dc107ee06d40168d8d005633dc6e08039000e1d4c3a681811bb619bc14e81e10c6210b463e884710b646ea0f0c1b5005633dc2b9803b17961d143a6874f0afa185c6ef9171090e212c6468b6d16fa2dfc3e181e103c61d7c0b488a9051e4b5c0a28b7b06b60be459c429d8ea61d3491f8ddf090e2de20c0cdc1005633dc2188c3704821d4c3a6874f0cfe22bc2a1923f085a377c065848717fa07041d6823300aa31b2016c0390482001c01587530e9a00b40018d89007606046e4858d0cda0a749e09097085a18c42be808d1b990a76336802b0006362401d81df10d61fcc859881710f647f42008bf90346347c109824a8303362401580030ea61d343a7867f03022fe4200829d03be150c457923f085a082c6e68c7d1086420c826887b0c7e0934152cdcf0e5a125a14ec4010cfe00ac001803b0ea61d3414e886b085a1fd431488490afa31cc6e641818196025e015832b09de0c6426e874d054900b601c8241000e00ac19584ef063213743a6802d012e060433f80cb054b111c57540cb86560c8415280cb034608d2152c74d0e9e1114457418187f2060406b844c830306042c683f90aca00ac1528d0322121c8c85881a3110a337a152c7510e9a1ccc15241818b1a0fe433b87530e9a10c484b885f085a21ec859808f03be18c42be818101964e7a0c0c03b011a310a04bc007007200b41fc85650cee09040158753065613bc18c84dd0e9a025c22381ff263218c42a1857d0cfe0f9c0188533089a16348fe924d030221ec60d8c43185e307c859807b075605a2226c02b19fe10c461f43e7980a00ac5f0803b0ea61d342c691fd212e21ec21690b3011e077c318857d011a302204bc007007200b400383f90cee282c33f80968757420c2d984ef09ca1d3422686b9171e4ad410dc2f92141025e27784e5043500b633b802b19d6159c01681e51856025c68b83ab17e2101c01785328757345c0158ceb0ace4f048db80cb18c1025e0158ceb005a0794615809701ae2fc204bc15b005633ac33b88871b0a0e8c2be802b19d600bc20388510b8221fc1758861075500b60158ceb0ace19dc0168bf1080e00bc299888710d6345c6c290b302b60e8c43d857d10a21702016c32b04820c64015809703fe19dc1f38d950346345c065802d18c10f9e1958241063200ac0ff867f088a068c1f344458e9a1d3c05186b087cf345c0158ceb0ace09041958321041608d422d8d85278a494a04bc677012e2fc49e0824106560c8455c867f0346365468b823704262a5204bc02b19d6101c0178ab910d619fc8598d9510f6163442f4039848206d4003802b065613bc18c84dd0e9a1d3c1008445007236246758d8d1b2219dc0a8856d03ce0f9c2c4873309122af455f8ab512162aec2fc84331856025c0e08bf1041a00bc6ce886b0b1e1b6c8df40978346025a244d3c11b190f9e6c693c1073e36340158ceb1b22079c2b68d890cee137427784450656090418c82010ea61d4455a8ab9121210cc34a855d1ff230ac89080978196345c8db8c60807313742778445048206d4003802b012e15ac01c858907ce14f4339848900063734883803b10d642cc3919196891314f401583f909121234681453d873e00ac1958241063208043a9875119ee37040f3842f0cea2ad4562890f07c61a5429e855c87cf0e7c26e84ef088a00ac1958241063208043a987510b1615741f38cf71b82079c217890e87cf056c2c993c11a3e10bc4a74039800e06d404b84dd09de1114015832b04820c64100873307ce00e42c785932782125c2178ab503ce341c1068cde892f373c1068d1e87cf00ac1958241063208040da8cf71b82079c21783f7156900e62b5802b048219cc01c83e707f21004001910717f200ec43587ef0fe641344448497086a30cc0658c690e96068c68f44978482441c8e681a30f961d2c68f40398ce615ac0158489000610bc015874d247600e49178c84891319cc2b5803b03ce4c5a04bc02b0e9a371467d8dd70cee00ec2b983f90912) (ReplayFast.packedGroup 6 0x6060038001005206d400f803700a6015c04b800b05721d343a7896b12ce1b8c4b082ff125e4c844a94151800e000401481b5003e00dc0298057012e002c15c82bd0b261d143a6874f0d3a1b7437385bf17222e4c43c8733060241345e88df516aa18fc10c833722020df2067c007000200a40da801f006e014c02b809700160ae415e806900561d143a6874f019e2e4c0e0838f16aa0cdc1be8835106e22ac0a88abf04a209a45798b8d03a218dc5e7814482a307342fd8acf0289033e2c9802b0e8a1b8c2df887910fe4134175863f0c7607446e48cff179e00bc0b4886b10c20ce4407400b856e00ac3a6874f19be347c6958d0f02a2159c017866b03c216341c7885f0016016c43d887d1a3642cc42d818510d634cc0ef80cf0d161794693868d0a86462c3dd40cf8e9e1a7436e86e71a5e1ccc5c8409780ae014c01b8007036a0004014801f00561d343a780971aa633fc695838f0ace164c02c8f71241e1c6c82687b710f2198c42f409780ae014c01b8001000e00ac3a6874f0b1a025c02c819b241e06048268ce30006341c43c838f0cd61cb462487b70d1a33ea04bc0530b1a015c01b80290002001c015875309de13743a68cdf1a3e343c017866b10be21ec43f90b305d621ac43081df019e307c0b380971a4d033e0148c570002033c68741e18056337c017858d0cd649d20cdc58d00561d3c02c920f209a21e4126818119c6000c681866b17fe312467d41818b1a483c82688790e9a1d3c2b3885f1ee2198c335871b179a351a02bc06900a600dc00381b5000200a400f802b17d22fe45f28c0517c2164c335856710be21ec859805717b6033c0c041858e5a2b620c0c02b17c21d4c27784dd0e9a2f5c019816710d630040ef80978d1a4844315406980a600dc00381b5000200a400f80d101ba00ac6878d4719c6354c62d81850ace015e10e805f00d1014e00081b51a96015c0da80011a96001c014801f1bb600ac67b8d23006e00bc92880d518d900de0da8001006e025c6a540378002014c01b4143a67620da01bc4031a8d007e00f8d4b1a8e100c00f8d4b1a1e351c3a88143006e06046a1819b12aa12448c885688337007c6a58d47028600dc3a8874f056e41b43908d5a830300ac6718d0f0b261d4c195875106421d3c22d85a9046a316c330805f0cc6217c43c8721209a356c5b5920e806f0e7c0a18d4b0056338c2b38d0f0b261d4c195875109ca0c8426e874f172216fc4af81c110f2413487d80371aae06046a1845b0b5208d4330855d0c8619fc2c18b731a9e10bc69f41818ea2019c1cc8ee309221bac8c88d5a806f00ac67185670b2616fc43c90fb006e116c3c040378056338c2b385930b7e21ec859803700fa1d3c5c88c5b00be3dc41c887e32276052c53e41439a9600ac67185671a1e164c38d87330e5a16fc6ab8d5b10f621e4859904d006e45ac6488cc105ae00fc17f913e803f1d343a7838f0d0e1edc38d87330e5a037406a801e819700ac2b385631a05007e27784e508be00ac3a9874f0b52198410580970196050c6068be117b62f942c7856700be007a0a1c1430ace00bc0cd88790302413431f8d1e83373fcc2df858f1a65060643c887f209a0bac31f886118ad050e0158cdf1a06341c31f91110499032e0158cf71a463784636859b00be1bb45fe409780a63704202805781ba2ff2029c0dd007310242e14029800206d4003802900721a1c0d640399a960e7c01c87510ea644842af80532076068c16a938280a7351c62d84030056338c0d18be9005e2184175887f0b824c9c38d820d1ab500e61cf802b19c6351c3a8875322421d3c3318671223e353c11987cf0afe316c6ab8d3f012e0fe401d80cb17d2218429b87cc805300040da8029033e4efc6a54029836a00040cf8028805b38dc41b4029a71200ac67181511aa6352c2c685671a8e00a40ad874d0746068c42f8be910f642cc016802f02d234fc2c1857f1aae353c34a85e51716256c359402d8056338c2b3803b247610bc6a7857d0b72355a014c19f1a96351c20381a317d10006016800100864a640168001008613bc26e80d708960efa000c241005a00e40da80070056014c02b81810002000c7bc8cf719f62f84677805b228a00a48b34001848200ac3a781e103362afc0e081e310f621e485990fb10d60004017814317e9078e0f18dc51b4a19cc2c8885e83c719dc42985c110be1c6c36f820d1b7107866e08dd717fa36a42b683ef0a75060612080390ea61d342bf862b0cfe4e2202bc241007200ac3a9874d00ae15fc8c7862b0cc619fc0c0800317c233bc60d892319fd06060f28c3717ae221c6174057848200ac0f081e300ae33ec6eb8dad0cee221a02bc1e3051e012401581e70cea33dc677805b22cd014e01681b5000e00ac029805703c6060467b81e71bad078e0158be103ce30020c0c241000e06d4016805300ae078433b81810056101c10d8cfb0ace00bc0f185331a4e092c06684071a4e00ac67d802f0ace001c3a9832b0e9e4e7c638911f10c20e445f787cd05d62d4459f90b310fe4c9c1618168849716c4456807b09ca13ac1278694843709040f084070cee00ac0f381c103c200ac3a6815b00f616c41d185831a06086c38d871d041a341a10dc5c110fa216c23a860517162e3c3ed821a83c3441c6e2405780a60f1c120802b03c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8d20bcd04302f2011c175432783a601a419f8365064e35d418b832e89df01d403d8234865731945808c271c990c9e1b28069008a364c078406986ca0cfc1ca814d09de0c9c01582ad0ea60cac3a8874d0d9a4004398806920fa12640ff4069864e00ac15687530e9a48fc29a806901ae071a29ac9a5097e26a2277c32700560ab427784e50e9a1d3c36492b50f6914ce28d83d30c651376607813c892f1d1c27f882a892718d4658448da072118407d86351bb1122612190fe890b15dc846406180c21e2223bc7070e02015a23ac65f23960f22227c517094e1364298444d866e4a52222c3d3273910de37b86bf07ce0fe2218c1d32136095411a906723f607fa200c3a9086d0fe628e878487eb14148f343ed8a3214143c480610ed50f9e32c865300ad007e1fd801e81b3167406c932287bf3ddc58943d980620fec02c910e878f0d2499b86a9210a184402b40618b4e42142f48060875b1be461a43ab8bd216a402b43a38bb21ce21cfc51306c2411c4598d790ef202a431a8c8687330cdc88a905319790e3e29084290ca6118a1adc5830edd0c861cf853485d70e7c5ec42d7873e3532165c39f26e10b0e1cf8dc2857b0e7c67c42b9873e2a32152c39f24110a8e1cf9330853b0e7c9a040c7873e031a147c39f2419093e1cf8cfc849b0e7c88d424b873e190a114c39f235d086e1cf8cc484330e7c488420d873e453a058c39f0161078e1cf888083c30e7c66341cd873e1c220e1c39f111906d61cf844e835b0e7c65f41ab873e1f3a0d0c39f0c19066e1cf8644830b0e7c3794181873e4bfa0bac39f25f505961cf860a82a30e7c36540f9873e4a72046c39f225501861cf80f880af0e7c2ae4027873e009a029c51d0dee1e1201bc263047100a61f6908f00c1001e8599288800b010c1df4001811a000402b815b000a0e8c2c1803700520fd4015832706320ab42da80070e7e2c6c035804d09d622b4272913f094d001e0148001011a015c0ad80050746160c1fa80370786056c1d1857f00a6001c43d90b31986049c6b98bed02ce08a2003c15b0746157c2df85c10b1a198c6b98d770ce606b469d40058002014c1cf80290ace000402b8175006e1d443a9815b011a001c2c1855d0b5e35f46b384930009001e1cf80290ace000402b8175011a00dc0ad817f0b6a00ac3a98751063213943a7832709d60ab4003857f0aba162c2d785bf09461cfc43c8b8117222c6c87d850f031e359c9018b4109260d6c1654007800235cc01583270632000415680290ace015c0ba808d006e001c6b3806b0b22455c026887921f6480c89f8cc2800f00ac193831900020ab4014856700ae05d401b85b516361cfc36c800702ca2a84859907d04d221ec0d691570aaa36c2003c74f006e2c7c3a68b1d000e079c3008b190f5e1ec458b8b0f0a160d541c292a8811b00dc02b8029000202340298d6302ea359c2c885670592455c4508bed10f621e464c815121f616120bac75109ca1d3c275871b113a4f220a8c0e1007e18f2046c0010056339c02b815b074600dc0148001000e05442af8d63007605d4046868d0d0e35cc6b58d77085e163491d408d807605d42af874d171606b46bb858d011a42dc91d8d7b10f615f48598d730c0a023a0bac663035a35dc2c68665011a35cc2be8d7a82a300dc01480011ac6054469d8d6b086208a20a8c5b50056071a02bc0290b6a000401580570385033e19b8ced0eb5032e27d906280af0374000802b005216d40df4037800200a42018d6a805300dc06e800117da00040158ce7005200dc00380010342032c06781510b4600bc3478d7b1a26016402b87cd00fd015e1cf85710ea61d443a69083216645c487b8d6303be15e402b855d1ae62564300896482a300bc6b38d1303564682067c029006e001c347874d0e9e1cc415140cb800210146b540538056339a01bc029006e014a04bc39f0f9243ca029c75100021d4c04b839f0f92014a04bc74d000e00043a780970ba21edc0a687b4812f0e7c01587530ea21f242ae85a5037901ae0158ce71af60a4464c40578aea015a034c02b051e338c61181eb1a9d00de01481a7000e000401b83210e9e0c9c03482e50db21cac1e18485022601ac8b083d90af202a40ba898711162842035c007006e0004034832706420b941e1938880d313bc272874d0e9e01a403587b50d064c72035c0690ea61d443a6874f073e01ac0a6814b0f6e045c2e385d126cd01a61cf806b0ea61d4403485cb0baa052c9b240698ea61d443a6874f073e01ac2e585db0baa1eec2ae814926c500de000800706420c9c0348037034e0b8a034c0d109ca13ac253881907b1015e344862a80a7172c8de40378e564362014c0011add007e64a91192505002e02c92408003001c015874f0002014c00585670ac2032c6718bff19f5002e02b8007000200a40da801f006e014c04b800b056e00ac3a28069019e21ec43c90b3209a43ec31f8357072205446838bd3005e05a4435827b2676208c09382c482a300ac3a7872d030a1c4c248912519de00bc93c40cf8b261d343a785bd1fe6198c38d87b7071e4efa034c053000e000401481b5003e00dc02b80970016164c034802b0e9a1d3c067887b0b7a3fcc331871b0f6e0e3c0e040cf830205440298007000200a40da801f006e015c04b800b0b26054c85980cf0d15) (ReplayFast.packedGroup 6 0x23b403588cf00d602ac17f82e90ad2053c16d88c485d302ac26f82e905fe23b2174c2e90709041609881048be335e492192cc8b8723044668bd511e916e619a88c48b33052c473458d817a3062259c1130966238a089c36d02b6057c0898598870b0e1426f88ec8a7b237c4a888f089bf130c46f438580d6233c1c280ab05fe15a4035814e870b23141c282db81560b6c19a82ff0ad20be40ad815909be176c3d181c101a21a6431a88e70a7a0dfc41a88f51166155628587788a7b056c0ae834d046a4eaa26fc4df11cd0b6e0ad801d004a05643c782db17d621c439780d10381137e19a930127560dfc41a88b3118e23ac7e688f4870b0094055801505fe03bc098856900d6155c2a48159069604141c2862b0f764c0426f8fcf1dfa3d847e482910a790e16098806b01560bfc1a5856911ce056c0ae815f02b2176c0e080d7010e0004197834d11e20cd41bf88371156152400a8cad0ebe17cc46c91df08910bb63a481cb0c72368a174c5490ab61b52172c5f319590b8e28287a923cd087648b84c3122504163a7837520d102ae3e4806b020a02ac043894081570874176810505c61f2494285510a92056c0ae808701ae03442f0895f0156090c48e80370b7208d4327893b06e225a45ea88fa8157056c0ac8f831d0e3d6475c808b0cfa02ac7d1421d85da041417187c9250a15442a4815b02b2021c06b80d10bc20b9448e82431f063d6475c821d0cfa3e8a172c15b02ba156c01b8bef0c9e41b2171c7c9010e2422082c2ed00d6231408288cf05c6052c26484c512ed0b8e07d87c9003a0f8406880d7250a056c0ae802502be046408b8bef05d20b9436c83c30e1616341c284c905c625ea1c2c4c911f90ba62a8854907c217840ac836f05d223e41218f590d123ea2174c34d066a0ba4121892d0a261372174c2e9099225ea174c34d0b850b8e28992590fd622f47918460820b1f2406880d705c6233c264815b05d205740ac893f020a090c2f8892b01fa08d41b888fc85c71f2406880d702b605740af86d90bf22fbc17185550e160d341b685fb099225ec47e8385125517ee264894a8bf315442ad871110e2056426488fd127e03f42f8cf331e56079473d45c3a6f249621c2c243070a313a176c7c9250a01ac0ad815d02b2176c2e1873105da137c06885f885db4a142ef85c30e56176c00e80250bf60bb408b814b0be23e7c473846f11a517c64ac84c512e90bb694285c30e561cc42fd85bb00d6056c0af815905ca0bb42f845fb82b60ba408288cc8b874a142ef85db0f9201ac0ad815d02b203442e18fa909be17e611a83710be34e3c2b4814e8b87034406b806b0aae15240ad801502ba170c2ae86c7062218ac8ef823509be05647ac8f9d1f3e0fdc48445c380d615a40a7930109be3ea22dfc50d0a6f0cf463744df89be240448d8249124d137e26f8907048e245226fc243048a2522082cfa71e660afc7c1406b820a01ac188815f02b20bec99982aa86cf18d475d821504263ada082c06b06ca0d8c1b48367069a231447a88cb11822334463827b025e1d2499d87e7207d01ae08284df0a6e053403585490ab61d3436785c31c0501ae012801501de15242ad874d0d9e0e440358937098e24ca29bc301020a4a142ef800089bf041418c815f02b2137c29b82fd072a1cc41564537820a0c643a682fb1b1d137e17d9284820b00540ae801d02be008c29b8343065e137c00b80090be6029c3b6876f265a16fc2f8810502b605640e045f18aa2498417d80870f9116fe29b815d02be0d0c19784df002e17cc9d9876f0a92156c36945378a6e23122dec7790cce14aa29bc5370b7a04160ae801d02be041419745bd871614dc2df80d702b216f48818e8b0b7b05640f581e91ec114de2de85f10b7e15240ad815d0ab6057c0ac832f072a0c040e082fb0c0e05646ae8d091c02079c29b45f187221f222e1c5c312f224e435c89728b87170c49886b5126d16fe00b85bf20d1179605d82348b8f3d947d081e51d21170e35b86bb12e116fe2de833f0662155c2a4855b07120e2c94285bf0d9e15a42ed85df0c56239c47585c311a516fe2df92848b8711bc81645bf919623c40438149029a234c46088e724c623b42ed88eb08de2e522dec15b02b20e240de45bb82b60074012815f0232467408e45b982b6057c7ba45b391e21804462458b8a2e162a2cbcaa511c516463268c0a8b1f1e64753458d86a60d5447f458b8f5e14c22c4c27b26410bb60ad815f06da044c37f82ec8b0b0d542b5c56118f115a62b485678ace237a2b4c14d0296237c2b285690f321ebc46588cf118223c447a88eb18f20ccc1a984ff0d764dd492b9293048e22a446688c515fa231a2b4c5490ab6159436a8025002a03bc46588f10d763ca22b3c0ed119515963d283f48ac322c43e3923c8abb0054012815f02b2436a2acc257196515562a8815b0ab6057c17182e906de1c3a29ec9390c0224d229dc8350996432a29cc7bd210914de48b89050d6e2462277c60909de1dac26b84e3210a0c542f844ef86220c7484284db0be10c9e0e690c685d7193c3c6423b97522dda0dac18b218505e60388079114901a61b2833f03a60c9c034832509ce13c418b82ab036a13bc420406980d20d940e9833f20d2415483c817906ca0cfc193907903fa0ac40e98d2d0afa03340d6c23b035a)) (q (ReplayFast.packedGroup 6 0x20d440581eb1f32007c7c041eb839617f4333821f043a07ac71783d91ed508767418e0f0c8a3a620b3c44902b21c7c390801f086610bc74c401f9d9e39b4754901500be007a082c549002a0f1406d81672346141c082416784ce15242ab82750c5610fc06a825b04e2007400a91df004a156c29983a50e9a108c0b38c8309e6148c0a741678aae154409884e7239e1984655814e80673e9485640239d46000c765900d205a022c2b981eb199200ca00ec39301b6008c0828507215a468c21180dd04ea155c2a8801d04b6059c18f822b01aa118c2728c871aaa1484291840b0f7a0ddc17c936e82cf096c08280230a0e468c211827501aa1d343b1906909ce04c42ab855108c619843c9814e820b09c408940238726044c06a80230f26239c3c780dd029e21c4082834702ce4dbc18184b311d9059e13a85510a9206dc2f0816708c21df41ef85ba82cf15442a485e107a62ea2011c2750eda008c12d824102ce233c2dc86070701059e41a88b311d6231c47a8fcd0b31008e12d82750e8a053c282802306221dbc1bb87a50a92156c3698015004a0bc430640238aae154413a86610eda1d343d2878120d20d1c3c285570aa209d43308023002a029c06e854902b600940ac80d501de0f142b3821d0bf23ba476f8eed02ce39d22fcc5570aa219840118015014e056402f85f91c3e3c3c73c8f1b003e3b9210ec1591ce23aac0f5821c8f0b155c2a882750cc21d140ad8015004a1e1406a80ef0ace3abc79092b31dd51e162ab85510cc2008c00a80a70bf23a923c0c51709e20354231476d8e8a05740ac8349233d1d162ab854904ce18b2272c5570aa21184319822b09ca148428b90bd20d11c860ad87208e671cd478347298a021132390cf991f2a3a140f58433121d1c7e0018e8308663e0238ec515070914ee07e853a8e1f0d148d4470981f6469237cc4fb08991836078860c8de705bc89646ed8d3217a434d46eb8f5e32220bbc17705851b860e28041037d1b7e14292d4801f003c3f7456d84ae419a08ec013002204720b3c4330ada059c6928fde8dbb0cf412490d10eb914ee1a991b30a764a4a36dc13301f20c5a152c2a5186110c61b581d3046a06443a68349086203e4099926c88630d243a6836b03a60c5c86284308dab0f4c8f0463b9f723a22063c36b018d138e271863a8d9b1ebc46b43a38f5e0e8a365c3331b051ae6098907e8d670ffc58046b184de3b02344c36b0d1118f6122863c815709bc05544ef8f2213ba175c37305d50eb61b1907486331e641d64309863241f20f7c33903dd09e618482788d3b1d246d140c7a46a031a114c51b045101763a4805c8d1f4d7c69442d784360b5a192c3251ae11a2612d93548ccb0ce499c4643866641921b7c33326090a8e1b782a28c7f15d48bd463d867a367a0f0c2f303c1170e2ba90cc8b2f09cc98541e38f2e078a2b4c51d08ee1e222aec51d06860da403043ed850e1ab2030c79500c2466a11ec3690f3608f21c3c79307d90ba61a4863c8157028c73b409985d205740af82410c7e0d049c385f3002e0264346838701550d9e12083671da208447cd40ab868209040ae815903fe035c3e4409981560d0412093870be6005c2b4815d02b207fc04c855d0b2e3514177868901ae4dba2cbc8ed0292170a2b4c15d02be1d3c1b4832e8abb0d0417e855c815723c4120815d02b20d040ff93870be6232c19d809901462364280875d1152411c05588ed029a165a055c3410f6215a4186814911ce233405588c08c7f0ba4120863f270e0d24089c113119d18fe32182e9119e199431f88c68d1b1d3499a46658c3a044a321c64305d2056c0ae81590482233c1a086651661190e174820b02ba057c120930102261d341a493870be6005c19783730c851a1e1b9832e8ccb03340ff44999af2085496640998aae15240ae815903fe12649c340338066026487b46458ae60f62321c15b118e230447a836b017e233486982388c7f091c47545b3848e16ca14bc27b052d18f630e93868ab30d242ac463b89d21144251460d82be05648f143df87a60f7a305c483210a0d1c369460786aa0d4449645fb90da15a22fcc8c711d618e447a45b38a2620fc65345918c72376229ec79904790b963cc8590836b0bc40da42db82960462089c11311ea0d5416d41138b66238c2fc811305ca233216dc2db0a7a23b22fcc2db11da23041a9853c8b6723c419b85b31b0623022d9c14b0b6517c628c92e68b670b6c4768597898e239a172c2db11da0d3c29e42db91e20b6c47582e509bf137c473458b86f2484a172c2e50a06162a172c569066e05740ac88d90a02052c46082e511ea165c4638c510ebe2dc446285f304de410a2cbc15b04c615ac41a9047116617c22b5c33726510b966c1859685b723c416d856905ca0c1441b88ab0ad616cc5b884ff11bd15ae19b82e5060a20dc4558ccd11b220d4459904702ba05641a280a30aba07fc10382f304aa17cc46688c716e2132c65390e311ea041446042e585d20d1417f855c85b723c419b815911ce0b6c120824705d2231c98088c106a6143463788d901460b9410142db91e215ac46582db11bd15ae47888e709f60cdc0ae8159060a20dc4558ccd16e223642f985b301460d1410344df897e237a1c2c7af182d0ba6120806a85b715ac184932081571434871406b89be) (ReplayFast.packedGroup 6 0x2146514826914550bae28e82ea909f1e5c75346938af61782134c78f1d4d08a630e86a91bfe1afc11481a10b8a09a434945f9866e29221cec51b07a617642fc860681830f4c28d839d02a203049c8484d897e29e2194c32921d9212e09991b8908f106c20a85790789210e0eb82048d0f1d3c0e986868e3f0f4c8778df30e3e106a420c50d11b920fe7bb84ac8b8714742e14625822a043401342e785e60b9a309c6250c26015a128c1d304a207fa157c7250e5a0aba14dc02b0535174e0888151011a024a2e4c5c90ba6015a41ec4c5097e2dfa419cf3f024e392a103c1d7040d20be23e86ac905b11f4589456d8c3a15b2346c4c7097e2ef2142c2850d1920ae0ae82290b9e4e523b9c64f1aa108e636c8773047120a636c8778903f411c199927e902f0bc438941cd884643b40e648158d52057a14ec78f0539203e07491308d4f1a9c07483a48fff188c30880568f0f13e47b3418d831a193c1b985db0f2e33843c386ef02b91fb627c90dc8fc715147ad47d78f3e4b923e7c4fb0a5642043af47cd89fe2dc23e5c75121891e861aa8353151d1d8e1a987a08d171d8c85a4397872e1a2a29fc3970a7d1f261cb882e8f870d4c1a88a5a89b7320494c90ae84db0d0413644cd8a06155a1bdc57509b507be19b835106f620dc3a392930c02072c63384cd03dd01a612980688f770cec63747b3897e28823d0c34f14d91e160c582f518ea02a46c34783a2ea4e8c1d6404782ba011a3c0c7e70fd21f04412933e849f0d2412745498bb615243a04779a0c2438a0cdc78f0d521e24377819a8eef0d541238ada8863091c2188aee80d30bf4034429d92520a7215dc3610e9204bc82388b3057605123b6c27f05e22e823b1c01b074909b613687458f620c32394c337048e2252390c0fb24a91c7e2bc82b88df7194c17446f18c2a4eda36ec6fb0de2015a019c355194e00cc45f46db88fa3562277c64109dd1916214861110e90bae38582ea8c7717fc123844c8c0f0f4c21190e48b7b14842de4397872e181c47440b188fe02c2306c51f02a2051a2b0c56116e1181e25f88e08bfb4bdc65c449787a61de43bb86350db2125a2fdc6010db917e69a18413076a06822e5c4590959170e3858f7f08a212b22dec7890f1a19343df45bb815214ca2dcc75f04864d2a2ccc64700a515a6290806089b743c42f044d58d2e1afc0ad439791c20e5c26088d4872f0e5c0a588c285cf09fc173439d87a64e746a4903908fa11fc3418def03420ee4058439b8856104c20d804302a10e5e1cb8cab073623da00ac25500290e6e1cb850523ce0e5c3d2856711ca12e44774397872e239425888e0872f0e5c47987470a2a14c426c84f507a64e7407d839d06c2144c1cd439d872e23dc28a853107a6229426c8b1309b643bc329878301a20ba46f9857908350e6e097839d073613543f6813c8acf144c2aec361091b1234273c0a9027e222c3f586d9117a44341e98497a3ba43ba1cbc8f30ad20e5c28988f6872f15a427387b3092e04bc477839711c1139e2b484e70aba13fc470455d8e8e04bc1ce839b105a20d42b544e7929a04bc1ce839b0ace0d8445b87e7189e04f460386d901f6192c4a34497825e0e741cd812509ce16643f38497128a156e19b84dd86a61372273c12506f21ecc2ad88ef0e8e04bc92c8dd91bba1f9c31a84e70aba14041e388da8b33496409e8353129915a63cc87710ab60d4c477895111c1159e24b8944891f1bdc58943978e8e0e5c1ce839b09fe1ad4247455d87a623922adc8d10f4223da246c3d30919155e28c87990a6115462d18460808f074c1898285040215b402380268933411c45984988a9309a40b590ba89cf0e6c1ce882a89cb14143b744df9d3e18ea25ecb2d16562ebc35d8bc2896709445f744778b9605ac82185c31792075c360805684b30dac12c82f525c510de295850b0a1a2a4c25e8a8a80c30da41a1850700c110c641e8833106a22cc1aa850b09f616f437c442f86e609548394419817608e21f3c79923810f662ff8728878f145c3e843ab8422017c0c143878d5a1364274844b11050c9e2d0872b0bc1005600a84308643005436d4061802a018218fc0150ab90ba600a8568854b005415242d7802a0c9a165c01507550ae600a83e68547005423b429d802a0f1a147c015086d093e00a8386826b005409a424d802a4812125c015064108ae00a84188453005416b4223802a0b2a10ec0150571086e00a82a28433005414e420d802a0a3a0f1c015049d078600a824c839b005412541c3802a08a20d0c0150435066e00a8218830b005410640b1802a02c20c0c01503c505d600a81e082cb00540e6415f802a070a0aec0150341056e00a819a82b300540c24151802a0602089c01502e903e600a8164813300540a8406b802a03e202bc01500ad009e00a8026804b17648ef401d824a04a4711401589be00740ac815d00d6044c1a481ff270e17ec17485510a92056c06b81c10bc20f8410e8761003a05640ae806b03fe4e1c04c81df002a00940af80f1012a0acc2b38ee11df63bcc2438c8c843b0fd4089c14d022507ae37b8d0082cf0d7c45d41059a222f72019c7c72365008e0e58222803b155c2a48275003a037406d80d504e2099c12d8105004600cc31640238482056c0ac84490046059c4b68943121e248419a83510702))) (q (q (ReplayFast.packedGroup 6 0xd4c530472984ea471a37cc35106aa0d4c5314685a3b600cc234935d0bfa1a12347c87f07a6146c05e845f10e210ac0a885d710c51a16019846d098e28fa325c34f13d117f61e9851b017a378c22f90390856054404284150836012434280de8b8722dc3f38c4f259a49646bc86d90c6a03ec05485fc851f27cc019828f08d227c2147c527051e053a247c51b07a64d0c37b848f0c9647741ef847f21de01c432985c910c60ee605a8026851f36dc019839b07720a3c753439b87a61764766839b0d1e104c06988eb0afe1a6a2c1c46d13f513de28d883e8737147c1e985d908be0e6c92244e381f602a406043b9877212fc5ab43b98a3e11a42368b51017a0f4c4448de308be169c271428f817a23f210ac6c50d7e068439642138d8a0a3a060c3d323ee170a019d1db09ee02f460c80c100662234109890d17ce2722109c0bd138e08a460c89bb066e24345e089c2818313dc0608729042a02f460c833709f6084c4d885b9143d085639480c109ee02f460c803317324cf41098a48818313dc05e8c1900662e643948215066e131c1dc8213148e09bc41e80c111290ee65cc80bd18320ee4285852b10de1f1c48743b9877212fc5dc43b986a2091c37c85ff11f108563948033173213dc05e858304de08545cc80bd18320ee45df82130666276a10ac5270f723b2c7de8215271629222c1c72900662e645208f67177d0ee605e90fd077211846f183db0b050ee687e826f0c920ee40d0882b02ba173c1df80c10d351ca601984f7017a1fb426388511d4e07ac31a8aa5113a1ca426284bf11fa2db244ecaa51185214629382290f7e082431a84bf176a1ca45cb47ed897e28a237ec2b30be61bf23e7c4bf098e2eea27bc4f7136d19164ff8a010a16267c3e789f289ef13dc05e803316b228041af8cb10c6a378c9d645838b0620aa27bc0bd1b6e3a9c55288fd275908a65ee864d01823092019c033122213dc32280bd18324eac4e4850b137613e411489990a560cd46744229817a30644da82291386314c43787c7120e4104363824105fe05ac64f889d05621e1e140809f01e119164848033922213dc3aa80bd183219143c380330f4623ec9b980f31e3a1fb410983350666266a3f6c85101da2772019d3770a161fb427c89a3006628623f6cf67121626aa3c3c4f7122219149bb93730a1608a405e8c1906a23d9c9c5852b13d221bc3e3923d2082275c10a82ff1d7d191627b8351122219142638a47135a286c285833504861fb2322c0bd1832147c48884f70f0e18742638a47143613e4109938b066618d44ec8f2d08c247fc32283db04451e1e2638a47147e1e1c50d4213a7164e3431a8213042a11840c48eb49227131c4d6491184d2241625f84c7144d13de4db84f7122202f460c891313e6277c500899f139613e41ab87490a16072c19c827b120a36dc29587a310ce37440a24913817a24444f984f9120a36dc3d188fa89ef24446db84f704531e8c11444f789ee2412488c2691b6d243e4878a41197a27a2487c24715de41044f6490d938e32f44da490b866a090c9c64909898e2712483c9b5074226ca482c9fb1ece2802480c6150db9122619a84888b730cdc2dc48ff8f8e300a47ec3d3119523ee5f190fd20ee18540d08f2c81830f4c05e80c121ea218a47cc4bf173523de56a85ff15ad1b2687e86c900ad23d628d91d091e70624850864908c1221e8a482ca8daf4cf444386d68d1f17643478ecc8e5b1afc36281c289d71cb4275404783a6011a478c8e10d3506560c48195273904ee05480fb027523ae02183c4832b06240ca48db8dfe236a444c3d323ee2222421c0570ffe210a444c3d30a36378c4528f771111239e2eb88ea8e1b1904473436786ce3aea1e8c59507a2461c4b742cf8e0a1c3416747118e2212a2477c08d03fd23b62f4859f0cfa1982475c41711d3220c0e048e786d20ba2472c4c7097e2e5a445c1d71afd1bee1b486fa850f438c56f4191a5f21d9a023c191008e47e41974047850e064c02342cf859e222a471c74f188d174e8f7810b0c1a10ac2e948e18aea49aa46fc51d1efd23762a2906e8e2311f438848db8e161ed246cc9c5138e21944d948d58a363dfc385882d05710fb623e83ec8d27062434945c38a362294230845f1eee12b42e1870d1111234e28d84611eee460c25648a587a62292468c415119f106c02485d707891b7e08686de8d271a4c2d181c49197146c230845f23ba10a446543ed8e0a0fb2349c1c50d2606f2466c1c11ff24282465c5a72251231e1ff8c8c82df05bc0e048c5895211f489948c3897e2892184c7510c260c22460c4130836010c94748bb9fb6392a457c4bf16f119b67dd8673204619b481446738cd219cc81248a18bd632e244ec16b168e417a44ac51b0bb20f4c34c869b268619240ae4891863a417a444d3030cc11606102858103fd1aae3e5861289d713ac28d8b131112000419744eb89d61aac197488d89f613e457c488b9b5e015a444c6ab0946129c1ee909e910f0cec4ff488588120ff4727454985fe15221dcc649034220ac1dc858291031ad44fe487f84122fac38082b890eb11b47b3486b8d8e481c66a48638826010c20d47d183420f6c3e848618d92173c3a1485fa2ba43a2347c891018116b62d685a10835160e1de85830d1d21761e98d4890a7196415c86131a39) (ReplayFast.packedGroup 6 0xc34019825f01a610de1b291631329034e18f823d26ee0c7c019830d04be0d948b187b104be1d144f680fd098a37640698a0e806f02fc3288037034a1a62130c34304c2097c2ac861d03621a6a18fca890a6e0c34019831f08da131c21b446d84be11b46fd868c88db14341b28a4914820ec46298867208e1e1221bc4f9147e27ac23687e4863f143429b8033086e219c82390e3253e0c7a24cc0bf002910de28684f90a56126421b453780661f5c34684c5098e1264506431f898e27aa186c30d0b7e00cc11e825f0a6e265c4c8850b08da31bc749831f00d225f229bc23d0a1a1eec428904721c621a417b8ff7148614dc4d8486993d214dc4ce485190ce22a4629875f13551eee286823d06ca074c034884d14861eec4ee484d8a1a4c944338c531185200e17b8dca861b16fc019825f10060c34420c4bf13150c363d8823d09f21434186852b098a4ddc1b0884d10810c364338869208e22ac871875f133a0c344d8474584be0d943a2831525d516fe01988511112131c9518a3f132616fc4d6488990a200cc2638889148e142c51f85371359222627c8a47147e264c2368bf290a300cc42887d78a3a1f5a43fc0bf2521214626380331006291c4c989ad06c22142401c36503a64baa383c60320951bc63028bc68d0b14741b487890e0e1c0440182770de2044c342883d8aee1a6a386c1a10d2d157604181c08927147443f8c28850f0d7c3a48afe806700cc09dc4bf1425034e31a88d680672234019855d112a157401982770926077c09d846901a6052414387b1113a2bc452c884c850f077c44485c31156131c143455d806609dc24981df027611a4069855d018a1c343d8889d14211c36062870d02921d7c4549047115e265c286835d107a04fa457c4c71721157601982770926077c09d846901a60d7c0a4855d0f622134507889d87a6176487086ed23d12136285875f115222ac45985c3092e21322aec14906be1574428c50b0ebe22a445588b30b86125c4284895818a2722249c493111b04ec431c46d1185124e019813b092600cc13b813b108311a442084bf134921063d88895275d1c360628a488abb12642638b8e8933142c2ae44938926031434644938292131c285877108d21c345064287960e1d7c54d413b850e04ec4448032850f00cc143823d027612640a484f9092614ac28589968927219c45989970a160d7c24b4287827622bc019413b827600cc11e884109f214342958867208e124c069886305ee0d8c27c850d0a56219c446827f1b96272209dc84109f214342958867208e124c24c828709f2227438583b107a623f409d84a8913b13e4286852b10ce411c44e8d7909c64962384c3d30e11218e28690e31369210642084988927126406980330926218c44444938066034c24c886304ee13e4460823d0f62124c0a484bf1515230601980d30932218c457c149151121fe43f86f090c709dc27c850d0a56219c459884110c608f43d888d70c6a4b344e448639082218c062889d898e2c22431c84109f214342958867208e218c143c50d098e0a1a431c8671166313c36c904724b203ec8ba8862908313e4286852b10ce411c1ae8841107b04f405480fb248914a617d863e893314a40198499111114a6019928b093208f44e48499107a13e4286852b0a52219a41ec4f90a1a14ac43388b3189e1b64823925901f600cc069928b093220f48ba888d8a1a270c4e387bb136520f641e8889829225fa41ec23d09f21434295886710d2411c455883d16161d7c8718a9d04da2b8241ec4f90f6209dc286852b10ce0c34294d047207e26d2186c36305ee0c341898dca893300cc945823d09f2126427c883d1ece14a224cc23d0f6209dc24c88890292131454048898f6209dc1af8cb10c6a46d224cc83d0a1a126429548878c32347243fc2770c3221d62e8869a8933219c24c8fbc90c721a445588d890a3131c2628a7c907f03440e2481580ee045a18fc33b1301034e019831f01a609dc3d585db06021a6c37689010e81123e35f805681a7034c945431f81a60c7c27c8529107a21d4262848e8a531314457443788d211b42638b8882f701ac3ff82050406075c046817b00ad0a3e8a4916081a70a3c069828f063e0f4c41580d10bbe106a147c31f086e0a3c294870d8d1a15762ae8a88886f0f4c18f84f9051e10dc3468a890e12219a249c35f0926471a384c8b3208e146c97a9259189e13a438445fd8132356218fc033047a4a2c0198795063e22941e982a701aa14743ca88031bf640ec06888e6851f0524019c527029e00cc2fe839b051e131450143d180b60f4223bc2ff08ed0a3e216828e8df7460444346f18f3e1c32339c6750ce50a9e37d92c085370a9c14d468f8f1e20520cdc5210335008e12280228cf71ebc33d456d869215b22ccc7970b311a163d586f08967074c25944858e4e12120dac36b036904d61a2813484271e3c10945fd851e2392019c033051e17f4501846f143117f68ed85fd017a20ac05e83d311961a3a247c4bf15d90a3e147803308d24eba147c68500660a3c41f848f10a20f4c0438ecc81a70f4c2ec841310c60f142bf88c11d9a1e8c241869b01a62292428c6f908da20ac05488510a1a04fc25f87eb117a125c5dc4851897e2a1a41fc39b107e1bdc05e83de907f02f4415cde31112169c1ef472d86a2)) (q (ReplayFast.packedGroup 6 0x162c1fc460f891e02f4291863687f30fe430788348c6f473c37d86328c1f092451e89c105da279a2c5c58b0a0e14e4759874d0c1e02f4134460f86ea0f022c5c0c9142d14e675980c9142e141c29c82a5817630642918c310846118c08781090c66093485a80c3215a0edc152456d947a28b461e8a388a733acc0648a170a0e14e41b680bd0a4647bc2118463021e0424319824d0df6468a29cceb32576202451c448f868e4e5c29c444b8846034a20fc4f3093618ca200c3710a0e1d341e0c52307810fe696c91b287bf2f1484a8b02878304c421180bd23de13cc4078f7681a7212c28d92230c661bec1ee80d283c30d1c28e85070e9a108c134884b016a02e412680272346111c616804d0c1e013c0f082a307f21e343b0936084d31474283874d0846473c319884b071e0f74126844b185a0ae4151847d1baa238a11cc521017e4922069c24d2345032651b89a901a60cd4301824904d208e496c848f147a279c05e852306fa179c41a8837107628b442b87c505da27041b88a2301920f4c1e0845f08561832064c4fd1862044405e8a0908d6100433c841f0c6a03246aa43c187a602141ef83c10835133e82884c10db20f7c504448f866a28f44c7925713cd10062358400861b20d426791aa84730c341b6826901a610b43a6848f0176306411c834704fe1b1c179856d0ede21ac26b81468473092451e89d5145a0d549a3850f106a22cc11c448f866a11b64e08a3d0eee143c40f430d84d2034c548830d04fe0bcc51e898f091e46cc1b5905a861b09244c78a3d061a11b4247439ba0ba4d1a134c0d31d6609a451684b114450c361a989d50e1a28b2069ca3713521d9419a86030492034c96c837d10761f1451c85b725b20df441a88b313ce28f450486e31ed2179c3ba89c1061a28b2069ca390b161d944c782490c060cd40698837107620743e285b71412279c1cd89d50c6e02f41c7837523de14941e991d9114a117c32c81e1044610ac2ba857f02a2021420b439b8736288a40fc58d145907c619a81f08ecb162c3b28a389013163431b47658c6e16344c7470d903e301a141cdff0d7e1c320d6c323050606b236dca3d1b76263a347ca390c6f288c2578a2c8beb02e401345e786aa4d3a186c6350619123e4e08a371eda1ddc289898e83371e3c0cd442f83ae37da210c25503a60dcc1a48015019a02dc40990670b021f2c3ff81e3032610ba0f0c65303c20ae415186da853b0754956419b8d520d24494819b053a0c6c21090d5091e1d9a210c4d90c221ffc3b2868f0d59074621086370bea07442f341f1901207c2401d2cf0666200a404c8090911219e3cb91ac900723fc45f479f90063342130c7ab04c1124e3cf849282870d4413d81430911218e1a486230aee1dba428d00307fe3982142c1d306d60a12426c6b3200d20f63cc86f7089d1e163cc92ec87cf1bdc1f3470f8b9e015a360c27122c50b5e2a082d68c8f273c0768a1285af191c16b421b85e609fc09887850e1e075c6d386c1043506ae022917c8207040c07f8a68823f09dc2778dab0c3a37fc08f883d02c9031e1318651018d05662ed827505f21a6434d86ed0c2a056439d86bf035622e2401c7eb117a48a23f2ca5f0492292a3ddc24713551e16098870f05e605ac5a34745817e096c0c592ee8d732b245db465f84e24b2232dc9d301da2882325c0d510e119161a281d3220a1ae22c1c1d30d1115b666e82f30bda429c5a3423984b6062c11c93588ab312c4515452b8066142e25a87b289f309dc3d5834325910cb625a8a3082eb12d451a413582ea0cb409a447589f64a4a175c3b105d61efa09dc3531a31034e1bf80d3060900ce019813a88cf128439c42158c062da2069c2490c9500ce10a80d3006602ec23a40c98a3e03241ed846687370ce413d80ed258d05c60b881c6842b0854431803301a608542ac839b26ee0dc405d916901f6306427c850b06aa4e2c295863510ce21bc41087c70ada27a48d9899c8adb1914820817f04821062234d1690216044403584688ab3085406981490b06034c0a48a010066034c0a480bb183213e44ef90b90c6a0c349d6439b86e202ec12a839a88d30d240ff816d0ba50e6e8b4810b022201ac06f80830ba50856019856d0ab2196c23482150066034c2b690910cbe0e6c508465f81a64cf432f9307106e22ac3af839b141d197e06984bf07362ada32dc2150066034c05d8c1906e245a4848826326ee03ec27c850b06aa4e2c295863510ce21bc20c88210f8e05fc3228ea1133919161aa82c1060e4c1a10ac56d042a11a432245598f46098c2ac464581a605241cd8b4e842b00cc06981490ada42443228a010f46098c0a480bb183213e44ef90b90c6a426418a82151e5a1da2318c08701bd15b6069803306e202ec8b48111021618c42b6865b0cbe11a426391731419197e489868d066a13e428593b48cb7034c0a48db68adb01ac2b6463181a600cc0a485270f7242441318f6f0ca2076c34c86970ba218c22dfc3552365156632891b48a6f0be412d818b010e4ada236c6ff1761011e015804681a7034c8ed413585e604d221bc33713290ba61b9851d25ba195417487890e02196c1a487ff0de50c7e32f830d817e378a069c31f061a00cc069825f086e08f49bb8365109a0c8c8b1850d1482314c43390471006438c4f640d3863e) (q (ReplayFast.packedGroup 6 0x12b20c8c17b0a561fb421880a3017a148c31988c30c3e09bc22488870956037a0c2c0a30c3e1124055826f0d6248743dc85c50e561cc41c3805682f714ac05e8523239e05ec31a8185135e26c421889aa830b0d442448835116615545248475148505ee05e915902f626b426284b513420e744d3417b8c9218d41a88489106a22cc2aa8a47096a28d417390fd0342173c17f827502e6464a0b2c12f01fa1e0409c8211041e4af20acc7970c9e1a620aac33b0e8e2e7a091c1dd06960cba08fc11f110a214208fc3f70806101472841019cc20fc472c40ef80f20462014c1231e31005601480c90029007600e8ed3024e384a046c09f1a090056014801502d6099c53786c705fe2d1c82f82ff196a1e1c64f40418b4e015a00ac02900820234130814907f20104014808d002a03bc5868b2b14ce2f54597879505d22c9c2578b2281df005408f8101011900560148041011a10841b281d304d6005405b832106920a1451e87cb02f6064c855898e811b00a4020826b011a1e9c35483f90c3a0a0a046c041011a03bc4ea802902aa052408fc11f147905566d584d706921eac30e81911bfe09ac2498f8506d2424a077c08d008203bc0aa8b0d16522cbc0a483df14cd0556046804102aa052408f415581de28f208fc15913cd03be6da8040811b010404687ab005209ac1a492c8811b01040a4811f0119030600880ee811b28e451b89c1131e28f46ee85130c7228b46538dd9117a03ec3f58d7901520304046411f805201043ca811f044901060208165162200a412a81d302aa2cdc0808b65029e44d405d837108d22d820b2c9d5005201040aa89e704aa074c0a780bb06e208d40bf912706dd055601491f3002904069518028808327e44ea802902ca010430e826f0f464384046404182ca01049098029033628f43a4871b066634c451b89c1131e48f43bb8639048e02f441a883709a2143c459880b104220740aa877513ce285c516869d0dce1ba40e881cf061609ec1998755052e0a4c2b8853f0f921f7c44d86bd099e040415f80ad044105960c280410606053c698923d106a00a4185826f01e63bc464b8c9313820ccc05e8ead041e05920c2c041146e2704909898f0666091c87f8835060603cc1858f070f7a35a477380f3048e0c2c7788c93192e0ccc69880d51d5a085c0b2c14504f6279a046ca2309822822020c165242600a430e8349131e0db413780bd054e043c084806b0406081406f8041011905964fc921302ca28dc4e08771048e0c1441a88b3212a0614533858d164d0616199846d131d05965378f7b1479044e123821e8193028c3134029819229bc3d1802914462f8c30a86090d8e12c451690fd0dba044c2e282ff0e750286131865122a5009630d87a30a0e120c35f9271191e46c40d080a1004a1a420a1c5070f46186c24186bf1bda0c4493884ef02be44bc02b413781664bf2095c84b049900a64d489d5019200a413b8149025604dc0b287ab147a050c1a192e9138105961a192e0826f04ac0648029029204dc0c289d502b32c144c74143a6a60a1c3f3903f131d04de3d586850d1d04ae0ac89e6805326a401489d480fb025406f402993f203240ac814f0286279c13d834f061603cc3d181370672198c51184011382059405d83710db6285c3a484fd0bb612c4516916901f60e6c03e881d10ae0b5c14b829309a6329462686af03ce079423384390052327203ec2630f461f84411812b058a0b04260807d0db205fc50487390832438420d86c50d7e0b2a1cdc27b069e0e6c32186af0db21ce2200c3390396090c244883704ea322a0a1c30301e60c2c6498c9713ce0d3c13d81431382098c6dd8ef105ae20dc98a8a3c85af0ce440e92c50f8106165d984c31789056606484f902b105963d182630a0e186c93884d5090505660ac887f01910566064815902ca06144fc42a7817a47ba0c2ca3906aa3db40a7837f106a22cc93381850b1a2b320c2c14f13821dc4121858d0ad905663d1815882cb032451e82750f2213bc16b814f17d61c0c0b2811310e903260648a3681a7141c30740c981a60524064416786e202ec09885231862108c20f83c081a726a44c7814f054e059c12f836501a61e9c7404167854e06140a780d30f4e0bf48c690770a0e152c8a88a3d1382091431c82711f45034e069816708010f7e81f87eb117a2f549678b02854f1004069814f044a1e9c0b3ca3917aa279a069c14f01a64a7c20040d3829e061420082a706c61b040b3880d01a5059e8b78ddd208a0f7a069c5070e9a144c4e08a2d0846072c31c851b01a6059a153c14f054e10041b186c114720bbc13f83631bba372c44989c1048a144c4e08a17145a072c31c86030b6e37640b384e3141110060c28a3c854f053c0c282a7253e28f21fcc7a704490a9e0a7822507260e444ea80f306162034778420d81fe3762069c0a901a5061610680c907f210043ca8347030a2264153876704e214a2200c0c90ad203241fc820d06d21b041b48795068e148496081850f12194c3b387150c590fe6106834701921e5432f40c9819227e2106c0c91b6a27e2064ca37135203241bc874d1d6604c429c83f90176162c50b85070c6e123c31084010a3e108c91184f308fa083231bd2d906e202ec51e89e713aa44d48d98a2d106a45a441080fb099e288a1fcc5391eda) (ReplayFast.packedGroup 6 0x2f7a234c025152d119e0128a5c88cb0094239445f804a28ea225c02508f110e601289e68863009459e442f804a28b2213c02514f51096012898e8843009453a441f804a2aa220cc02515a110060128a5087f3009455843df804a27e21e0c02514790e760128a16873700944ea4393804a288a1c6c02514710e1e012847086df00944e0435f804a2b9a1a1c025146d0c9e0128b8685db00945b742c9804a2e12149c025162d09ae46e832684d3144c24642578a260d4c07e925721c60c1c919421d932e4e9451a40338be6186400b803281631c2c058421b908a013426d42018a0a1e9429841ef8ea21d4c02b41e5a4ca1d6a0e8c3731ea1064e188922682eb09042e381e703d239fa0aec0251411056e95791ce8287028c640412392a22812082cfc31f6239041648fb4819f145c27940cb959218042ff8ac0814b18042ff8aaa808f074c1a2864502ee07fa012c4c5097e14ac01280470a15018608b821a808f09ac502403383a60dac3e5815b04ae074c1b587cb0686064c023815d040100960658025029214ac030835f004a02949d486350aaa22fc3e384bf05d9009642080cb004a14ac25a84c7097e289c510839d04d1009601280610066033c25f84c709f612d43aa8a27144a288431c8f670b86376423788ab01f603f450286d50525009608287ed0a5600944824105896a1ecc3f6851b0a56073c211874d0a0e074442580b5049a009c85684bf098a0edc502406180c24dda058c625094d02ae3ff912c80c30e1c01980cf0162041429581e5016214ac08281430f2e0a341b7874f071a04c41ba8c1d109e4a345f580610c8202ac0914105871a0414925852a820b0e34082852b016202f410e935b02ea12fc4de8a2506a207bc2b089a50be6028c25a91a314422294134c4c5140905d605e852b096a28a451984bb02e902c61c680b1097e12d429580bd04d22882082c36f020902c6295836f0a4e2ea41c6837501610e368ed836f86de0e1e11c852a84a7074c129834112060c5c355436f80660dbc25a89d3047a24121b7c4b5120a052411e879b131a14342908d650ade20a44f2428b825e0a2a1a1c25720e509e631a8278867303e434b869b0c821c3a050c651014202fc9d0432d81da27d2030c1810c960182187c6f5225d0bb698a89f482472d2c073812285d3173c34d42e7813617d2089c35102250b5e5d4868e853b15342fe429786a60a5a0e7c0b9039d00ce14680328137026c14e42d38a36172a0f7c24703dd0b3e16982ce859713fc66942c589be000a161c24505d90afe2be86ce842b181410a42a58c022e9214bc36106ba2ba2149c9ed18f2278a0f2c79704c6193c44786ef03c90a2e13d830f19a10a1e0e687e4850b3f8c0f38f9e8507286c3af89ac830b0a0c4f6415f830a057a141ca331882292212ac8f7158d083e44089f4816f47742d590e481271d3c1b98d93068a09540518093062e1a1a049c34503a609540518093041e08142c080b7004d09ce21285c8835b0d54949409da0924222049c1d90166109c04e8092816f02dc0d6426f849a0022135c0bf0a6507ae05d837122d20444085860d049a07aa0b8c08302e109862e685d700ad08863a7874d0f69086e38884a4841f09540e983452299059e152816683d707648734033896a00ca0d0c74f0a4211920c8d0a5071a0e4c79f417b8962262a019c0330f6501862e786170d3500ce0f5803302f6018413b80cb06ba064410782fd21fa1ec4430813f83420792030c0cb27620d7401980610a1a14cc054813f0fd622f424b9376841f00cc286868d2516139c299406180660d74286823d00c24a2c2998607015204fc3f388ab041e244c13580a310a61c04416420f8a9e230a030c0330a36018411e87ce83d7029442041e58d2e1a642e280f883230cfc0c841e18c9a1a62029d0fd0f2e1bdc2cc80530c821b2402b85cf0e71075e051820283ab02d422f41d18a361d3428382690895073e28d92d2839b0734123824314a5073653b82451499066e28e88668157187c13790e10155064617d8273227105ee05291da82bf266412489c2816302c42de40a5814a0524082c4bf13e9034e31a93a8819f12fc4e840a58a56029406784b513a5033e05e8533098a2732055c0a30c3e4e1405540a5814a032e25f89bc814b131c05240b18a4a0dd405e8633054e14cc1e140a5816214ac05280cb065a078405240cb868e1e3c145852a814b14ac069810506f2149c05287bf17522fac10485a701461c04309895c814b1fb406584fb04360d4405284b5145d032e27d821b06ea0d440c884fb13d232b40bd80ce814b091c065844d0d5e17cc051852506ea1d3c05e8423054e0a741e0842f0c66118c91b80a509b205e485a83b505860ae40af86ac8323091c065844d02f71abc2f980a3017a02942e940d3820a034c1a88a4509f626b49498a3e81a7034c1a88bab09f605ea0c2c2430f7505ee46184bf252626920bac533141d034e0f586f721fa196432982b90d920bfc2ea873e816302c40ba83790a4e034c2954175868e14ac283917f026202f429181cc816305ec1a881910a56291c0ba8a4909f6028c1bc85270a3e0b9c4f78cad019e17cc35780b1017a473c4158449014a45248ef40b1a1fa028c1a2826f1946221c19181d703aa1b7402b81850b52147c1a28205011a0c7430681510162))))) (q (q (q (ReplayFast.packedGroup 6 0x41cc06680b30b4e240c2c08253006633c212ccfbf0cce3f0211ac5050029018e17a806304b106d663c839282eb05d47ac40cf8a06108c067406383160dac12f87f7045e018a09bc1b5026e0b841644137855e053400a814904be3514177836b21f204dc3be823518d60c2618487b50e560712184c683038908d63be836b21f2005437f87b50d060714068803f046a0764312413784be09fc1778149055e053400a8d4523da04dc46d914a855f0cfc12f8d4504fe06d415782ef029a00541844137829a0054177833f0f6204dc1848258826f053400a827f04be0bbc8f68149067e0dac09b914b0c4a496c01f825905c212140e2430984fe3432164c2ef04fe311212ec25d0fb50a0e1418129024a382a141ce73024e3822135c7d926f5099646e826b077a047a12acf8d1ff60f447274239865a272a114ca0f13e228142c28a10843f0ef49af835a81a7034c5a941d785062912069d2db16a9030e16483270dc610c2046c6170fa203e2036c01508be02f460c8037073610e42c48392806f00dc02ec047068500de1148047068602f401b809b04ce30640a48015212205ac02e87b906de01b41b380c311da304c046860c818705ac1338d350aba035c448860c80db02f48488c190a3e06247bb819480bb176c17f8cf5197601b4479403780ba011c01b83431b8e0dba01bc0470686017405e8275006e037c041836f06e2030c306403784ea017405e801506de0dc4975865125fa0c8c18a936b114600da02ec14907be02f460c83c10472087c1058015267a05240eb88350872107c02e80d3073908e60e581d0843f05241ef80bd1832082c00a8471043e107c1ce421f802a05241ef80bd1832075c41a880b275218d410f824303a1075e2448418805b0cd4016837e82cf059c7e984031fa9059e1fe83f71fc1011e0a483df008e0dbc25a81d706a218040a4804702ce09540f1844c83af07440b3c167002a198c239804706de0d44249416782920f7c25a8337008e0dbc12390c1106e22ac05e852303ae0e4c2f98d6082b70bc41324047896a08e4239815b008e02ec1ce891f11621f1c65e84b30871011e618837104ce074c2f28077238a197404d85230176028c0eb8309008e0f042f9816706aa13d42b0839a82b707442398239017612d41e083550b7e4a4c41a84cb01ea22cc291815a88e705241ef4239896a052400a8663184208e495183df0cc611cc07a8b7111621f1c65e8438896b005422f44af8be64ee20ebc267014618cc06f9237081a075a253c989274a28521a2c34520c6113435786fc894b451c2528ff10ce23fba252d147094a19ac7f644a58cce451a24bcf39024e391a080c101080a100c1f58e5a8203040420483f3202d11a644182b30afe178a1fcc9fd079f12e44fb43bb81fe27da1afc3371a290a965d382a517690c3652089c3269a2892103c3490c22081a176ca3f145e0a9638d84b9147d03b64eb80ed14490a8687e83e70dee1d0439e857705710a6603588e084ab09541fc824708d10956122824906bd082671d83ff07e63eaa0f5c14b02b90746029897d029614d2029c53500a605344cf405383d614d402989b10f3207444d2405380a6266c289833306a614d491e813b09ba379c41a899d01f618d482388b31af2313c05486d9134a07442c289af0f5226ac3bb823f1331074629a84c3135a07444d880531336161436589af1936269a029c0531356144c29a886d267a1ddc09d89990eda26720e8c4c3135a014c4d583530a6a14648d681d1133a269c3c2899902be08244cd886d135e13fc22685ff19060442104c0fd060a0c347c541eb935a130c4d24053934a07ac4cf83530a6a082428a8053135a25444d7819b8f5214142984053841207ac4cf83530a6a1ebc37584d909ea14144d7933d0e8e09544d887730336014c4cc899d133603f413d81651f15095629a85150a26161462a813b133622a44ce82f30eb61bfc93242098962269a0e8c5350a321e648d6899d06b214449d29047106a15ac4d7886d13361de49a386d903a2057a0f5c14d0a69032e0658aca83c713fc1c9417384be0dba0a8c4230a2e22d437d8462828f140c8d841419c4a04a476a413184aa04c430182a482631bc45d141119346180450e410b93561c1c50c40d984f61aec1e7400b86ea0a9c0a38015045205243df8beb0922128406c8d69021611cc2a1838d1fea40847368f9909920c0c09491251e4a215415087d300163e02085c015045205243df8beb0942050428f863281b3005411481490f7e2fac250810b028204440a3870104120dd43a784910262078c12d80d9049a18c40f583bb09da057206cc0150f7e11cc2a18ff5204239b418183f3025205cc7928f81053200bc11780d91f31051e00a822902921efc1ba851f01ba03440418087028e054417681eb03b211cc2a1823503463fd2176c375028e1efc5f583c30c66107c1c684c905d9107e22f853506de16e41ef441988320fe465e841e82ef0d1419782bd02ee027c189449388be0e741b7834301ea18ea247c6730cda19bc33b903286270c4c86f41d78146112494381d688cb216c232447b87f611ea185c74d113e4e4a012c025061500560128014891b009425e447b804a11ea112c0250449120e0128a9088f300949a94475804a2d32239c025158511c601292d888df00946a0446d804a) (ReplayFast.packedGroup 6 0x9c075809902d610a44458cd681d708d44318015069242143d2879309ca053492386d30d461a94075811b09320bb41fc80f90247289c2588a3081f303e4080c4c3131503e625c89d3137e200c51a40e3802a08d41a480c7210a030c28b809b04ce1d3406680d701a6039c08283d70642009c07284f30852088c07940d3802a1e949238235007203e4431811e818f035c08080150f4a031c0fe81f50c46030c04d9247024604b408283d7004e039407180d2825b033407c412384ce00540a587610f4a1e4c2f980170c46030c0a6809b248e08d41a4874d1be603cc87480f1230a46241408177055a03e405f82d3059e0dda07cc03901f2047a063c0c7020308d48f38014818f005492380c30c461e9406382e700d604041eb8104820300e407c80d7023d03e68b085510bc1031e00a80c90c461e4c3d2876103ea491c1a4801b01f204043ff81230072035c06680c682470f54082c0d7082903e608280f8823b005492382ec820b035c6f9410185124cac90c82df0e2503e636f803901ae033408f826522c20a240e140e787aa442c2cf809681a7005430887930f4a1d8471680f30ffe327c40b829c818f047c453916108c1030e06480c30c460f12061c349002a032494784e48177004400982da816f00e428a91dd23a614c4068845d051e0caa059c4f7095a11fc17340ab8c6a486a050c617014203e2012c0f30c5e12340128f04814307bc9a2403d829601b401e8c30810b106c0808038807b052c0238343014200f45a5811d0296011c1a182630176371c32891f1014e18c201ec14b008e0d0c05585d904c602cc042803d1b6502ce0a580470686042406340ab82960b5a04bc417065600e2049c3a9007101f626c84e080bb049c76c405380a60052012c0250735014e3d183f4807300e4507815d00a6159450640538986281201cc15d007205344f840398072281c3aa905702ba360c02e403980a6284401c89e102ba052c3aa9057130e144c0498a0b0eee26e403e8a0d06aa0de4502822909fe273494989a104ce04d2049c15d00fa283401c89e10dfe052c4c3851500a628441bc87550f5e1bac11484d909ea273462a82f31152079203ec05314220d54091405382ba00e44f08319141a052c4c38353024500e6029803914160d3c03e8123141901f650284b1154a281a029c15d1422014c02ec14b130d014e3aa905724ad00e63aa905703d6261c01c9257142100e601c88371156014c4e68c791409014e0f5898700ba280c1a7807d0a76014a03ec15d0a06024c05189b9048e42b40a18a05124a4a1c27f83448073017450181eb130e0e845778039139a024c4dc405d869e14041ec9293048e268495189b8807342244d0400b834601f40d29313001500b61aa802c801701740cf82d500ee42840d1807d034a002c080811f1ec6126c04b806d22ba317c01c83bf238636ca01cc0391b8210145fe409783460694005810100fa126c08f82d50296457462f83bf0002033a005c2d5001601f40bf80fb012e052c07d817f05aa01f4005807700ba42840cc909f213a284404b889701662784055898724b21fa441282c705821b8c13d8b1a81570bec05b8a7114fa1b8c41c8331066e0cd41598a7f149e1b0c05540b7a4b21fa441282c704ae034a059c8970aca0bfc18080b314d62ccc5a185130ab502ce05982c1104e1fac92c898681670c1c13d8a65036a2c3a04bc06d084e0c9c218809708ea496406187e905fe20949658292812f109c19384310a2634e4871405d80fa16c42d780b6801701f416a805d0346002a02ec51d00ee35a40ca80e9022d002e03e82d500ba0bfc04b92a30296002a04bc05d05aa01dc03e851d05fe06640cf837305f60a343a781a522ba427408b8021026603a46c98159207608b43b590cf057a12841a3829f029e040420d80cd0be214bc07384f3012e150c21d85eb085a0a8c2af8101016604147be86770cde3c7c807812d206d04160018cf302d21fd4859884910f631f47fd900910e6400a059c101020a02cc0018ef5025a3eb2059c0b319e605a423287f2812f19b42478137012e122c0948b7b0e4638fa0acc74f06e6364c0998021029e1d3c06f80cf014d039e59f8b7916a22e241cc8b8a80bb01f402e851d05aa0da4690874f00ee0e441c492dd0f1240ec117865501ce1dec151832f22ba151a02ec07d05aa0c0c0ac82250b1e0172112c51d00ee045c07481950f0a053a03ec2d504a608940d181a5115a107416a8189033e097c1a1825d017e01f212fc2d5008e046a112c1a50346106c11282d503d6046a0acc1a505aa01dc3cb8199033e1a640ac88cc84a7052c08d4225834a068c08041db818a0d0a083c39b08721094083838c83b303141e041d38f36089209fc2e9027d05de1908176836b144c26e416786b204bc0a281c9254904de77b86711df100ce0a6803281673d7c7ae40979f8619ac7e54063916e22ac0da403380c61d14019406385ea0d9412f80b3072900ce17a818b002a018c09b825f0066025c3da85370e5606fc62c816702b9025e17a825f06ca018c1298323188a07640ed838b002a062c0198149026e165c0e992f301a207140de80970ba21c148ad817c83a7169c0e981bf0dc205f431291d484a7062c00a8bef2572034418441d38e561a0c3da40b3862a1a22019c06306ca097c1a081d3207a)) (q (ReplayFast.packedGroup 6 0x22a431e8d6d0eb10a1e143838d09860e4a143c2f705120a1c21742898bb61ec437f874083b30e3421c8bd503b10a1e25883928503011c138c43901fa10920c0cf97102905b628180db01aa3204616838f0c5505061ba804702e60d0c0c081410a8a05b2128c51701b60354128426d810e034a0a8c0d501b6054464042658622475a0acc67502b1098e2ca866f0411098622d808484bf3b240ff8ec284bb3a540ff8e9c832f39740cb8e64837f06fc1bd820284af095c0f5811f1c71095e71e80391f59082612b820884b301f4650425790b2084a12ac3910f7d094e0a6817284a3473c3408c80849f0f4c8d3424b95ee1ec4136854880831d0c3a080410d3108f63d886cd0cf643842f4804122c908c633f8606816311fc058422f906a49ea0b9c01508be05cc13a834282e705cc13883de82e705cc1c984ff04ce0d441184173808e0e4c27f8267048205cc1178467008e100400a86010842198c226846f1842120a117c267072613fc117835304634a4c0e8422f82e60f7a116c33d03a108a619a8d14844b1a048a14223a26e155a10fc57922c10106350804083ab145c0ea40e784ce039a03fc3e100fd084e1f0844a84130f841e6420787c20f2a102c3e10b8108061f0838680730ffc01c41ff87fa00e20fec4c9007107d61fd803883d7101401c41e587e600e20e6c3f10071070e1f78038836b0fac01c419f87d200e20ccc3e50071065e1f18038832b102401c4193880e00e20bcc403007105de1ac828a82db1e5c19c41698d060a3a058c51d0161059601b82ea818b03140e9408d8a3602320aec26705310566018847a82831e5c1874135846a088a096c49d0d4d048e11a9392823b21b400a40f986ae0592060c42f0296263200dc01b01810396122824915c90366517803781ca163c29e83e706321e6401b851d0dee047412080f3028214c4227850322ba048c55280f9251e00e495380d901da04b406b819325e2074426082c50d720fdc786412d825a04d206cc0e507ce050428e87990a62140c55280f9254e1bdc22783190b1e05e408b8021024600e48ae928f09ea00dc079811d048214f418e83110f0a08f406c820502b2035c32380d308d61cd47f541598482081406b873301a503662a180a70dae4bc40ac8247048a27fc11c8aad153e2a9c05280d882b309040e88249058a11ac57141419956039209bc59b024104d678483ff1c3104b620283f71c2d048e07287990dee177c39c858f0632113c8ae928f010e41ea08ec0e50b1e0c643cc8037047a1bdc41e8c8301f204748ae885f251e08e403e8f1d1e222c4c08fc3f70071047607c821301ca2a943c28037023a0c344eb40f981ca14f418d83e70f321bdc39c882f01f10476072853d0dee20f43cc8c83069a163c18c851d0d5e4574298807d251e13d4589906300721e2c2358fbd1fd603740db811e81cb039411e814e820b034438f40e5808e213c1a1403781ca08f401b814e81f3175415c40e585fe0392075c1cd050e295a072c79905410246260803880f7013c2c383c50056013c62f81970122161c25580df033201ec0ce824d088603ac07284572385039607280e9019103ae07c80b5891e19b40828258812300ac2c3804f033a317c0cb81991106024407584ab00f6116405a802701ca0322075c503087e116c34a84a506850246441802b009e317c0cc85870956065c0ce811d0122048c074845b01d6033c21f86950686123c6c54123809e01ec1dc40f78936127c21d4091809e03841258091053603da08ec23105ba0622082c66d0cd619c47e240f98d2a321c1a140eb81d21162041c0830102009a073c06b11dd03260a080b7824a049c70a409f824e231c7a04097812e04940948e26812f3b5c0938e1880a308d400a82670a2e025c04f816d040601443b0853080a300541a48267012e027c0b681ff063a093c12882070626080c04180c902960534923823524ee014410f8469016e039c26184b916420a9457d8b5b150a200c5d640e7802a025c04f8349046a014404182670192052c0b68203040e09440ff831d049e087c07580b787a64c4c13088ed07da45746a44051802a025c04f8349046a1da493b826702da07fc18e824f0106080c31180c90296491c02880f3168e0bc48ae80e7007202dc13285e10b4612a426480f881cf025c0418df301ce03e600a80eba4ee048a073c4c301d502662358038812f099c04c809701be021c07340eb89722882073c0150a2e0804061c039099213045134097802a145c10080d10186025c069c41d016f047c01c4097812e005428b80d30b46117427485a10b4a02dc06480d10152099c0a580c31956105425180390412039c075884d0d660952075c46b0cde2e7490b8a8281cf1054071c4b70071034e04c826711c2005406882e7062e030c923823506921d3442185e10902116420a40b7812e005428b8201016d025e06882e704ce026418b80c3002a145c11a83490e9a116c22a809709e623842cf8481108502de00a8517046a02dc29840c794ee03fc5b140b7802a1e4c06480d105ce02fc1338099062e030c92382350e9a031c08e8df308fe1b7c01c845904ca02da063c01505ce099c04c83170136491c11a874d0496039422c8d4905d9026606680e3002a08d41a480c7210a1394061809b04ce052c06b80d31be6039c082841d07ae) (q (ReplayFast.packedGroup 6 0x4c49d281d1208e1ae441a85be80f304742a180ff092201e417f8f3a80f3456c61c80e700f2452c2ef8d9b01a5039e8ad8846818b099c03640b382e602b4052811d04ce035406e80db01c602cc05ecc81044a321a059c4492116034c3f18272811b0294056811d04ce05cc0b68491004605cc052831902361e6405580ff04ce02b408e8543011a01a47a940ad814a099c059825b015a150c05e817304ce05442a140ad82e6036c64080ac817b13340b940ad84b60904055817304ce094c05280b3015a0d7c07f8491004601a405e8319023603cc11c8eda817b144414b8c070fd622f44fd8a01194e26da059c0a50aca05ca046c0ab04ce09049d28063011902b64ff86d11a2902ae011817a814b008c4c980a504a627f2052d3a5208e20d4052826721120742052c25304ce09045b3822915a50236823822e810709440b9407780ee406c732819f201102067f18e4903ea3f5a01dc003182a00ec727407780ee3ffc0e18e5480ef07d40cb4023829605ca006c335039618e43a48351236620d441b88b310160b0c4038775194e008c089859b09a2017c0a9920f0f821fec3fe869f22be02b4006808b04fa07c40f681630bee0e5a036c10b03a2180c088406984a6099c4ff80a51566180410a8a1880c70cd40e84047808e40340f58e56808f047c01c8e66807b2c4c16c8444806700941ef801508be0cdc01984391f8e01a441a804700da22cc1a1842f18820f0481a84b9071900ce012814f0066074404d817306da02f4153810f021201ac04180de806700941ef803307820d5400a81df00d200f41b7841f09120e7441a88b300da4ea4055842e8067005422f8033087200941ef806306de059401e842f19b21092031c025029e005422f8033087200941ef80470a4a0d0c433838d00c61222019c4b5006601a6012814e806700941ef803d06de090c1a7833500660e341be8063906e22ac03b4033804a0f7c01e836f04860cd42dc839d02820f042f38032804b009421c801502e6117c03181d100d20dbc01e8425011a0e3407e8bd5078202041ac9047104204e405483c901664bba046c06906de00f42128025087202341cd80fd06ca005422f8063045a07440b98e810f360f0490590d71bb222a421786350ebe02fc911839c811b01a41b7803d084a031493e83c10a260232062c025087209ec146806906de00f42128365002a117c031822d03a21d1c0b9838d020e10bc41883c10fae0d0c0b388a90cc90236012843904f601a41b7803d084a0d6423c8365002a117c031822d0e8e05cc07e90e30fce1fa43f587c1104a22f40e482c102fe08dc31a92cd06020f043cd803702363cfa034c025087201a41cd827b00c607440e58357002a117c1168747011a0e340a48479084a4cec80f88b7115240ac33281db07810236034839b002a117c031822d03a21d1c0128439011a0524212408d84f6072c1ab812f02ee4cec21787e7006e40fc1e0406982e600940a4842500d20e340468e810f621e6c1a183c105021642046c36907820c6c034838d05fa0524212833f00c607440e5801508be08b40b980250872435c15d842f11520a2487e875f06860e743d8808d027d01a60a4842500c607440e5801508be08b4012843900d20da41e082bb010322a403bd195072501a638d8149084a0cfc105806303a2005422f8173004a0bec1ca827103b20d0c1108601048a005c7d081910a8618fc315811b039e17b485440638292009421c8063071a10945ea83c100d24a8c1b74069804a09c4212843900c60e3400a845f0e8e01a41cd827b06761adc56e881b11520a54432875902c212bc07a406985f6018c212802503b2082c1c6843917aa0f041b48271068205cc1ca816b01021fa441280690c6a148403b878d253602ce36c8d3c810310e41c6820b02e605ac2128bd507820d6413890e319a204e4284842f015201dc94d81890302234a03bc0d7010e020443b81be80d30e3421c842517aa0f044128069010e07f2034c16b04e210e41c6817319764a6c0bf818922ee060416380111e7a1b64372877f016610ba031c34102e600940a4842504e2018c125806905fa0d0c1b7859107820da46574063804a0524138842508f2005422f874702e610e41cd827b0676018c1b7835702ae0f0407c903f0fce1fa43f583010f82209445e82c1259e05fc10b83431d72176c41f406380c60f040c681d280c7009421c803d084a0d641388365073609ec0b9903f0fd2209415a82c0806701b42174025802a0094019836e804b052422f82870686109403b839b004a0f0403192ce804b01dc17a80c503a20d0432f879b004901de1b182f5018a07441a0865f02e60524143842504fe327c0b5815500ee07248d4937f208501de06281d10682197c1b18149084a117c14382f504fe327c0aa879b071a0d7403b870b028901de13f82f5193e1abc0b5815b0682197c0b9836324aa0eb43c1810d00ee05fc0c788df00d6039c31a895d02e217cc953926103c614cc113875682ab0d0c1e087b50c7237643928720828b12e421740c585ea05cc0a4842506ba117c14383430e8e11e41b1833d048a072c062839b067e09fc14490471016372c0a28c07078210bc385827911bd03160e58343048a117c30081df084a0d7423c828d02aa3e8445b87e3259e0f04062838d057e37e2144c601100a) (ReplayFast.packedGroup 6 0x66406940c3837602f2019c0c3032a042c01980ad001a0364040869b0d3217cc31a80911316067c514809109ea0cdc8358a2a833f008c4fa419b8df2018c1bf4199834a00a2061c5db0185065e8ad80c8832b037406140958c5233c44504077812a01da0c7c8c5273906360c781790319063e0c781b5023e3ff20c7c18f200506467e981ff1fc1063e0cc9016831b07340ff8ffa831304f441a40418afa01020c0c1c500f6071a014c029023e07ac722417f809a1fe205ec17f036a02f20bfcfd303323f72019c19b0065051e0a3803282ef421c019417384b200ca0b8c23d006505b6111803282d70754019416985c600ca0b3c71d006505968d38032817702ec019407d80fa00ca0b1c44f0065033e067803282c315940194143828600ca0aec21b0065056e33d803282af1334019415589b600ca0a9c4e5006505462ab8032829f0f1c019414d916a00ca0a5c385006505263668032828b0e8c0194141863200ca09fd1e7006504f61cf8032826332ac019412f990e00ca095cc170065045664180328227320401941118f5a00ca087d1370065043628a80328217145c01941098f5200ca083c79d006503e628c803281eb1e4c01940dd8f5e00ca06dc79900650366298803281ab14bc01940cb8a5a00ca062c503006502f608f8fd0816739bc3378e668163120415c40ad829600ca055c3d3082502960528e211c55029609481271db9027e78581251e85027600a85e081370cdc1aa837f1bce20dc2658d96813307040c48084809706f40e2804b25bd02560f581b5023e3932049c01520e1023e0478dbf032a2fda047c1eb02f22fea046c353013a04f2020c6ed0081020e041811f03fe3eda041cfad02f23eba040c00d03c101ae04a80d280d310cc50c403b8366035c01d811f03763f5a01dc00d04060b140e8402d888204aa012c059245a25ba00dc02f00fd005600a801b004a3faa00ac575003600942bd85790bae005401481b903a2035c1624015807600b400a801b004a15e42e885d70baa01dc1ee800d01364a8c0ae8693002602c2016c02d007706e406b88e0805b009400d85790bae150403b939b092d005600a801b004a15d47f140158ba2175401680150f6900b6016801b004a15ec2bc85750aee17442eb85d50006051c7f38fd30052066424381b9034e3f747cf82850cd23f940b4845b04ca01a427280ca80533f4c01c8e46803715ec01281bb0af200ec001806b034a15d42bb85d70abe020401480831cc632a424387f51092006a041c039010301dc8028e4f1f1a32a40f387ef209a25bc803845b1d861d2c2cd809120160f0c04f407780ee393c0f28ffa80ef00e40cc8e588037006c1d9406b836e06ec2bc85d704ad01a613286f2805300e4732401b803615d404085d70126009403485ff0aee15d40918a28803700942bb85d10baa006c00a848d002a0954818401b8af6009400180810bae024c0dd85790aea15dc00d802900ee17fc301808301e601aa041cb2500a22a8a035c0a50522067c70c401b8036009404085d7036e06ec2ba85d500d210d4301806b08b603341c1406b81be053407983030dbe025c08a806b03a101a60dd8068803700942ba85d70a82020c0dd801b005340640cf8e628037229c9cd801b1e9600a47314083837600942eb85410106229c9cd801b012d020e2ea80830606020421a8603056e175c0d281b7037600942bd8003011e1fbc826808d019a02640cf8ee31c6502667638fb307563e42046ce0d033e3a6a041c5d70baa053411d40818ba2175c0498a2480d300e4731402d8ba2175c2ea802c804b175c2ea85d1004a00b604881fd176900960198575004a15e40a340258baa175c04c8a1b0bae07f2011c14d0049007e53980fd16690036034800d003e0202006c00d02e6008c02980d505ca007c034826703a2020c51a8a15005a28ca011c02300d2007c00681730482023428c87990632305c3b180d9142a0f646558a32811b01a400f8a21003e008c03487a104ce00340b982410aca07445178a3309fe1804226400d82e6007c034802304a6090413a825b001a27dc3e180ab137e02344c640ab803e0bb2046c5b3146a288465582cb1465020612989f6803f09d400f405580aa01fa03cc4ff0bf5007e06e80ad1be601e405680dd01a6007c39b8df3011a02ac1338543018a0202056c0ad09e210ac214825b01ba0354133808d0156150c00f802304a6232c0ee83d3016601e405e8fe303d6392205ec03705fe0be41a5837709d502ce04680ab018902b60b980d5223a0f4c03c803702e6035488e83d319720234055825b22920ef2055c17304ce140c21180d501b602f4223408d82e6007c3d2808c803f05cc28a8c170156141406e802304ce150c0368e6d024e04a47fa8f531e4a07e496191f51f023e6406a80db003e40b2055cc8902e502360468078814b3c4c148901a811b03540b983d3049e096c465407983fa003612989fd04ea28fc03c825b001901e613381d100f2008c19a808d148a17ec2658993027627aa046ccab02e501e60348a3104b605cc00683b10f26003412080230e5a198c133817302da01e2006c02304ce09040468a6114aa0034549408d948e0904182883511664b3c4e2407980c60e0441b88ab03ad01a613a84b901ba12c407180b3011a0294056811d0156008c133807900d2)))) (q (q (ReplayFast.packedGroup 6 0x20d4823880b027203ac0e8915512fd00460868060801304c400c805d00a247940d280150b3e06ec04e8011082a004c33091810bde00241e24013801a23446d94011846a042c0988111001a0f5c22d8451007e00443308057026a0994181815306522fba008c10b015a04c40888051001a18d432b801322b60114008801c8027154c11a805103ee029c98180210749004600880eb01fe00b406380e5155d00460758dd9005a2802004c2350e9a0034009801100920e943058009019613ca00cc0190366019a00cc59f00ba027401e8019110637ca00cc04b0b3e017404e8235007a02b4098800d00a247940888635002a06f400c80df015211540398233102623d40798153016e362c19880eb052e3764027c04f027100660668717019200640c5882a803300648ae83af022d012e11a859f00ba027401e80ad021a003402891e50e9a048c09a83470bde06f4425804b007e00640d59201022e0322025d03b2402318c6f9403d801a167c02e809d00a2479411a803d024604d41a381770bde021c02580cb064a0aac63181ab261e1052025c12311060aa40bb8235015a032420a80cb061604cc077403d801a0144056803d036615ec0ce817d0096065a01ec05123ca167c02e809d001a019c056811101e63c0c0648d8b22b600cc4238f011c2a102c0ac803c80cf01448f2800d01ae05d40e8405d8bbe0002029ca33132a0834524404fa08e20d49948a00808f03cc05680df008e034c042818100ea002402e800b0382013c4418c59005605bc08791a28057034c042818100160704015805303f607cc16682d102350176094805c80a7034c0428181001603dc474404780a638fc730804701be03cc70d80ed0cde09847344047808e071c0e0806f001638a2029c01b0046014c036804700cd01be07981251c3501b602980230036037c036806781e6386c0e381c106060b540928e2880a7008c07981290036019c06f805300db034c0428c591106116c90e40538036014a033c04700a7071c0e0830305aa0172023c0d318b2028c4414041820e1934394403d9c8a04a477f401b81ba006c2ec80808037006c00680dd21c21764020815a8037037400d807d007a003406e90e10036052431a85f3008e014c033806d013628a4035c4b11465019e4fa805f896227da023c0dd04ee0bdc870815b0afa05c200dc0dd0036176400690e1008e15fc0554047801a052405680dd21c2059c02980672279006e08580ad001a037487085d90296011c00d80d700d5006e06e8053001a006c0a4863500be019c0378a4914661e7c4ca406f81ba006c033805f001a052431a90e10be6008c037809b011205ec53940898f3e27da041c501143d01be06e801b00ce01b62ac8a3480cf003406e85d92622438410c816322ba0f14136405f801a03740a4863521c217cc011805313da27bc04d89de808f014c06e800d21c2052498c8c77227a1c642be8144808710a402b403f801a037a01dc10d01b100e6085845c805b00b4176403583d2074200dc00d0c3223c2001c05b0362000c0178ca90fe2006a019c23901da00b612481d0805319dc46440078b3a019c104400581ae044a000c001000e010c00280d702a90006003800d0052037c00080492456477c7b9814d025e151404780cf0d1610f408583dd005900a6066800d005201d4004845b0046001c08580bf08a6057401980c502260554009800109e64a5c1ed80a101ee11f400e86130122057c4fa4033800e00343ec826b26be02d401c4029819a001c0428579077a001c0428579029e044c08a821f0cfa167c2f4800f00ae03e406d81310256404a007c00d1b6623b2003c00f005200cc00380d103763afa019c0070066003408f81eb006a01dc12b8e1108b6394c33780398122289201ac11f0052001c06881bb1d7900a600380d30052047c0bc80d11d8900a6069800701a2097a003c007001f00cc03b80d30b4602740148737008d001e0368007001e00340dd8f9e801f01b40078007006a01b400380d7007206ec7f481951d1d00d601980930e561c9c0d9872f05623c7407181250cb602f42508f38800f003c036800d031a020c0cc8125032206bc001800703fe00d41e18f48800f00e480190c901ae1fec003825c806b01b40c881af0006003401c80830422017c0ff90270b36035c0c3825d0ff642cc735400f80da00e4054800d007e00ec0c6808300de003c1e180e1004e022401a81ff026e409a01ac03f031a01bc0708027011200e480185930241003e054806d007600340418039001e400c86481910ff6035c0d790b304ba4a24001400f815201b401d8039001a020c10881ff1e92064406b81af04ba000c0458035001e39aa036c0a9013e02bc01dc0c3007e00cc00685a31032027400a816101e203cc8c2822b0266033c04a847700da00ea057c09f007e05e408f80910072017c0068083042202b406b8e97011602bc874898b0fba3d0c40080fd0305027e0bc811f007200340cf818d0106027c1e1901101ae166c8b68e96833f047c0618039001a20640dd8eff1f3a049479b80d709423a347ec81958b3645b201cc1950072067c08f81791f1e06ec7c3419f80723e340ff8f9303763e2201cc19f1f1a00e4719419f823e07ac7184195832a067c0bc811f0346069c7ea419f832a069c0d1819083333c240ff8f16832b) (ReplayFast.packedGroup 6 0x402006c0ad0091002e056800b00922642005c0ad00a226540118985086e00144c48ccd11621f1c65e8aef1306160c4bf40058016008c002800d13ee008c0568985026228046ee816113f900360058023000a02b44c280010262159c50040058016008c00289fd098627d2002c00d0016008c4ff80050be603140a88a01002a22a488989f4802b008c00580ad027a2612006c00b004627fc00689f50d7600cc4e5400d8016008c012400b801a0014005861b0002006c2f98015003201ac35a802d0f9a1ad445491c914610056000800b000a08c4027400d801602b402480050be6000400580410036186c30f8063004602b41a9800d145229242588269007900366cc88108017002c056899106a6289400682ed147e25445208131005d003600580ad13220d4c062800102a2290c2588269145d002e01380050be600540058157001a130c5224017860a091c95189c6801b02b43e68079004222c40e882470f8e15ac951897e8017009c00a8663018a008c056800b0f6e00ec258803c801700040068087006641ec2ef801701e6316404281d1263e092400540178146000400680050be6005c05680870066177c31880f3010a011c03a802b012e19dc00e402d815a264a013c02701ea00b4000805102c202b40e88249060a20d401889930e12291a018c4c30029009e0628015004e058401d84c3146100b6028802700c602b43d0837f131a062451a4027896200560568027002a01444c5801303a1005601380ad002a262a013c0ad1316009c1a98001144228a409882691455009e056898b066e000400285f3144215ac41a8837208e22ac3ae84cb0b76339200cc023015a262c4fa8a21002b33645144005802a00140188a20800b008c00a89f5000a2894056802d131500560188019002a13fc0188035000a009c5198a41005b004c0a181d0804f00c401a800500a204c40e8802702c200b417640358046017a00ac031002900ce17f80568063031400091a3019a14ca017c00104d2290a014c5f900a2018a00ac015003312c40604015802a00040a383b5076e00140a181d1003200a401380ff145e00b60c485be805300540008147076a0edc0028019004e496482388350b7e12c451740279486004c51a401986a605b409882ed2526004c51940158002051c1da80c5004602b400689850216108c8d180cd0a66118c319804b0c6a0f5c6ec8015049a009c5004005828e000400680190d2a1a6c0848005081a0f4c05680490002006c020802308b600fc0518033005200d45104029804600b46c140058032001404240198002102c00c4027818a02c40d040138a2203fc046400f805e003c038814c801f00bc0a68013015a0464074800d005e005404280c5019a06840a7800f2345004e0098001005e0edc014922123ba03a40e7816b004d00be0098001008a02b400080e7000200a49108023002601f40568039010a15e42ef85dd0062235400487b6805300a406a8002805300a4026802f093a04340388085002615e400085ad03de02b440984f3108e45743828042805f00bc000404d805200040098045919e00fa014c14d010a004c2bc80010b5a07bc096800d00e200a201cc11b22f203a491040318002053c01c91dd005f02ec4234029802a033a012c20f13fd001e04380008007001c04280130af2000400680291fd63ef480e8003004900a60938011002600c40938011025202140098579000200340d2802f1dfa3c54777805b04c616740148675041100be8fa801280533c9c0148f24804b00047f5902d034a06c40148f95182a00948174007810a004c2bc800d1cce390c72f802f000e00040088065092a084c42c8206800f000404280130af20034721802f000e38d40d28031a3ea22ea003ce5f000e399a014c67d005100be7338663016619d47368029827e08d40628cf080233d340148f45022a00bc00880851e8e3d3c00680d11e6a11b47584011806200a47a2840d1e9e029401880291e8a011409f840d022a00440bf8e7d1ea619c40344045806200a47a2840d022a198c052804d18c600447aa8e7d0e46081443e885b0216080406c84330ff23d4a018c031022a00a40178f44806305e47a740298062003479a800101ae39f4022840f00523d3a022c03101a20592018c00d1e6a38ac01881f5074e034c052883303623cbc57a85731cfa033475887d500a900be08580d9082215e4087804d014900462da80d31e9a011479881150b2638ac0c980cd18c620cc7588f550e46158c00890bf005e21e4797904d03521d2c79a404581a60114085807b01b204ac3fc81ab01e620cc00682f11996026202bc001010e177c00680d303020212027c10d0255012e1dd8984809305a40118985132a012c4c5804906aa2542025c0010082265a024c9930036000201ec03500bd007e081801e806b28c43d08951146500ce02f898b16b62d746ee8b5e805b08b499e89fe80430c1482987cc803305340629140802b04cc1374013882a01da008c59300b242fc8f5807e801700740058d8a801300242ee80008013006402e805123ca00542cf81bb013a002411a810d015a04c408880510e9a003431a8df307a6004c330882b0bde02a405c8813019a212c891801105e223d40a98331004203ec141801d006600d40938e1c804300844c2829704d2013a010c6f90336)) (q (ReplayFast.packedGroup 4 0x4ec4f6400f801600249d287eb117a004400981d100a2144400c80ad1492014c0c287770c6a4cbc4e340098032001c0b08a32800f001c00c8008800f008c00b80090eaa1edc00340098022005c0058023001242240e880510f6e29145248ddd000e28ca004c017106a0074004810d0016008c3db8a4900fa3152004c00900020f4c6f1885d01a2003a004c001000a00240439312803b002c41a9047274a22cc0088017015a0874518851317aa49646bc92a9259a4b3c4f280fb01521b6431a823f137d005e008800b000604c400e8a331b064e940319047106a005a00ec0030033004400280ad003220d441b90471156247c25340198ad6002a001c001063e000a008c00b004627ec1a98011147e00640988a4112a2289200cc02300220bb44fd800b06a600ba008c02313f600444eb80191486058452085851449006601b8a2f09622892008c011004627ec0058353006e00ba008c02313f6047452083370016360c5174007800e00041e9800f02e5003601180ad006e050406d801f02360042001c00107a6003400188cb01a2003c0c7885c8007001c00140158016159c000400d80020c7c1e983b10e16235446591dd0a8a0412005c0ad131600140118985131213f400581d1001a264425880c1002a264c01b8161132e06b44ca4015815a) (q (ReplayFast.packedGroup 3 0x246c18ddd005100260038001000601042618a21002a28aa003c0010006006c0208a47144e12c400a8a30800b0004001801b0082002c0118a0113fa377400a89f680070014011800713e6004400580ad0002000c500836104d227dc025916f1bba435c6ec85910fce27f44ef8635136e22ac0b0836b017e27fc84d875f03a1000e0038023001a27f41e78007001a000a003c011001600141a98007001200dc0078013143e020c2ff856100662772009c0150011003e003800902c200dc00a8a488013001c008800b0032002400981d100a2003c199803313b5003e008800b0012004c0e880510a220064003800f0282) (ReplayFast.packedGroup 0 0x50002000c020800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32708 : (runProg 6 (evenMask 217) (s32708,get4 s32708 0) p32708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [12] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [12] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [12] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h64 h72 h76 h78 h80 h84 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z7740 u64 64),(R u1 Z3 1)⟩,⟨Z1143,(R (R Z5147 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1834,Z6012,Z1834,Z1834⟩,⟨Z2749,(R Z6706 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3800,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u93 Z1286 93),Z5276,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z6170,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2870,(R Z6951 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u12 Z520 12),Z4314,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u84 Z1457 84),Z5574,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2337 45),Z6390,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3037,(R (R Z7240 u28 28) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z954,(R (R Z5060 u14 14) u78 78),Z954,Z954⟩,⟨(R (R Z1630 u16 16) u64 64),Z5776,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z6532 u28 28) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3246,(R Z7560 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7790 u64 64),(R u65 Z28 65)⟩,⟨Z1171,(R (R (R Z5172 u14 14) u78 78) u106 106),Z1171,Z1171⟩,⟨(R u45 Z1879 45),Z6054,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2777,(R Z6763 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z286 72),Z3857,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1347,Z5433,Z1347,Z1347⟩,⟨Z2235,Z6200,Z2235,Z2235⟩,⟨(R u113 Z2921 113),(R Z7012 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z564,Z4386,Z564,Z564⟩,⟨(R u93 Z1492 93),(R Z5632 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6426,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u44 Z3060 44),Z7283,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z5092 u14 14) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5809,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6568 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3300,(R Z7638 u28 28),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1201,(R (R Z5188 u14 14) u78 78),Z1201,Z1201⟩,⟨Z1968,Z6090,Z1968,Z1968⟩,⟨Z2815,Z6826,Z2815,Z2815⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4122 u14 14) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1381 u28 28),(R Z5474 u106 106),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6248,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2976,(R (R Z7127 u28 28) u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u80 Z755 80),Z4514,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),Z5669,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z6458,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3103 u108 108),(R Z7354 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u84 Z1038 84),(R (R Z5110 u14 14) u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1761,Z5864,Z1761,Z1761⟩,⟨(R Z2653 u20 20),(R Z6608 u104 104),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3317,Z7674,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1236,Z5232,Z1236,Z1236⟩,⟨(R (R u103 Z2026 103) u104 104),Z6132,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2835,(R Z6857 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4163 u14 14) u78 78) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z5531,Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6354,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3005,Z7203,Z3005,Z3005⟩⟩,⟨⟨Z883,Z4579,Z883,Z883⟩,⟨(R u29 Z1569 29),Z5738,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),(R Z6494 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3195,(R Z7511 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z1096,(R (R Z5128 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1818,Z5976,Z1818,Z1818⟩,⟨Z2675,Z6668,Z2675,Z2675⟩,⟨Z3433,(R (R Z7706 u28 28) u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R Z7745 u104 104),(R u1 Z8 1)⟩,⟨Z1147,(R (R Z5152 u14 14) u78 78),Z1147,Z1147⟩,⟨(R u44 Z1838 44),Z6020,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2762,Z6714,Z2762,Z2762⟩⟩,⟨⟨Z194,Z3813,Z194,Z194⟩,⟨(R u93 Z1299 93),(R Z5295 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2151 44),Z6184,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2877,(R Z6974 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z550,Z4330,Z550,Z550⟩,⟨(R u29 Z1473 29),Z5585,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R Z6398 u64 64),Z2382,Z2382⟩,⟨Z3043,(R Z7249 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5064 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1644 80),Z5783,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2574,(R Z6540 u104 104),Z2574,Z2574⟩,⟨Z3260,(R (R Z7580 u28 28) u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7808 u104 104),Z35⟩,⟨Z1181,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1181,Z1181⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6062,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2781,Z6773,Z2781,Z2781⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨Z1353,Z5449,Z1353,Z1353⟩,⟨(R Z2239 u108 108),Z6212,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7030 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4408,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1496 93),Z5643,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2440 44),Z6434,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3082,(R Z7291 u64 64),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z5097 u14 14) u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1723,(R Z5840 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2613 113),Z6580,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3304,(R (R Z7642 u28 28) u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1216,(R (R Z5192 u14 14) u78 78),Z1216,Z1216⟩,⟨(R Z1973 u104 104),(R Z6098 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2819 103),(R Z6834 u28 28),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4136 u14 14) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1385 u28 28),(R Z5490 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6260,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2987,(R Z7146 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4538,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1535 93),Z5695,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6470,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7371 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1042,(R (R Z5114 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1786 u39 39),Z5907,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2662,(R Z6616 u104 104),Z2662,Z2662⟩,⟨Z3341,(R Z7681 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1240 84),Z5247,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2041,(R Z6140 u104 104),Z2041,Z2041⟩,⟨Z2844,Z6870,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4171 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,Z5541,Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z6362,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3017,(R Z7219 u104 104),Z3017,Z3017⟩⟩,⟨⟨(R Z907 u20 20),Z4586,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),Z5748,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),(R (R Z6502 u28 28) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3206,(R Z7523 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z1111,(R (R Z5134 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1822,Z5984,Z1822,Z1822⟩,⟨(R u113 Z2708 113),Z6676,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3463,(R (R Z7710 u28 28) u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,Z7757,(R u65 Z19 65)⟩,⟨Z1154,(R (R Z5156 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1860,(R Z6028 u64 64),Z1860,Z1860⟩,⟨Z2769,Z6738,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),Z3825,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z5306,Z1327,Z1327⟩,⟨Z2189,Z6188,Z2189,Z2189⟩,⟨(R Z2887 u104 104),(R Z6987 u28 28),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z556,Z4336,Z556,Z556⟩,⟨(R u93 Z1484 93),Z5603,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R Z6406 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3047,(R Z7256 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z979,(R (R Z5069 u14 14) u78 78),Z979,Z979⟩,⟨(R u80 Z1651 80),Z5787,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2578 49),Z6552,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3292,(R Z7597 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R (R Z7816 u64 64) u104 104),(R u1 Z39 1)⟩,⟨Z1191,(R (R Z5180 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1937,(R Z6070 u104 104),Z1937,Z1937⟩,⟨Z2785,Z6808,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z328 72),Z3879,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1357,Z5459,Z1357,Z1357⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6222,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2949,(R Z7067 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4442 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z5652,Z1500,Z1500⟩,⟨(R (R Z2482 u104 104) u108 108),Z6442,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3089,(R Z7331 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z5101 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1736,(R Z5845 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z6588,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3308,Z7649,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,⟨(R u84 Z1228 84),Z5217,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2015 103),Z6106,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2823 103),Z6842,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4147 u14 14) u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1392,Z5501,Z1392,Z1392⟩,⟨(R u45 Z2305 45),Z6274,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2995 u106 106),(R Z7169 u64 64),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5713,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6478,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7390,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1791 u39 39),Z5942,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u84 Z2667 84),(R (R Z6625 u64 64) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3357,(R Z7688 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5258,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R Z2051 u39 39),Z6152,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2852,Z6884,Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4182 u14 14) u78 78),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u84 Z1441 84),Z5549,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2326 109),(R Z6370 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3028,(R Z7227 u28 28),Z3028,Z3028⟩⟩,⟨⟨(R u84 Z923 84),(R Z4662 u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1593 93),Z5757,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R Z6514 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3211,(R Z7541 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z1119,(R (R Z5138 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u44 Z1826 44),Z5992,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2731,(R Z6688 u64 64),Z2731,Z2731⟩,⟨Z3489,(R Z7723 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,(R Z7771 u104 104),(R u65 Z24 65)⟩,⟨Z1161,(R (R Z5161 u14 14) u78 78),Z1161,Z1161⟩,⟨(R Z1868 u108 108),Z6046,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2773,(R Z6756 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R Z270 u8 8),Z3830,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1336,Z5427,Z1336,Z1336⟩,⟨Z2209,(R Z6192 u28 28),Z2209,Z2209⟩,⟨(R Z2891 u104 104),(R Z7000 u64 64),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z560 u76 76),Z4362,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),Z5613,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z6414,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3051,(R Z7267 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z5088 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5800 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6560,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3296,(R Z7626 u64 64),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z7844,(R u1 Z44 1)⟩,⟨Z1197,(R (R Z5184 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1948,Z6082,Z1948,Z1948⟩,⟨Z2796,Z6819,Z2796,Z2796⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3883,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1375,Z5469,Z1375,Z1375⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6238,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2962,(R Z7107 u28 28),Z2962,Z2962⟩⟩,⟨⟨(R Z745 u16 16),Z4462,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5665 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),(R Z6450 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3099 u108 108),(R (R Z7345 u28 28) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z5105 u14 14) u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1754,(R Z5849 u106 106),Z1754,Z1754⟩,⟨Z2649,Z6596,Z2649,Z2649⟩,⟨Z3313,(R Z7662 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1232 84),Z5225,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2021 103),Z6122,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),(R Z6848 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4154 u14 14) u78 78),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1396,Z5512,Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z6288,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z7182,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4574,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5723,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z6486,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3180 u64 64),(R Z7501 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5124 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z5958,Z1799,Z1799⟩,⟨Z2671,Z6658,Z2671,Z2671⟩,⟨Z3382,(R Z7695 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R Z5270 u106 106),Z1254,Z1254⟩,⟨(R (R Z2055 u8 8) u39 39),Z6162,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2864 u64 64),Z6913,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4198,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u84 Z1448 84),Z5557,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2331 45),Z6382,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3032,Z7233,Z3032,Z3032⟩⟩,⟨⟨Z927,Z4722,Z927,Z927⟩,⟨Z1606,(R Z5770 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R Z6522 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3235 u64 64),(R (R Z7545 u64 64) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1134,(R (R Z5143 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1830,(R Z6000 u104 104),Z1830,Z1830⟩,⟨Z2742,Z6696,Z2742,Z2742⟩,⟨Z3498,(R (R Z7731 u28 28) u64 64),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z7742 u104 104),(R u1 Z4 1)⟩,⟨Z1144,(R (R Z5148 u14 14) u78 78),Z1144,Z1144⟩,⟨(R u44 Z1835 44),Z6014,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2750,(R Z6708 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3801,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u93 Z1287 93),Z5279,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),Z6178,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2871,(R Z6958 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u12 Z522 12),Z4316,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1462 u76 76),Z5578,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2357 109),Z6392,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3038,(R Z7243 u28 28),Z3038,Z3038⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5061 u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5777,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),Z6534,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3255,(R Z7567 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R Z7803 u104 104),(R u65 Z29 65)⟩,⟨Z1172,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1172,Z1172⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6056,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2778,Z6767,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z289 72),Z3861,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1348,(R Z5436 u106 106),Z1348,Z1348⟩,⟨(R Z2236 u108 108),(R Z6202 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2927 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4388,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R Z5633 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6428,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u44 Z3066 44),Z7285,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z5093 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5813,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6570 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3301,(R Z7639 u28 28),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1203,(R (R Z5189 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1969,Z6092,Z1969,Z1969⟩,⟨(R u103 Z2816 103),(R Z6828 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4123 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1382 u28 28),Z5476,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6252 u28 28),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2979,(R Z7129 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z756 80),Z4518,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1530 93),Z5670,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z6460,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3104 u108 108),Z7356,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u84 Z1039 84),(R (R Z5111 u14 14) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1762 u106 106),Z5866,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2654 u20 20),(R Z6610 u104 104),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3328,Z7675,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u72 Z1237 72),Z5234,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6134,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2840,(R Z6858 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4166 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z5533,Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6356,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3006,(R Z7207 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z901,Z4580,Z901,Z901⟩,⟨(R u93 Z1580 93),Z5739,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R Z6496 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3199,(R (R Z7514 u28 28) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z1106,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1106,Z1106⟩,⟨Z1819,Z5978,Z1819,Z1819⟩,⟨Z2681,(R Z6670 u64 64),Z2681,Z2681⟩,⟨Z3434,(R (R Z7707 u28 28) u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R Z7746 u104 104),(R u1 Z11 1)⟩,⟨Z1148,(R (R Z5153 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1847,Z6022,Z1847,Z1847⟩,⟨Z2763,Z6715,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,(R Z5297 u106 106),Z1304,Z1304⟩,⟨(R u44 Z2152 44),Z6185,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2879,(R Z6981 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z551,Z4331,Z551,Z551⟩,⟨(R u29 Z1474 29),Z5586,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),(R Z6400 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3044,Z7251,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z967 84),(R (R (R Z5066 u14 14) u78 78) u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1648 80),Z5784,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2575,Z6546,Z2575,Z2575⟩,⟨Z3261,(R (R Z7587 u28 28) u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R Z7810 u104 104),(R u1 Z36 1)⟩,⟨Z1183,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1183,Z1183⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6064,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2782,(R Z6778 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z321 u8 8),Z3874,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1354,Z5455,Z1354,Z1354⟩,⟨(R Z2240 u108 108),Z6214,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2939 113),Z7039,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4410,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),Z5644,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6436,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3083,(R Z7309 u28 28),Z3083,Z3083⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z5098 u14 14) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1733,(R Z5841 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2614 113),Z6582,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3305,Z7643,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5208,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z1974 u104 104),(R Z6100 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2820,(R (R Z6838 u28 28) u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4138 u14 14) u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1386,(R Z5492 u106 106),Z1386,Z1386⟩,⟨(R u45 Z2297 45),(R Z6262 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,(R (R Z7151 u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4542,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1552 u78 78),Z5700,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2511 113),Z6472,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7372 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5116 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1787 u39 39),Z5930,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u84 Z2663 84),(R Z6618 u104 104),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3351,Z7682,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u72 Z1241 72),Z5248,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2042,Z6146,Z2042,Z2042⟩,⟨Z2846,Z6876,Z2846,Z2846⟩⟩,⟨⟨Z455,(R (R Z4174 u14 14) u78 78),Z455,Z455⟩,⟨Z1411,Z5542,Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z6364,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,Z7222,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z920 84),Z4587,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),Z5752,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R (R Z6504 u28 28) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3207,(R Z7530 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z1114,(R (R Z5135 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u44 Z1823 44),(R Z5986 u28 28),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2713 113),Z6680,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3465,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z7761,(R u65 Z21 65)⟩,⟨Z1155,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1155,Z1155⟩,⟨(R (R Z1865 u104 104) u108 108),Z6030,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2770,Z6752,Z2770,Z2770⟩⟩,⟨⟨Z244,Z3826,Z244,Z244⟩,⟨(R Z1328 u28 28),Z5311,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 Z2197 44),(R Z6189 u28 28),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2888,(R (R Z6991 u28 28) u64 64),Z2888,Z2888⟩⟩,⟨⟨Z557,(R Z4342 u106 106),Z557,Z557⟩,⟨(R u93 Z1485 93),Z5606,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R Z6408 u28 28),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3048,(R Z7257 u104 104),Z3048,Z3048⟩⟩,⟨⟨Z980,(R (R Z5070 u14 14) u78 78),Z980,Z980⟩,⟨(R u80 Z1652 80),Z5788,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2579 49),Z6554,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3293,(R Z7606 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7833,(R u1 Z41 1)⟩,⟨Z1193,(R (R Z5181 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1940,(R Z6072 u104 104),Z1940,Z1940⟩,⟨Z2786,(R Z6810 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z329 72),Z3880,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1358,Z5460,Z1358,Z1358⟩,⟨(R u44 Z2248 44),Z6226,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2953,(R Z7087 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4450,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5653,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3091,(R Z7332 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z5102 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1737,(R Z5846 u106 106),Z1737,Z1737⟩,⟨Z2626,Z6590,Z2626,Z2626⟩,⟨Z3309,(R Z7652 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨Z1229,Z5218,Z1229,Z1229⟩,⟨(R u103 Z2016 103),Z6114,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2827 103),Z6844,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4150 u14 14) u78 78),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1393,Z5503,Z1393,Z1393⟩,⟨(R u45 Z2310 45),Z6278,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2996 u106 106),Z7176,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4563 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5714,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6480,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7391 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),Z5946,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2668,(R (R Z6628 u64 64) u104 104),Z2668,Z2668⟩,⟨Z3359,(R (R Z7689 u28 28) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1245 84),Z5262,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6154,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2853,Z6901,Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4183 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1443,Z5550,Z1443,Z1443⟩,⟨(R u109 Z2328 109),(R Z6372 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3029,Z7228,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z924 84),(R Z4666 u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1594 93),Z5758,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R Z6516 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3232 u64 64),(R Z7542 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1128,(R (R Z5139 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u44 Z1827 44),Z5994,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2734,Z6690,Z2734,Z2734⟩,⟨Z3491,(R Z7725 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7773 u104 104),(R u65 Z25 65)⟩,⟨Z1165,(R (R Z5162 u14 14) u78 78),Z1165,Z1165⟩,⟨(R (R Z1869 u104 104) u108 108),Z6048,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2774,Z6758,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z276 72),Z3847,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1341,Z5428,Z1341,Z1341⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨(R Z2892 u104 104),(R Z7001 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z561 u76 76),Z4378,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),Z5614,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6416,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3052,(R Z7268 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z5089 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5801 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z6562,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3297,(R Z7629 u64 64),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z7846,(R u1 Z45 1)⟩,⟨Z1198,(R (R Z5185 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1956,Z6084,Z1956,Z1956⟩,⟨Z2802,Z6820,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z334 72),Z3884,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1376,Z5470,Z1376,Z1376⟩,⟨(R u44 Z2253 44),Z6242,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2965,(R Z7117 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z746 u16 16),Z4474,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),Z5666,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),(R Z6452 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3100,(R Z7348 u28 28),Z3100,Z3100⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z5106 u14 14) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1757,(R Z5850 u106 106),Z1757,Z1757⟩,⟨(R Z2650 u20 20),(R Z6598 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3314,(R Z7663 u104 104),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5229,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u103 Z2022 103),Z6124,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z6850,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z4155 u14 14) u78 78),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1402,Z5516,Z1402,Z1402⟩,⟨(R u109 Z2315 109),(R Z6292 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3000,Z7183,Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4575,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5732 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),Z6488,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3181 u64 64),(R Z7504 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),Z5960,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u84 Z2672 84),Z6660,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3385,(R (R Z7696 u28 28) u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),Z5272,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2056 u8 8),Z6164,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2866 u64 64),(R Z6921 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z512,Z4214,Z512,Z512⟩,⟨(R u84 Z1450 84),(R Z5566 u106 106),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2332 45),Z6384,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,Z7235,Z3033,Z3033⟩⟩,⟨⟨Z928,Z4726,Z928,Z928⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5771 u106 106),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2552 113),(R Z6524 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3237,Z7552,Z3237,Z3237⟩⟩,⟨⟨Z1139,(R (R Z5144 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1831,Z6006,Z1831,Z1831⟩,⟨Z2743,(R Z6698 u64 64),Z2743,Z2743⟩,⟨Z3500,(R Z7733 u104 104),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,(R Z7743 u104 104),(R u1 Z6 1)⟩,⟨Z1145,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1145,Z1145⟩,⟨(R u44 Z1836 44),Z6016,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2754,(R Z6710 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z180 72),Z3803,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1292 93),(R Z5292 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2147 44),Z6180,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2873,(R Z6970 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z524,Z4318,Z524,Z524⟩,⟨(R u29 Z1468 29),Z5579,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z6394,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3041,(R Z7245 u28 28),Z3041,Z3041⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z5062 u14 14) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5780,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),Z6536,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3258,(R Z7577 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7804 u104 104),(R u65 Z31 65)⟩,⟨Z1173,(R (R (R Z5174 u14 14) u78 78) u106 106),Z1173,Z1173⟩,⟨(R u109 Z1905 109),(R Z6058 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R Z6768 u28 28),Z2779,Z2779⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨Z1349,Z5441,Z1349,Z1349⟩,⟨(R Z2237 u108 108),Z6209,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2928 113),Z7027,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4394 u106 106),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1494 93),(R Z5636 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z6430,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3079,(R Z7286 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5816,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6572 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3302,(R Z7640 u28 28),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1205,(R (R Z5190 u14 14) u78 78),Z1205,Z1205⟩,⟨(R Z1971 u104 104),Z6094,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2817,(R Z6829 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4130 u14 14) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1383 u28 28),Z5477,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6254,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2983,Z7131,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z757 80),(R Z4527 u106 106),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1531 93),Z5671,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6462 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3105,(R Z7361 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u84 Z1040 84),(R (R Z5112 u14 14) u78 78),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1763 u106 106),Z5867,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2659,(R Z6612 u104 104),Z2659,Z2659⟩,⟨Z3335,Z7678,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1238 84),Z5237,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6136,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2841,(R Z6860 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4167 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z5536,Z1408,Z1408⟩,⟨(R u109 Z2320 109),(R Z6358 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3009,Z7211,Z3009,Z3009⟩⟩,⟨⟨(R Z905 u20 20),Z4582,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1581 93),Z5746,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R Z6498 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3201,(R Z7517 u28 28),Z3201,Z3201⟩⟩,⟨⟨Z1107,(R (R Z5132 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u44 Z1820 44),Z5980,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2682 49),(R Z6672 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3460,(R (R Z7708 u28 28) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R (R Z7747 u64 64) u104 104),(R u1 Z12 1)⟩,⟨Z1149,(R (R Z5154 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1848,Z6024,Z1848,Z1848⟩,⟨Z2764,(R Z6723 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),Z3821,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z5298,Z1307,Z1307⟩,⟨Z2156,Z6186,Z2156,Z2156⟩,⟨Z2881,(R Z6982 u28 28),Z2881,Z2881⟩⟩,⟨⟨Z554,Z4332,Z554,Z554⟩,⟨(R u29 Z1477 29),Z5593,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z6402,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3045,Z7252,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z5067 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u80 Z1649 80),Z5785,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2576 49),Z6548,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3263,(R Z7589 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R (R Z7811 u64 64) u104 104),(R u1 Z37 1)⟩,⟨Z1186,(R (R Z5178 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨Z2783,(R Z6798 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3875,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1355,(R Z5457 u106 106),Z1355,Z1355⟩,⟨Z2241,Z6218,Z2241,Z2241⟩,⟨Z2942,(R Z7042 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z618,Z4418,Z618,Z618⟩,⟨(R u93 Z1498 93),Z5645,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2471 80),Z6438,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3085,(R Z7312 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z5099 u14 14) u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1734,(R Z5842 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2615 113),Z6584,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3306,(R Z7644 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5211,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1975,Z6101,Z1975,Z1975⟩,⟨(R u103 Z2821 103),Z6839,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4142 u14 14) u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1389,Z5494,Z1389,Z1389⟩,⟨(R u45 Z2301 45),Z6270,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2993 u106 106),Z7165,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4551,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1553,Z5701,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6474,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7376 u64 64) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1788 u39 39),Z5935,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u84 Z2664 84),(R Z6620 u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3352,(R Z7684 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1242,Z5252,Z1242,Z1242⟩,⟨Z2044,Z6148,Z2044,Z2044⟩,⟨Z2847,(R Z6877 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4178 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1412,(R Z5544 u106 106),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z6366,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3023,Z7223,Z3023,Z3023⟩⟩,⟨⟨(R u84 Z921 84),Z4606,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1591 93),(R Z5754 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z6510 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3208,(R Z7531 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z1116,(R (R Z5136 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1824,(R Z5988 u28 28),Z1824,Z1824⟩,⟨(R u113 Z2714 113),Z6682,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3467,(R Z7718 u28 28),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R Z7762 u64 64),(R u65 Z22 65)⟩,⟨Z1158,(R (R Z5159 u14 14) u78 78),Z1158,Z1158⟩,⟨(R (R Z1866 u104 104) u108 108),Z6034,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2771,(R Z6753 u28 28),Z2771,Z2771⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨(R Z1329 u28 28),Z5421,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 Z2198 44),(R Z6190 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2889 u104 104),(R Z6993 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z558,Z4354,Z558,Z558⟩,⟨(R u93 Z1486 93),Z5611,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z6410,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3049,(R Z7264 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z988,(R (R Z5071 u14 14) u78 78),Z988,Z988⟩,⟨Z1654,(R Z5798 u106 106),Z1654,Z1654⟩,⟨(R u49 Z2587 49),Z6556,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3294,(R (R Z7611 u64 64) u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7835,(R u1 Z42 1)⟩,⟨Z1195,(R (R Z5182 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1943,Z6078,Z1943,Z1943⟩,⟨Z2787,(R Z6817 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3881,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1359,Z5464,Z1359,Z1359⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6228,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2958,(R Z7099 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4454,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5657,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),(R Z6446 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3093,(R Z7342 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z5103 u14 14) u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1750,(R Z5847 u106 106),Z1750,Z1750⟩,⟨Z2628,Z6592,Z2628,Z2628⟩,⟨Z3311,Z7657,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u72 Z1230 72),Z5219,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 Z2019 103),Z6118,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2828,Z6845,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R Z4151 u14 14) u78 78),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1394,Z5505,Z1394,Z1394⟩,⟨(R u45 Z2312 45),Z6280,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2997 u106 106),(R Z7177 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4568,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),Z5716,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6482,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3158,(R Z7396 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1797 103),Z5954,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u84 Z2669 84),Z6654,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3373,(R Z7691 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 (R u72 Z1246 72) 84),Z5263,(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6156,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2856,Z6904,Z2856,Z2856⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4186 u14 14) u78 78),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u84 Z1444 84),Z5555,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2329,Z6378,Z2329,Z2329⟩,⟨Z3030,(R Z7230 u104 104),Z3030,Z3030⟩⟩,⟨⟨(R u84 Z925 84),Z4694,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1595 93),(R Z5768 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),(R Z6518 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3233 u64 64),(R Z7543 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1131,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1131,Z1131⟩,⟨Z1828,Z5996,Z1828,Z1828⟩,⟨Z2737,Z6692,Z2737,Z2737⟩,⟨Z3495,(R (R Z7726 u28 28) u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R (R Z7775 u64 64) u104 104),(R u65 Z26 65)⟩,⟨Z1167,(R (R Z5163 u14 14) u78 78),Z1167,Z1167⟩,⟨(R (R Z1870 u104 104) u108 108),Z6050,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2775,Z6759,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z277 72),Z3854,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1345,Z5430,Z1345,Z1345⟩,⟨Z2231,Z6197,Z2231,Z2231⟩,⟨(R u49 Z2895 49),(R Z7010 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z562 u76 76),Z4382,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),Z5615,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z6418 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3054,(R (R Z7271 u64 64) u104 104),Z3054,Z3054⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z5090 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5806,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z6564,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3298,(R Z7633 u28 28),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R Z7848 u64 64),(R u65 Z62 65)⟩,⟨Z1199,(R (R Z5186 u14 14) u78 78),Z1199,Z1199⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨Z2809,(R Z6821 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3885,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1378,Z5471,Z1378,Z1378⟩,⟨(R u44 Z2254 44),Z6244,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2967,(R Z7118 u28 28),Z2967,Z2967⟩⟩,⟨⟨(R Z747 u16 16),Z4475,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),Z5667,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2501 49),Z6454,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R Z3101 u108 108),(R Z7349 u28 28),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u84 Z1036 84),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1759 u106 106),(R Z5851 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2651 u20 20),(R Z6600 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3315,(R (R Z7666 u64 64) u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1234 84),Z5230,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6128 u28 28),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6853,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z4156 u14 14) u78 78),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1403,Z5527,Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z6350,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3003,(R Z7187 u64 64),Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4576,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5735 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z6490 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3182 u64 64),Z7506,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1091,(R (R Z5126 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u103 Z1809 103),Z5962,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u84 Z2673 84),Z6662,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3388,(R (R Z7697 u28 28) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨Z1278,Z5274,Z1278,Z1278⟩,⟨(R u109 Z2121 109),(R Z6166 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R Z6931 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z518 12),Z4242,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1452,(R Z5567 u106 106),Z1452,Z1452⟩,⟨(R u45 Z2334 45),Z6386,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3034,(R Z7237 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z934,(R (R Z5058 u14 14) u78 78),Z934,Z934⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5772 u106 106),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6528 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3242,Z7553,Z3242,Z3242⟩⟩,⟨⟨Z1140,(R (R Z5145 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u44 Z1832 44),Z6008,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2747,(R Z6700 u64 64),Z2747,Z2747⟩,⟨Z3501,Z7735,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R Z7744 u104 104),(R u1 Z7 1)⟩,⟨Z1146,(R (R Z5151 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1837,Z6018,Z1837,Z1837⟩,⟨Z2757,(R Z6712 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3811,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u93 Z1293 93),(R Z5294 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2150 44),Z6182,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2875,(R Z6971 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z531,Z4326,Z531,Z531⟩,⟨(R u29 Z1469 29),Z5584,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2363 109),Z6396,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3042,(R (R Z7247 u28 28) u64 64),Z3042,Z3042⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5063 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1638 80),Z5782,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2558 113),(R Z6538 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3259,(R Z7578 u28 28),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R Z7806 u104 104),(R u65 Z34 65)⟩,⟨Z1174,(R (R (R Z5175 u14 14) u78 78) u106 106),Z1174,Z1174⟩,⟨(R u109 Z1906 109),(R Z6060 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,(R Z6771 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R Z298 u78 78),Z3868,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1350,Z5443,Z1350,Z1350⟩,⟨(R Z2238 u108 108),Z6210,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2933 113),Z7029,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4406,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1495 93),Z5638,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6432,Z2435,Z2435⟩,⟨Z3080,(R Z7289 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z5096 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1712,(R Z5839 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z6578,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3303,(R Z7641 u28 28),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1210,(R (R Z5191 u14 14) u78 78),Z1210,Z1210⟩,⟨(R Z1972 u104 104),Z6096,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2818,(R (R Z6831 u28 28) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4134 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1384 u28 28),Z5480,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6258,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2985,(R Z7137 u104 104),Z2985,Z2985⟩⟩,⟨⟨Z776,Z4531,Z776,Z776⟩,⟨(R u93 Z1533 93),Z5693,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z6464 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7369 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1041 84),(R (R Z5113 u14 14) u78 78),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1765,Z5871,Z1765,Z1765⟩,⟨(R u84 Z2661 84),(R Z6614 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3339,Z7680,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5242,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u103 Z2029 103),(R Z6138 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2843,(R (R Z6862 u64 64) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4170 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z5537,Z1409,Z1409⟩,⟨(R u109 Z2321 109),(R Z6360 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3012,(R Z7216 u28 28),Z3012,Z3012⟩⟩,⟨⟨(R Z906 u20 20),Z4583,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1582 93),Z5747,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),(R Z6500 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3205,(R (R Z7521 u28 28) u64 64),Z3205,Z3205⟩⟩,⟨⟨Z1108,(R (R Z5133 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1821,Z5982,Z1821,Z1821⟩,⟨Z2705,Z6674,Z2705,Z2705⟩,⟨Z3462,(R (R Z7709 u28 28) u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z7755,(R u1 Z18 1)⟩,⟨Z1151,(R (R Z5155 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1854,(R Z6026 u64 64),Z1854,Z1854⟩,⟨Z2768,(R Z6730 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,Z5302,Z1316,Z1316⟩,⟨Z2161,Z6187,Z2161,Z2161⟩,⟨Z2884,(R (R Z6984 u28 28) u104 104),Z2884,Z2884⟩⟩,⟨⟨Z555,Z4334,Z555,Z555⟩,⟨(R u29 Z1483 29),Z5598,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z6404,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,Z7253,Z3046,Z3046⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z5068 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1650,Z5786,Z1650,Z1650⟩,⟨(R u49 Z2577 49),Z6550,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3291,Z7591,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R (R Z7814 u64 64) u104 104),(R u1 Z38 1)⟩,⟨Z1187,(R (R Z5179 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1936,Z6068,Z1936,Z1936⟩,⟨Z2784,(R Z6805 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3876,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1356,Z5458,Z1356,Z1356⟩,⟨(R u44 Z2245 44),Z6220,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2946,Z7048,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4431,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z5646,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2477 80),Z6440,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3087,(R Z7319 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z5100 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1735,(R Z5844 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z6586,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3307,Z7646,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5212,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z1976 u104 104),Z6102,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2822,(R Z6840 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4146 u14 14) u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1390,Z5499,Z1390,Z1390⟩,⟨(R u45 Z2304 45),Z6272,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2994,(R Z7166 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4554,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R Z5710 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6476,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7387 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1789,Z5938,Z1789,Z1789⟩,⟨Z2665,(R Z6624 u104 104),Z2665,Z2665⟩,⟨Z3353,(R Z7686 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u72 Z1243 72),Z5253,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2047,Z6150,Z2047,Z2047⟩,⟨Z2850,(R Z6880 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4179 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1440,Z5548,Z1440,Z1440⟩,⟨(R u109 Z2325 109),Z6368,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3026,(R Z7226 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u84 Z922 84),Z4608,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1592 93),Z5756,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R Z6512 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3209,(R Z7540 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z1117,(R (R Z5137 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1825,Z5990,Z1825,Z1825⟩,⟨(R u113 Z2719 113),(R Z6686 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3488,(R Z7719 u28 28),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R Z7770 u104 104),(R u65 Z23 65)⟩,⟨Z1160,(R (R Z5160 u14 14) u78 78),Z1160,Z1160⟩,⟨(R Z1867 u104 104),Z6038,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2772,Z6754,Z2772,Z2772⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3829,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1330 u28 28),Z5426,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 Z2199 44),(R Z6191 u28 28),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2890 u104 104),Z6995,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z559 u76 76),Z4358,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),Z5612,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6412,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3050,(R Z7266 u104 104),Z3050,Z3050⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z5072 u14 14) u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5799 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),Z6558,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3295,Z7625,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7837,(R u1 Z43 1)⟩,⟨Z1196,(R (R Z5183 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1945,Z6080,Z1945,Z1945⟩,⟨Z2791,(R Z6818 u28 28),Z2791,Z2791⟩⟩,⟨⟨(R u72 Z332 72),Z3882,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1360,(R Z5466 u106 106),Z1360,Z1360⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6232 u64 64),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2959,(R Z7106 u64 64),Z2959,Z2959⟩⟩,⟨⟨Z724,Z4458,Z724,Z724⟩,⟨(R u29 Z1504 29),Z5658,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),(R Z6448 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3096,(R Z7343 u28 28),Z3096,Z3096⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z5104 u14 14) u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1751,(R Z5848 u106 106),Z1751,Z1751⟩,⟨Z2645,Z6594,Z2645,Z2645⟩,⟨Z3312,(R Z7661 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1231,Z5224,Z1231,Z1231⟩,⟨(R u103 Z2020 103),Z6120,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2829 103),(R Z6847 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4152 u14 14) u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1395,Z5508,Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z6282,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2998 u106 106),(R Z7180 u104 104),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4570,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5718 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6484,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3179 u64 64),(R Z7493 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5123 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1798 103),Z5956,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u84 Z2670 84),Z6656,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3375,(R Z7692 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u72 Z1247 72),Z5264,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6158,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2859,Z6907,Z2859,Z2859⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4187 u14 14) u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1446,Z5556,Z1446,Z1446⟩,⟨(R u45 Z2330 45),Z6380,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3031,Z7232,Z3031,Z3031⟩⟩,⟨⟨Z926,Z4698,Z926,Z926⟩,⟨Z1604,(R Z5769 u106 106),Z1604,Z1604⟩,⟨(R u113 Z2550 113),(R Z6520 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3234 u64 64),(R Z7544 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1133,(R (R Z5142 u14 14) u78 78),Z1133,Z1133⟩,⟨(R u44 Z1829 44),(R Z5998 u104 104),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2738,Z6694,Z2738,Z2738⟩,⟨Z3496,(R (R Z7729 u28 28) u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,Z7789,(R u65 Z27 65)⟩,⟨Z1170,(R (R Z5164 u14 14) u78 78),Z1170,Z1170⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨Z2776,Z6760,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z285 72),Z3855,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1346,Z5432,Z1346,Z1346⟩,⟨Z2233,Z6198,Z2233,Z2233⟩,⟨(R u49 Z2908 49),(R Z7011 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z563 u76 76),Z4384,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),Z5616,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R Z6420 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u44 Z3055 44),Z7279,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z5091 u14 14) u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5807,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6566 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3299,(R (R Z7635 u28 28) u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,(R (R Z5187 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1967,Z6088,Z1967,Z1967⟩,⟨(R Z2810 u39 39),Z6823,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3886,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1380,Z5472,Z1380,Z1380⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6246,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2973,(R (R Z7120 u28 28) u104 104),Z2973,Z2973⟩⟩,⟨⟨(R Z748 u16 16),Z4502,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z5668,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6456,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3102 u108 108),(R (R Z7352 u28 28) u64 64),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z5109 u14 14) u78 78),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1760 u106 106),(R Z5852 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2652 u20 20),(R Z6606 u104 104),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3316,Z7673,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u72 Z1235 72),Z5231,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6130,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z6855 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R (R Z4162 u14 14) u78 78) u106 106),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1405,Z5529,Z1405,Z1405⟩,⟨(R u109 Z2317 109),Z6352,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3004,Z7202,Z3004,Z3004⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4578,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5737 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,(R Z6492 u64 64),Z2522,Z2522⟩,⟨Z3183,Z7508,Z3183,Z3183⟩⟩,⟨⟨Z1095,(R (R Z5127 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1815,Z5974,Z1815,Z1815⟩,⟨(R u84 Z2674 84),Z6664,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3390,(R (R Z7704 u28 28) u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3799,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1281 93),Z5275,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z6168 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,(R Z6948 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z519 12),Z4250,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u84 Z1454 84),Z5572,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2335 45),Z6388,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3035,(R Z7238 u28 28),Z3035,Z3035⟩⟩,⟨⟨Z936,(R (R Z5059 u14 14) u78 78),Z936,Z936⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5773 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6530 u28 28) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3245,Z7559,Z3245,Z3245⟩⟩,⟨⟨Z1142,(R (R Z5146 u14 14) u78 78),Z1142,Z1142⟩,⟨(R u44 Z1833 44),Z6010,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2748,Z6704,Z2748,Z2748⟩,⟨Z3503,Z7738,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32708 ok32708)
