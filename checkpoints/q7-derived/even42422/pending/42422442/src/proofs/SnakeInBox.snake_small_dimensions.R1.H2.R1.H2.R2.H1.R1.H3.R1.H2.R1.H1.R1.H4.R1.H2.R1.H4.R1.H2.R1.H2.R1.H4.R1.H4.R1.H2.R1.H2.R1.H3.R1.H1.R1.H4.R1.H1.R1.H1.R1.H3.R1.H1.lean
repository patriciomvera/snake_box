import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s23992 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 855780147877691534) (lf 94564443127852) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422757064) (lf 1153035863212032012) (lf 131955422757064) (lf 131955422757064)) (lf 141303419363537)) (node (node (lf 110512261111943) (lf 1080958479508570156) (lf 110512261111943) (lf 110512261111943)) (node (lf 101717040857256) (lf 1135019264605585484) (lf 101717040857256) (lf 101717040857256)) (node (lf 1126021967398977738) (lf 118759605174308) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 140204310323415)) (node (node (lf 1237015) (lf 11543248940) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 16845553686) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 118760544862278) (lf 7986815079) (lf 7986815079)) (lf 141304358953199)) (node (node (lf 127005875364007) (lf 139651667968076) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560226109437932765320) (lf 1130533264412213352) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68727060930605) (lf 3375425))) (node (node (node (lf 1597587) (lf 139651063988259) (lf 1597587) (lf 1597587)) (node (lf 64324987297813) (lf 1135002771931267118) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509764628) (lf 14496677902) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2007157)) (node (node (lf 1207006482449645572) (lf 131954482479168) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1564861) (lf 1144046255204073556) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 127554489745446) (lf 8523604055) (lf 8523604055)) (lf 136905775554793)) (node (node (lf 18790662152) (lf 117659421818926) (lf 18790662152) (lf 18790662152)) (node (lf 1026930679425286276) (lf 140754334040102) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 8560226106682844512324) (lf 16577781927) (lf 16577781927)) (lf 141304157634800)) (node (node (lf 101716168335497) (lf 136353804124246) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162573) (lf 91268592222216) (lf 59928820162573) (lf 59928820162573)) (lf 139104396091565) (lf 3342663))) (node (node (node (lf 11074117765) (lf 13691543628) (lf 11074117765) (lf 11074117765)) (node (lf 134702322458773) (lf 100062001266742) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 7305649325995941199894) (lf 122609976533143) (lf 122609976533143)) (lf 139104664461493)) (node (node (lf 13758734477) (lf 131954482479182) (lf 13758734477) (lf 13758734477)) (node (lf 8389107757) (lf 138003205914632) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 16510287990) (lf 1876163) (lf 1876163)) (lf 136904835801273)) (node (node (lf 1466531) (lf 139650057355316) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 138001864130628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 1153051260938453072) (lf 136904835915977) (lf 136904835915977)) (lf 3326217)) (node (node (lf 15772000427) (lf 92365419708456) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 7674728314962298044424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826572574767) (lf 3318163))) (node (node (node (lf 9597689991) (lf 16644595832) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669479) (lf 117654187327552) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 828753601907441700) (lf 761939) (lf 761939)) (lf 69826975162423)) (node (node (lf 14026907785) (lf 131954482479200) (lf 14026907785) (lf 14026907785)) (node (lf 17114325167) (lf 140754333827084) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 15973679214) (lf 7852564549) (lf 7852564549)) (lf 14020088513050675347516)) (node (node (lf 8412526040113757855906) (lf 16107044928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 119311039013063) (lf 1130534361642156102) (lf 119311039013063) (lf 119311039013063)) (lf 9150666052579047833768) (lf 3309863)) (node (node (lf 1062944631225090188) (lf 1116985074618466344) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434573) (lf 140751984984072) (lf 62127843434573) (lf 62127843434573)) (lf 1144046262788341934) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 1144008871808598060) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839151123) (lf 6051207674188580175886) (lf 5839151123) (lf 5839151123)) (lf 141303419314385)) (node (node (lf 900812293645844612) (lf 95668450885678) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 136351858458792) (lf 9298276018015710412876) (lf 136351858458792) (lf 136351858458792)) (node (lf 8389402717) (lf 7305793448880598712356) (lf 8389402717) (lf 8389402717)) (lf 9372063017957968363734)) (node (node (lf 5838659591) (lf 117659287601196) (lf 5838659591) (lf 5838659591)) (node (lf 46734412128261) (lf 1130533258909286422) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 140751448506448) (lf 7449927751) (lf 7449927751)) (lf 9445881521099734106302)) (node (node (lf 8486322024707362447522) (lf 16107044942) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663051) (lf 140754334580840) (lf 1663051) (lf 1663051)) (lf 68726792233005) (lf 3506497))) (node (node (node (lf 1409359877) (lf 11678277678) (lf 1409359877) (lf 1409359877)) (node (lf 11363716799950764670996) (lf 9150503893848021368884) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65427317907527) (lf 90169885884436) (lf 65427317907527) (lf 65427317907527)) (lf 68727597867093)) (node (node (lf 1155211) (lf 109962102308936) (lf 1155211) (lf 1155211)) (node (lf 1564851) (lf 1144052852273938528) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 1044936279760633894) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136905775456473)) (node (node (lf 1810581) (lf 138550143057966) (lf 1810581) (lf 1810581)) (node (lf 56630151028807) (lf 16845946950) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642343) (lf 140751985475652) (lf 66528037642343) (lf 66528037642343)) (lf 3219847)) (node (node (lf 128105521160357) (lf 16643981408) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 107761266884616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307497500845) (lf 3178833))) (node (node (node (lf 13221798021) (lf 1597518) (lf 13221798021) (lf 13221798021)) (node (lf 9002839869819446395028) (lf 1080976068271767616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 108861718052886) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1117027414004498612)) (node (node (lf 1215997189164187654) (lf 117660831105108) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1548461) (lf 1130537656016338952) (lf 1548461) (lf 1548461)) (node (lf 1892547) (lf 127556503011396) (lf 1892547) (lf 1892547)) (lf 9187586568371679461560)) (node (node (lf 88255274378863047984037892) (lf 12214501430) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 138004682702958) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 1153051262549065832) (lf 132506789388457) (lf 132506789388457)) (lf 3293453)) (node (node (lf 8633859947400709554314) (lf 900812290893873192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 7674737322161552801800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826438094895) (lf 3473761))) (node (node (node (lf 10134610055) (lf 17047249022) (lf 10134610055) (lf 10134610055)) (node (lf 135802505322663) (lf 139646433230912) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 107763145932836) (lf 680011) (lf 680011)) (lf 140204444672243)) (node (node (lf 1204243) (lf 1135039060579942512) (lf 1204243) (lf 1204243)) (node (lf 175926223028284) (lf 9933119508) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 130857453863016) (lf 16443580645) (lf 16443580645)) (lf 141304224653501)) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 138003206504528) (lf 119310502125705) (lf 119310502125705)) (lf 16040960235) (lf 3457325)) (node (node (lf 1433647) (lf 810742496161595436) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 90169349013516) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946257) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 12282405043) (lf 9371765740242601426990) (lf 12282405043) (lf 12282405043)) (node (lf 1089988771729391762) (lf 828752500919402510) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1153054011731804368)) (node (node (lf 13624254603) (lf 1116991674574110772) (lf 13624254603) (lf 13624254603)) (node (lf 499739) (lf 139646433230926) (lf 499739) (lf 499739)) (node (lf 16980353229) (lf 9002902910864219226148) (lf 16980353229) (lf 16980353229)) (lf 9372063017957162926262)) (node (node (lf 100065692762246) (lf 138550008840236) (lf 100065692762246) (lf 100065692762246)) (node (lf 97926681115941660810297348) (lf 1130511269750145062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 140753059119208) (lf 16040927463) (lf 16040927463)) (lf 141304359002361)) (node (node (lf 1384489) (lf 14362001492) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 1130538762373087342) (lf 13758980235) (lf 13758980235)) (lf 132507057873069) (lf 3227973))) (node (node (node (lf 2483134469) (lf 12215148598) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573477) (lf 98962489638964) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748167) (lf 91269397528596) (lf 119311441748167) (lf 119311441748167)) (lf 68727329169461)) (node (node (lf 11610988677) (lf 1080976073842098252) (lf 11610988677) (lf 11610988677)) (node (lf 2056371) (lf 1130485978969063432) (lf 2056371) (lf 2056371)) (node (lf 193520556818512) (lf 13154844740) (lf 193520556818512) (lf 193520556818512)) (lf 141303956283609)) (node (node (lf 120958896734348) (lf 112162266251316) (lf 120958896734348) (lf 120958896734348)) (node (lf 98531217821732469624815622) (lf 2056408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 1044953874094161990) (lf 62129453998121) (lf 62129453998121)) (lf 3416479)) (node (node (lf 1044936279962468516) (lf 138554572243056) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871693) (lf 134149546344456) (lf 130305886871693) (lf 130305886871693)) (lf 8855504637150434525356) (lf 3424597))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 1543577607) (lf 1543577607)) (node (lf 65424633159703) (lf 131948912164928) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903762043081) (lf 134150485868566) (lf 136903762043081) (lf 136903762043081)) (lf 69827109511283)) (node (node (lf 11745222791) (lf 138549404860500) (lf 11745222791) (lf 11745222791)) (node (lf 4362592311) (lf 1130485979237498892) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 17181491270) (lf 1925283) (lf 1925283)) (lf 1024123)) (node (node (lf 95119098552453) (lf 138550679928886) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 138003206406212) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803273) (lf 3424537)) (node (node (lf 11068532857727317475340) (lf 918826688598081576) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61028197556295) (lf 972891877848776712) (lf 61028197556295) (lf 61028197556295)) (lf 132507192058031) (lf 3162467))) (node (node (node (lf 13355901063) (lf 107213658685480) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925142) (lf 1144024264971239496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 127554355527716) (lf 1810635) (lf 1810635)) (lf 140204444672215)) (node (node (lf 14161207443) (lf 95668786282536) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 1130517865612050452) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 17181802604) (lf 15906676933) (lf 15906676933)) (lf 9445872513899808129212)) (node (node (lf 88859811120685952352403462) (lf 138551887888456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906181) (lf 140754334384208) (lf 128107668906181) (lf 128107668906181)) (lf 16040943787) (lf 3424565)) (node (node (lf 11142328842320922066958) (lf 8855247897879028072492) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12396716465226540220488) (lf 91268860657676) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 1657386792662171728) (lf 3162487)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 16308953267) (lf 1144009971320078382) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879364) (lf 8560027918612425900046) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16443662547)) (node (node (lf 1155085) (lf 13086867520) (lf 1155085) (lf 1155085)) (node (lf 516123) (lf 136347495694420) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 1108004266595762212) (lf 6510338135) (lf 6510338135)) (lf 206716307161204)) (node (node (lf 117659959222406) (lf 11677466670) (lf 117659959222406) (lf 117659959222406)) (node (lf 125907571875973) (lf 1130533259983028262) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 972886384317087812) (lf 16577847527) (lf 16577847527)) (lf 1157564759124410608)) (node (node (lf 57727112224777) (lf 16912449620) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 140754334695542) (lf 59928551710789) (lf 59928551710789)) (lf 139104396091621) (lf 3211591))) (node (node (node (lf 9463472261) (lf 548928) (lf 9463472261) (lf 9463472261)) (node (lf 101716973625493) (lf 1116991671688233012) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 6125057705276382412822) (lf 135804250415303) (lf 135804250415303)) (lf 139104664576181)) (node (node (lf 13758734477) (lf 13086916686) (lf 13758734477) (lf 13758734477)) (node (lf 4362575917) (lf 1130512367248523272) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 15570763880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 136905641107641)) (node (node (lf 417827) (lf 12080382004) (lf 417827) (lf 417827)) (node (lf 127008023044231) (lf 16846323828) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751456828358694338600) (lf 1044953874765250640) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178761)) (node (node (lf 1044936279962452104) (lf 139654889193596) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306960629957) (lf 118759604944904) (lf 130306960629957) (lf 130306960629957)) (lf 1957999) (lf 3490135))) (node (node (node (lf 4764852231) (lf 1597536) (lf 4764852231) (lf 4764852231)) (node (lf 101717107957927) (lf 131948912214080) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006221000) (lf 140749837615126) (lf 136354006221000) (lf 136354006221000)) (lf 66528440279095)) (node (node (lf 14026924173) (lf 1080981571400237142) (lf 14026924173) (lf 14026924173)) (node (lf 8523341879) (lf 1130531059214909452) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 130855843250256) (lf 7315726437) (lf 7315726437)) (lf 2056435)) (node (node (lf 99517413499013) (lf 639040) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 140754334285892) (lf 57729796874249) (lf 57729796874249)) (lf 9150666052579048063176) (lf 3309861)) (node (node (lf 130304812884133) (lf 9371864816135868874792) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 1062968268442927112) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144046262788374758) (lf 3178857))) (node (node (node (lf 4899282953) (lf 94568939257900) (lf 4899282953) (lf 4899282953)) (node (lf 101717107974313) (lf 1080976068271784012) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056415) (lf 135250937036836) (lf 2056415) (lf 2056415)) (lf 136905775308983)) (node (node (lf 5704687637) (lf 138549740404776) (lf 5704687637) (lf 5704687637)) (node (lf 680003) (lf 1130537656821645332) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 891820490707484740) (lf 15369543845) (lf 15369543845)) (lf 14093884496544902529118)) (node (node (lf 100616656707719) (lf 13690994764) (lf 100616656707719) (lf 100616656707719)) (node (lf 119311039013001) (lf 138005085618292) (lf 119311039013001) (lf 119311039013001)) (lf 68726792478797) (lf 3424567)) (node (node (lf 131403384971431) (lf 94564442964012) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178579145) (lf 17181016076) (lf 132505178579145) (lf 132505178579145)) (lf 141303419363565) (lf 3342711))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 1071961176664260774) (lf 1080958476085887020) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1062968268711362572) (lf 1728595) (lf 1728595)) (lf 141303419347177)) (node (node (lf 11342520453) (lf 1135001675037114412) (lf 11342520453) (lf 11342520453)) (node (lf 136351858475188) (lf 1080976068271931468) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810525) (lf 1044936279626416164) (lf 1810525) (lf 1810525)) (lf 140204310323383)) (node (node (lf 3691175955) (lf 112161729380396) (lf 3691175955) (lf 3691175955)) (node (lf 1613893) (lf 1130511268676403222) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1044943977549987910) (lf 7047274567) (lf 7047274567)) (lf 141304358953183)) (node (node (lf 127005338427527) (lf 688206) (lf 127005338427527) (lf 127005338427527)) (node (lf 8560262138234951729288) (lf 1130534363923857512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129722466349) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 11275624488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11363464594523139899412) (lf 1144009971320225838) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1761367) (lf 17181032462) (lf 1761367) (lf 1761367)) (lf 66528306159701)) (node (node (lf 9887797121270128132100) (lf 139651063988288) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1548467) (lf 1135039055815114848) (lf 1548467) (lf 1548467)) (node (lf 8523604047) (lf 129753513033766) (lf 8523604047) (lf 8523604047)) (lf 141303956300009)) (node (node (lf 18790645768) (lf 11677728814) (lf 18790645768) (lf 18790645768)) (node (lf 1026932878448541828) (lf 1507355) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 1153035866970128452) (lf 15503777959) (lf 15503777959)) (lf 3162371)) (node (node (lf 128105521160359) (lf 138552827412566) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 828753600028393480) (lf 59928551661581) (lf 59928551661581)) (lf 132507057627309) (lf 3391821))) (node (node (node (lf 13221601413) (lf 13691805772) (lf 13221601413) (lf 13221601413)) (node (lf 6936804533563976614036) (lf 963870382258569270) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 8560027923010472411158) (lf 135804116066455) (lf 135804116066455)) (lf 1135043461982863588)) (node (node (lf 1171471) (lf 138549404860494) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 1130531058946473992) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 2097336) (lf 1876131) (lf 1876131)) (lf 9445854497302812360920)) (node (node (lf 1351717) (lf 12214337590) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 138001998348358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915945) (lf 1153052360450097232) (lf 136904835915945) (lf 136904835915945)) (lf 3178765)) (node (node (lf 11745452171) (lf 7527172394363048755240) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 972885280778911752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856700463) (lf 3375457))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (node (lf 100617327796375) (lf 1144031961552699456) (lf 100617327796375) (lf 100617327796375)) (node (lf 761883) (lf 972868789983297572) (lf 761883) (lf 761883)) (lf 69826975031351)) (node (node (lf 1712269) (lf 138549404860512) (lf 1712269) (lf 1712269)) (node (lf 139650796011694) (lf 16845488142) (lf 139650796011694) (lf 139650796011694)) (node (lf 7852564517) (lf 16510550134) (lf 7852564517) (lf 7852564517)) (lf 14020088513050675216444)) (node (node (lf 8412490009117514285188) (lf 16643981376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035271) (lf 1130537660177088582) (lf 128107132035271) (lf 128107132035271)) (lf 9150666052578913616040) (lf 3326247)) (node (node (lf 1062952877763674252) (lf 1134999473396383784) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412361) (lf 6051171644292049518604) (lf 53331750412361) (lf 53331750412361)) (lf 1144045712696983726) (lf 3195245)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 8781505959233624260750) (lf 810743596881182766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 82472901722126) (lf 16309215443) (lf 16309215443)) (lf 1153054011731837160)) (node (node (lf 1006739467) (lf 95668451147822) (lf 1006739467) (lf 1006739467)) (node (lf 516157) (lf 117653516222542) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 972885282657959972) (lf 6241820749) (lf 6241820749)) (lf 9372063017957968363702)) (node (node (lf 5838921751) (lf 11543511084) (lf 5838921751) (lf 5838921751)) (node (lf 97926681115943860034904130) (lf 140747554906134) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 127557845844072) (lf 7986798663) (lf 7986798663)) (lf 9445881521099733975230)) (node (node (lf 8486285992611741450374) (lf 16643981390) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 1130537662727225452) (lf 5302231115) (lf 5302231115)) (lf 110016824868412175078228012) (lf 3522881))) (node (node (node (lf 2483101701) (lf 13087653934) (lf 2483101701) (lf 2483101701)) (node (lf 101716973740197) (lf 98961684283444) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 828752501322055700) (lf 65426780905495) (lf 65426780905495)) (lf 68727597867061)) (node (node (lf 11610988683) (lf 112163272900684) (lf 11610988683) (lf 11610988683)) (node (lf 1564843) (lf 16846094363) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 140749837746214) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136905775456441)) (node (node (lf 1548429) (lf 139649654702126) (lf 1548429) (lf 1548429)) (node (lf 98531217821735768226848834) (lf 16846028880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642341) (lf 972891882009526342) (lf 66528037642341) (lf 66528037642341)) (lf 3227907)) (node (node (lf 128104447385737) (lf 16912449632) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 108860778528776) (lf 114912724082885) (lf 114912724082885)) (lf 139104127393965) (lf 3211601))) (node (node (node (lf 7231862348606289805445) (lf 1335380) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9002857884217955877012) (lf 1135019264605519936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 114359276273686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1135041812513980596)) (node (node (lf 1216014781350232070) (lf 10939531348) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 16980091053) (lf 1130538755527983112) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 17181474884) (lf 1892515) (lf 1892515)) (lf 9445854497302006923448)) (node (node (lf 88255274414891845003001860) (lf 12214599734) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 138005085356148) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 1153052362060709992) (lf 136904835899593) (lf 136904835899593)) (lf 3162383)) (node (node (lf 1417261) (lf 9150485872852442087464) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 972886380290555912) (lf 52232238784583) (lf 52232238784583)) (lf 140203907735787) (lf 3490145))) (node (node (node (lf 11208351879) (lf 900827139132686376) (lf 11208351879) (lf 11208351879)) (node (lf 135801968320663) (lf 918844280381472840) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 108862657576996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775538391)) (node (node (lf 10134659219) (lf 1144046259834699888) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028284) (lf 16845537300) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 17181769832) (lf 15638241477) (lf 15638241477)) (lf 9445872513900345131228)) (node (node (lf 30239724216359) (lf 13422411848) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 1130531063778312272) (lf 128106595147913) (lf 128106595147913)) (lf 15906726091) (lf 3359023)) (node (node (lf 61026049810471) (lf 810742496564248620) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418185) (lf 828752500785184780) (lf 62127843418185) (lf 62127843418185)) (lf 62129856913489) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 12148170899) (lf 95663954591790) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158341) (lf 7231862345302922264590) (lf 64327135158341) (lf 64327135158341)) (lf 1153054011597586640)) (node (node (lf 11476787339) (lf 1135006073083625524) (lf 11476787339) (lf 11476787339)) (node (lf 1007677) (lf 1117010363385823316) (lf 1007677) (lf 1007677)) (node (lf 1810637) (lf 1153030367264423972) (lf 1810637) (lf 1810637)) (lf 9372058511608756486326)) (node (node (lf 117657878806662) (lf 139649520484396) (lf 117657878806662) (lf 117657878806662)) (node (lf 97926681115943859833552900) (lf 1130512369261789222) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 140753864425588) (lf 16577798375) (lf 16577798375)) (lf 141304359002353)) (node (node (lf 22542605918217) (lf 786516) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053954476615417994) (lf 140754334629998) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104127639757) (lf 3293509))) (node (node (node (lf 4630618117) (lf 13087719478) (lf 4630618117) (lf 4630618117)) (node (lf 134702322573461) (lf 1080962874132299828) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 127553281785876) (lf 119311441748119) (lf 119311441748119)) (lf 112434676557187077582389332)) (node (node (lf 13758472325) (lf 1117004870861127756) (lf 13758472325) (lf 13758472325)) (node (lf 2056363) (lf 1130494775062216712) (lf 2056363) (lf 2056363)) (node (lf 193520556802128) (lf 13289062470) (lf 193520556802128) (lf 193520556802128)) (lf 141303956283577)) (node (node (lf 303139) (lf 12080234548) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 16846225512) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 1062968272603676742) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3449251)) (node (node (lf 1044928033423917192) (lf 139654083887216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301381) (lf 17180983304) (lf 121510062301381) (lf 121510062301381)) (lf 9298240007368015970476) (lf 3539285))) (node (node (node (lf 2617319431) (lf 786467) (lf 2617319431) (lf 2617319431)) (node (lf 11437260579116744491030) (lf 136347495546944) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354006221000) (lf 17181098006) (lf 136354006221000) (lf 136354006221000)) (lf 66528440377399)) (node (node (lf 95667109314694) (lf 138551552344148) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362592303) (lf 16845471756) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 14497218640) (lf 1990819) (lf 1990819)) (lf 1040507)) (node (node (lf 125905692598437) (lf 139650191573046) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 1130531062973005892) (lf 57729796874309) (lf 57729796874309)) (lf 136905372803241) (lf 3490073)) (node (node (lf 11068532865973856059404) (lf 8855355982071061905448) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028197523471) (lf 8560226073697495678984) (lf 61028197523471) (lf 61028197523471)) (lf 140203907735727) (lf 3195235))) (node (node (node (lf 13356032135) (lf 783720904101576748) (lf 13356032135) (lf 13356032135)) (node (lf 9076626847213796245654) (lf 963880277192114248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 129753378816036) (lf 2056413) (lf 2056413)) (lf 140204444672183)) (node (node (lf 945853788350218387) (lf 11274813480) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 565315) (lf 138003206012948) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 17181818990) (lf 15906676901) (lf 15906676901)) (lf 9335178535360133824700)) (node (node (lf 100617059377319) (lf 13690847308) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502109321) (lf 138004280311912) (lf 119310502109321) (lf 119310502109321)) (lf 9224444023324234301610) (lf 3506485)) (node (node (lf 11142328850567594852366) (lf 9297969755648862617644) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716473473078771788) (lf 12349177868) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 1657386792662138960) (lf 3211639)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 16308920467) (lf 95663954755630) (lf 16308920467) (lf 16308920467)) (node (lf 12544200348022960848916) (lf 9002749776382260445198) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16443662515)) (node (node (lf 42334217674763) (lf 10939433024) (lf 42334217674763) (lf 42334217674763)) (node (lf 1007679) (lf 138546787385428) (lf 1007679) (lf 1007679)) (node (lf 6510338127) (lf 12349390886) (lf 6510338127) (lf 6510338127)) (lf 206716307161192)) (node (node (lf 1543675913) (lf 112161863598126) (lf 1543675913) (lf 1543675913)) (node (lf 1026932878649893058) (lf 1130534359494672422) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911047) (lf 8560181070686570725444) (lf 16040911047) (lf 16040911047)) (lf 141304291885304)) (node (node (lf 10920940888539839889416) (lf 17046683732) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 42336231399437) (lf 90169080578056) (lf 42336231399437) (lf 42336231399437)) (lf 132507057823949) (lf 3227975))) (node (node (node (lf 10000343173) (lf 1597504) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025317) (lf 1135006070466150452) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 90170020102166) (lf 119311441649815) (lf 119311441649815)) (lf 139104933028069)) (node (node (lf 11610988677) (lf 117660831105102) (lf 11610988677) (lf 11610988677)) (node (lf 8389140541) (lf 1130517864806744072) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 15839199340) (lf 1892581) (lf 1892581)) (lf 141303956185305)) (node (node (lf 1351843) (lf 131953475846196) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789314) (lf 16846340214) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136905372803303) (lf 1062968273274765392) (lf 136905372803303) (lf 136905372803303)) (lf 3211529)) (node (node (lf 3154485291) (lf 7527082322370501181480) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 1044936277747367944) (lf 121509793800333) (lf 121509793800333)) (lf 69826572574827) (lf 3359067))) (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (node (lf 101717107957911) (lf 136347495596096) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006221000) (lf 972886381230080022) (lf 136354006221000) (lf 136354006221000)) (lf 66528440148023)) (node (node (lf 1171593) (lf 1135024766928781398) (lf 1171593) (lf 1171593)) (node (lf 8523341871) (lf 1130533258238197772) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 17181573200) (lf 7852597349) (lf 7852597349)) (lf 2056427)) (node (node (lf 125906229502117) (lf 688192) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 1130517868967493702) (lf 114912455614661) (lf 114912455614661)) (lf 9150666052579048063144) (lf 3162407)) (node (node (lf 130303739076749) (lf 92365419872296) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 1071975467697684488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9372026984762366017710) (lf 3211625))) (node (node (node (lf 9740205152082650513412) (lf 94568939372588) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136901614297269) (lf 1135019264605536332) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728715) (lf 17181212708) (lf 1728715) (lf 1728715)) (lf 140204310421719)) (node (node (lf 12147925139) (lf 95669054717996) (lf 12147925139) (lf 12147925139)) (node (lf 1614019) (lf 140754333892628) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 118760410644548) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 14093884496544902529086)) (node (node (lf 127005875314855) (lf 131955086458956) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035209) (lf 138005219836022) (lf 128107132035209) (lf 128107132035209)) (lf 59930564993069) (lf 3359035)) (node (node (lf 131403384971407) (lf 918828888426643500) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 140749837533196) (lf 14027432137) (lf 14027432137)) (lf 132507192107217) (lf 3424633))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 1071952929991475342) (lf 1116987273641721900) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 140751985016844) (lf 5839167571) (lf 5839167571)) (lf 132507057856721)) (node (node (lf 13490004101) (lf 1144008874291871788) (lf 13490004101) (lf 13490004101)) (node (lf 1116994424628740264) (lf 1135019264605683788) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6510321749) (lf 1098979475154960420) (lf 6510321749) (lf 6510321749)) (lf 140204310192311)) (node (node (lf 5838659603) (lf 11543363628) (lf 5838659603) (lf 5838659603)) (node (lf 46734412161093) (lf 138003206029334) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 140750777417798) (lf 7047274535) (lf 7047274535)) (lf 141304358887647)) (node (node (lf 127005875298439) (lf 14362001486) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443769480) (lf 1130537662458789992) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68726792429645) (lf 3440961))) (node (node (node (lf 1089541) (lf 11544059948) (lf 1089541) (lf 1089541)) (node (lf 11363716799950764785684) (lf 98962489475124) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426781003847) (lf 140749837549582) (lf 65426781003847) (lf 65426781003847)) (lf 66528306159669)) (node (node (lf 1207006484530044938) (lf 109962102161480) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1548459) (lf 1144046255204073568) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 130853024677926) (lf 17114587351) (lf 17114587351)) (lf 141303956299993)) (node (node (lf 1220749) (lf 131953073193006) (lf 1220749) (lf 1220749)) (node (lf 1630279) (lf 2056376) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1044953873959944260) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3187075)) (node (node (lf 128104447402121) (lf 139652339056726) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947140) (lf 972868788104249352) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127590605) (lf 3490125))) (node (node (node (lf 11074183301) (lf 1335374) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759972) (lf 109957605818432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 91269531746326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9298276040563618513076)) (node (node (lf 43433863536651) (lf 138551552344142) (lf 43433863536651) (lf 43433863536651)) (node (lf 1548469) (lf 1130533257969762312) (lf 1548469) (lf 1548469)) (node (lf 1925351) (lf 108864805060676) (lf 1925351) (lf 1925351)) (lf 9445854497302812360888)) (node (node (lf 29140078370853) (lf 112162400469046) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 138002669437008) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 1062977069904658536) (lf 136905372803301) (lf 136905372803301)) (lf 3195149)) (node (node (lf 15772016811) (lf 900812289685913640) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 8560172030501967134728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826438324303) (lf 3408225))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (node (lf 135801968418983) (lf 136347495694400) (lf 135801968418983) (lf 135801968418983)) (node (lf 778323) (lf 8560036937906308562980) (lf 778323) (lf 778323)) (lf 113039213253971786519593046)) (node (node (lf 1712265) (lf 139651063988320) (lf 1712265) (lf 1712265)) (node (lf 175926223028284) (lf 1130494775867523092) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 2097368) (lf 6778560549) (lf 6778560549)) (lf 14020088513050138345532)) (node (node (lf 8412526037914533249156) (lf 16912449600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455614601) (lf 1130538759688732742) (lf 114912455614601) (lf 114912455614601)) (lf 7449976939) (lf 3506473)) (node (node (lf 8707709974640019669132) (lf 810742495222071340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 6051207673089068548108) (lf 62127843434569) (lf 62127843434569)) (lf 1974385) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 819750794927980590) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 6125057700878335901710) (lf 14430134419) (lf 14430134419)) (lf 1085498367919587536)) (node (node (lf 9597722763) (lf 98966985769012) (lf 9597722763) (lf 9597722763)) (node (lf 499763) (lf 117654187327566) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 972886382169604132) (lf 8389369941) (lf 8389369941)) (lf 9372063017957968232630)) (node (node (lf 118209782145171) (lf 131952938975276) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926090784102505085681668) (lf 16845668388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 134154915610740) (lf 7986798631) (lf 7986798631)) (lf 9445881521099197104318)) (node (node (lf 8486322021408760414342) (lf 16912449614) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181295691) (lf 140754334613612) (lf 7181295691) (lf 7181295691)) (lf 139104396091627) (lf 3178821))) (node (node (node (lf 4630585349) (lf 12080930868) (lf 4630585349) (lf 4630585349)) (node (lf 101716973740181) (lf 963869282075787316) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672326) (lf 7305649324896429572116) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 66528305913909)) (node (node (lf 13758472331) (lf 112163272949836) (lf 13758472331) (lf 13758472331)) (node (lf 2056383) (lf 1130481580922486792) (lf 2056383) (lf 2056383)) (node (lf 193520556818524) (lf 972891879862042662) (lf 193520556818524) (lf 193520556818524)) (lf 136905775325369)) (node (node (lf 1810573) (lf 100067638165556) (lf 1810573) (lf 1810573)) (node (lf 98530627489893313900199942) (lf 1769499) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 8560226107782356140102) (lf 66528037642313) (lf 66528037642313)) (lf 3293443)) (node (node (lf 128105521160329) (lf 17046683744) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871749) (lf 14496628744) (lf 130305886871749) (lf 130305886871749)) (lf 9298240007368016167116) (lf 3244369))) (node (node (node (lf 1105927) (lf 688195) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424645268) (lf 5637783616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 14496743446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1135043461982748852)) (node (node (lf 9961593105863866925062) (lf 131954482479188) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2072765) (lf 140754333794312) (lf 2072765) (lf 2072765)) (node (lf 1990891) (lf 14497136710) (lf 1990891) (lf 1990891)) (lf 9445854496202495295672)) (node (node (lf 88255274414894044026257412) (lf 131953610063926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874311) (lf 1130512371275055172) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899561) (lf 1153052362329145452) (lf 136904835899561) (lf 136904835899561)) (lf 3211535)) (node (node (lf 59926403915789) (lf 9298059825442386935848) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806791) (lf 8560181037701221892104) (lf 61028331806791) (lf 61028331806791)) (lf 132507192090799) (lf 3514795))) (node (node (node (lf 13355835527) (lf 918826688060915747) (lf 13355835527) (lf 13355835527)) (node (lf 7010591510958326464662) (lf 8855355999663247949896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 114360215797796) (lf 1827037) (lf 1827037)) (lf 136905775538359)) (node (node (lf 12013707411) (lf 1135043456478969976) (lf 12013707411) (lf 12013707411)) (node (lf 21475369022) (lf 138001058529300) (lf 21475369022) (lf 21475369022)) (node (lf 15638241445) (lf 130857722298476) (lf 15638241445) (lf 15638241445)) (lf 9445872513900345131196)) (node (node (lf 88859811084653856798556166) (lf 117661166649416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013061) (lf 1130533262801600592) (lf 119311039013061) (lf 119311039013061)) (lf 15906726059) (lf 3375413)) (node (node (lf 61026049777679) (lf 7896017206044386557996) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192781) (lf 7305649320498383061004) (lf 62128917192781) (lf 62128917192781)) (lf 62129722695761) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 16308936883) (lf 9298077843139431333934) (lf 16308936883) (lf 16308936883)) (node (lf 64327672045637) (lf 7305649321597894688782) (lf 64327672045637) (lf 64327672045637)) (lf 7986913395)) (node (node (lf 13624270987) (lf 100066497396790) (lf 13624270987) (lf 13624270987)) (node (lf 516147) (lf 1135024762163740756) (lf 516147) (lf 516147)) (node (lf 2072797) (lf 1044953871812460580) (lf 2072797) (lf 2072797)) (lf 2039929)) (node (node (lf 117659959222418) (lf 98967723868206) (lf 117659959222418) (lf 117659959222418)) (node (lf 125907840344261) (lf 138003206160422) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 140753998643318) (lf 15638257863) (lf 15638257863)) (lf 141304358969585)) (node (node (lf 57727112241189) (lf 16107044948) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 140754334679156) (lf 1679437) (lf 1679437)) (lf 139104127639725) (lf 3342661))) (node (node (node (lf 4630683653) (lf 524323) (lf 4630683653) (lf 4630683653)) (node (lf 103916265447589) (lf 1135006070466052148) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 134150351650836) (lf 122610110881991) (lf 122610110881991)) (lf 139104933028083)) (node (node (lf 1417357) (lf 1135019269370642508) (lf 1417357) (lf 1417357)) (node (lf 1126004373065187498) (lf 16845438984) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 843877) (lf 13960151120) (lf 843877) (lf 843877)) (lf 136905641238745)) (node (node (lf 319523) (lf 12080283700) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 16846258284) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820840) (lf 1098997069622706246) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3482023)) (node (node (lf 8560118005452542083208) (lf 138555109113976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323589) (lf 882806691161735176) (lf 130306155323589) (lf 130306155323589)) (lf 9298226494919463764140) (lf 3359063))) (node (node (node (lf 4764803079) (lf 1335392) (lf 4764803079) (lf 4764803079)) (node (lf 11437512784544503578662) (lf 138546787237952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564376776) (lf 118759605059606) (lf 14564376776) (lf 14564376776)) (lf 69827109511255)) (node (node (lf 9597722761) (lf 139651063988308) (lf 9597722761) (lf 9597722761)) (node (lf 8523358271) (lf 138001058463756) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 127557308317776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2072827)) (node (node (lf 99517145063557) (lf 13422362688) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120437257) (lf 1130534361507938372) (lf 44535120437257) (lf 44535120437257)) (lf 132506789159081) (lf 3195173)) (node (node (lf 11068532865973856010252) (lf 9150503887250951602216) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100949364644900102929465414) (lf 1153035862943596552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773485231) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 810742501865848876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651826838) (lf 9372026963314640552008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 130852890460196) (lf 1827027) (lf 1827027)) (lf 136905775440087)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 1130531059751780372) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 17181868148) (lf 16443547845) (lf 16443547845)) (lf 2089087)) (node (node (lf 96218610196615) (lf 13690896460) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595131529) (lf 138004548747372) (lf 128106595131529) (lf 128106595131529)) (lf 1941613) (lf 3522869)) (node (node (lf 11142328850567594819598) (lf 819749696624312364) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716473473078771784) (lf 14496661516) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 1657386792527921232) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 13086867491) (lf 1335435) (lf 1335435)) (node (lf 8929043885775664726162) (lf 1080959575597514798) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879316) (lf 9076536752677232869390) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577880275)) (node (node (lf 42334217674757) (lf 13086916672) (lf 42334217674757) (lf 42334217674757)) (node (lf 417835) (lf 139646433230932) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 114360350015526) (lf 8523620447) (lf 8523620447)) (lf 206716307144808)) (node (node (lf 153933104447496) (lf 11677581358) (lf 153933104447496) (lf 153933104447496)) (node (lf 918844288368394372) (lf 1130537658029604902) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911015) (lf 1153030369411907652) (lf 16040911015) (lf 16040911015)) (lf 141304291885296)) (node (node (lf 101716168335525) (lf 14362083414) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162629) (lf 828752500516749320) (lf 59928820162629) (lf 59928820162629)) (lf 132507057823917) (lf 3260743))) (node (node (node (lf 11074084997) (lf 13423108168) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025301) (lf 1144013269855109172) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 828752501456273430) (lf 135804250415255) (lf 135804250415255)) (lf 139104933028021)) (node (node (lf 13758472325) (lf 10939531342) (lf 13758472325) (lf 13758472325)) (node (lf 4094074925) (lf 118756382826504) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 15973417070) (lf 1925349) (lf 1925349)) (lf 141303956185273)) (node (node (lf 1368227) (lf 136351522422836) (lf 1368227) (lf 1368227)) (node (lf 963880284776317062) (lf 2097179) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789404873) (lf 1098997070293794896) (lf 132506789404873) (lf 132506789404873)) (lf 3227913)) (node (node (lf 11745468587) (lf 810740297540993064) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 140749837500424) (lf 130305886822541) (lf 130305886822541)) (lf 62129856929871) (lf 3391835))) (node (node (node (lf 4764917767) (lf 16107724912) (lf 4764917767) (lf 4764917767)) (node (lf 105015777091751) (lf 138546787287104) (lf 105015777091751) (lf 105015777091751)) (node (lf 16644776136) (lf 140751985098774) (lf 16644776136) (lf 16644776136)) (lf 69826975260759)) (node (node (lf 1712271) (lf 1144031966183538774) (lf 1712271) (lf 1712271)) (node (lf 12819292335) (lf 1130537656284774412) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 15571026024) (lf 7047258181) (lf 7047258181)) (lf 2072701)) (node (node (lf 125906229436549) (lf 14362001472) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502125765) (lf 138003206422598) (lf 119310502125765) (lf 119310502125765)) (lf 8855486620552901755048) (lf 3211559)) (node (node (lf 846771849111306380) (lf 1080956277062533160) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 1098997065461956616) (lf 1712209) (lf 1712209)) (lf 1080995317913796782) (lf 3228009))) (node (node (node (lf 11342520455) (lf 94568939520044) (lf 11342520455) (lf 11342520455)) (node (lf 136901614297257) (lf 112156629172300) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056403) (lf 882806693040783396) (lf 2056403) (lf 2056403)) (lf 140204310421687)) (node (node (lf 12147925125) (lf 98967589650476) (lf 12147925125) (lf 12147925125)) (node (lf 1630403) (lf 1130494776001740822) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1044942878038360132) (lf 1892455) (lf 1892455)) (lf 14093884496544902398014)) (node (node (lf 127004935774343) (lf 136353133035596) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906121) (lf 17181638683) (lf 128107668906121) (lf 128107668906121)) (lf 62129722662989) (lf 3391803)) (node (node (lf 105015105872015) (lf 9298077842039919706156) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 972885281047347212) (lf 16174948557) (lf 16174948557)) (lf 141303419363561) (lf 3449251))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 1135001672419639340) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933395) (lf 6051198666989325418510) (lf 5704933395) (lf 5704933395)) (lf 141303419347153)) (node (node (lf 13490266249) (lf 819750800632234030) (lf 13490266249) (lf 13490266249)) (node (lf 136351858475176) (lf 1144026463994642508) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510321741) (lf 140749837729828) (lf 6510321741) (lf 6510321741)) (lf 135805189939383)) (node (node (lf 3691175943) (lf 11543412780) (lf 3691175943) (lf 3691175943)) (node (lf 55531042086981) (lf 1130531059885998102) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986864231) (lf 118761215950928) (lf 7986864231) (lf 7986864231)) (lf 9445881521099734106334)) (node (node (lf 6715398561535624495238) (lf 786510) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8560262142083443753096) (lf 1130538761970434152) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 59930162339885) (lf 3473729))) (node (node (node (lf 872488965) (lf 13087637548) (lf 872488965) (lf 872488965)) (node (lf 11363716796102272647188) (lf 1135006070465888308) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 47834326425623) (lf 1098997065864609806) (lf 47834326425623) (lf 47834326425623)) (lf 68727329415253)) (node (node (lf 1207006484530044932) (lf 109964249694280) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 2056381) (lf 1135043453861691488) (lf 2056381) (lf 2056381)) (node (lf 17047478486) (lf 17181229094) (lf 17047478486) (lf 17047478486)) (lf 141303956299961)) (node (node (lf 1548437) (lf 136351119769646) (lf 1548437) (lf 1548437)) (node (lf 47834058006599) (lf 16845930564) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1062968272469459012) (lf 1908841) (lf 1908841)) (lf 3195139)) (node (node (lf 101716168319113) (lf 16107044960) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344237589254090412032012) (lf 12349145096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127590573) (lf 3359055))) (node (node (node (lf 13221666949) (lf 639043) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759956) (lf 112155421147200) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 12349259798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1135043461982863540)) (node (node (lf 43433863536647) (lf 139651063988302) (lf 43433863536647) (lf 43433863536647)) (node (lf 16980091061) (lf 1130534357481406472) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 14497120324) (lf 1990887) (lf 1990887)) (lf 9445854497302812229816)) (node (node (lf 29140078338053) (lf 12214452278) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453701) (lf 138004548485228) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 1099005866923688040) (lf 132506789388489) (lf 132506789388489)) (lf 3244301)) (node (node (lf 15771984011) (lf 900812290088566824) (lf 15771984011) (lf 15771984011)) (node (lf 8707854107422429315212) (lf 1153029265873731592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826438291535) (lf 3440993))) (node (node (node (lf 13355786375) (lf 17046986878) (lf 13355786375) (lf 13355786375)) (node (lf 105015642742935) (lf 138546787385408) (lf 105015642742935) (lf 105015642742935)) (node (lf 778267) (lf 12349374500) (lf 778267) (lf 778267)) (lf 113038991888536552793096246)) (node (node (lf 114358739894408) (lf 1117024657037197379) (lf 114358739894408) (lf 114358739894408)) (node (lf 175926223028284) (lf 9932333076) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 129757942218856) (lf 15906709733) (lf 15906709733)) (lf 141304224719085)) (node (node (lf 8412526040113556504708) (lf 17046683712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906183) (lf 140754334302278) (lf 128107668906183) (lf 128107668906183)) (lf 7315742795) (lf 3391789)) (node (node (lf 1062952877763625100) (lf 7527082324569524437036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192783) (lf 6125057699778824273932) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946281) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 7896026214343152943150) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 90169483231246) (lf 16309182611) (lf 16309182611)) (lf 1153054011731837136)) (node (node (lf 11476770955) (lf 98966985932852) (lf 11476770955) (lf 11476770955)) (node (lf 499755) (lf 131948912312398) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 8560181053094384680996) (lf 8389369933) (lf 8389369933)) (lf 9150697582724241866934)) (node (node (lf 118209782145159) (lf 136350985551916) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926681079912863791333380) (lf 16845684774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 17181638840) (lf 6912794663) (lf 6912794663)) (lf 9408965512754617893054)) (node (node (lf 8486322024707295297670) (lf 17046683726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 1130537662861443182) (lf 15772262603) (lf 15772262603)) (lf 132507057873101) (lf 3195205))) (node (node (node (lf 1409392645) (lf 13087703092) (lf 1409392645) (lf 1409392645)) (node (lf 99517816152213) (lf 98962489589812) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672278) (lf 972867689397911572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727329300565)) (node (node (lf 1155205) (lf 112161125564492) (lf 1155205) (lf 1155205)) (node (lf 1466539) (lf 1130484879457419272) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 1044953871946678310) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141303956283625)) (node (node (lf 1810621) (lf 12080119860) (lf 1810621) (lf 1810621)) (node (lf 98531217785703672605851654) (lf 1769595) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 1153035867104346182) (lf 66528037642281) (lf 66528037642281)) (lf 3326211)) (node (node (lf 828755251310133384) (lf 136355548954736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 112713566560397) (lf 127552476479496) (lf 112713566560397) (lf 112713566560397)) (lf 9298240007368016167084) (lf 3391829))) (node (node (node (lf 1006706695) (lf 1597524) (lf 1006706695) (lf 1006706695)) (node (lf 1499191) (lf 6443089984) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 130851950936086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023543)) (node (node (lf 11745222795) (lf 136350381572180) (lf 11745222795) (lf 11745222795)) (node (lf 1564735) (lf 1130484879725854732) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 127556637229126) (lf 1925315) (lf 1925315)) (lf 2056315)) (node (node (lf 99517413531813) (lf 136351656640566) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 1130517868833275972) (lf 44535120453641) (lf 44535120453641)) (lf 128108474212521) (lf 3244303)) (node (node (lf 11068532865973856059428) (lf 9371846801737359360040) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535523106831) (lf 1153030365385375752) (lf 44535523106831) (lf 44535523106831)) (lf 140203907735783) (lf 3539297))) (node (node (node (lf 11208417415) (lf 918841537642201128) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925158) (lf 1080973869248528456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 14496858148) (lf 1810643) (lf 1810643)) (lf 140204444672231)) (node (node (lf 12013723795) (lf 1144052856904466556) (lf 12013723795) (lf 12013723795)) (node (lf 21475369020) (lf 1130512368053829652) (lf 21475369020) (lf 21475369020)) (node (lf 16443613413) (lf 135255768875116) (lf 16443613413) (lf 16443613413)) (lf 9445872513900345000124)) (node (node (lf 88859811120682653817520134) (lf 13422559304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 1130537660848177232) (lf 128107132035269) (lf 128107132035269)) (lf 16040943819) (lf 3391797)) (node (node (lf 11142328850567594852390) (lf 810742497369554988) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62128917192777) (lf 972867688861040652) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792662171752) (lf 3195253)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 12282388627) (lf 95663954706478) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 972867688995258382) (lf 64327135043605) (lf 64327135043605)) (lf 16577896691)) (node (node (lf 909820592747806859) (lf 1135007172595253302) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 516139) (lf 1144031961552699476) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 1098997067341004836) (lf 1826911) (lf 1826911)) (lf 66528440393833)) (node (node (lf 963870385950048390) (lf 100067235512366) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 112713432342661) (lf 1130531060959739942) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 7674737355146901635140) (lf 15638257831) (lf 15638257831)) (lf 141304224751857)) (node (node (lf 57727112241161) (lf 16643981396) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 140753998102555) (lf 44535388921869) (lf 44535388921869)) (lf 130307900154029) (lf 3162439))) (node (node (node (lf 4630814725) (lf 1335360) (lf 4630814725) (lf 4630814725)) (node (lf 134702859493557) (lf 1080962874132398132) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881943) (lf 17181081620) (lf 122610110881943) (lf 122610110881943)) (lf 136905641320629)) (node (node (lf 1679501) (lf 1144026468625399884) (lf 1679501) (lf 1679501)) (node (lf 4362575925) (lf 1130511267736879112) (lf 4362575925) (lf 4362575925)) (node (lf 843811) (lf 1769656) (lf 843811) (lf 843811)) (lf 136905641238713)) (node (node (lf 352291) (lf 117659824472116) (lf 352291) (lf 352291)) (node (lf 127007083520135) (lf 16846274670) (lf 127007083520135) (lf 127007083520135)) (node (lf 108807456308923179341512744) (lf 140751985492038) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)) (node (node (lf 1044936279962468488) (lf 139654620758136) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912724033677) (lf 891813890416492552) (lf 114912724033677) (lf 114912724033677)) (lf 9298240007367613317292) (lf 3424599))) (node (node (node (lf 1543626759) (lf 786499) (lf 1543626759) (lf 1543626759)) (node (lf 11437512784544503578646) (lf 6443139136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644776150) (lf 1071957876451164182) (lf 16644776150) (lf 16644776150)) (lf 69827109511223)) (node (node (lf 1171597) (lf 117660831187030) (lf 1171597) (lf 1171597)) (node (lf 4228309039) (lf 138003205947404) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 129756331606096) (lf 1876069) (lf 1876069)) (lf 2089211)) (node (node (lf 125906229469349) (lf 13690830912) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 1130537660042870852) (lf 57729259970569) (lf 57729259970569)) (lf 136904835670185) (lf 3227941)) (node (node (lf 130303739125925) (lf 9298077839840896450600) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 1044953869933412360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773452463) (lf 3342691))) (node (node (node (lf 1122313) (lf 819749701120606252) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 112156629123148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 134151425392676) (lf 1827019) (lf 1827019)) (lf 136905775440055)) (node (node (lf 5704425477) (lf 11275075624) (lf 5704425477) (lf 5704425477)) (node (lf 614467) (lf 1130533258775068692) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 17181884534) (lf 16443547813) (lf 16443547813)) (lf 69826975227999)) (node (node (lf 127005338443943) (lf 117661435084876) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668971721) (lf 138004682965102) (lf 128107668971721) (lf 128107668971721)) (lf 68727060930667) (lf 3359031)) (node (node (lf 96218744414351) (lf 94563235004460) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078755400) (lf 127552744914956) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 132507192107241) (lf 3277175)))) (node (node (node (node (lf 1335443) (lf 117660831105059) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 1116988373153349678) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 12349194254) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9224480056519836713138)) (node (node (lf 1206988890263601156) (lf 117660831105088) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 94905178124558540946620442) (lf 1135039055815114836) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054863) (lf 14496874534) (lf 6376054863) (lf 6376054863)) (lf 141303956300021)) (node (node (lf 18790662164) (lf 11677630510) (lf 18790662164) (lf 18790662164)) (node (lf 8412634141899923931268) (lf 1130538757541249062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 972891881875308612) (lf 16577781959) (lf 16577781959)) (lf 141304291852528)) (node (node (lf 128104447402149) (lf 131955757547606) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 972867688592605192) (lf 44535388872717) (lf 44535388872717)) (lf 139104396091597) (lf 3293511))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 13221568645) (lf 13221568645)) (node (lf 103915996881045) (lf 100062001102902) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 7231862349700968775702) (lf 118211661586583) (lf 118211661586583)) (lf 136905641205941)) (node (node (lf 112711552835717) (lf 13087014990) (lf 112711552835717) (lf 112711552835717)) (node (lf 8389107765) (lf 118756383612936) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 16376070260) (lf 1990885) (lf 1990885)) (lf 141303956054201)) (node (node (lf 1400995) (lf 138550545711156) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 2097403) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404841) (lf 1153049061915164752) (lf 132506789404841) (lf 132506789404841)) (lf 3293449)) (node (node (lf 11611234443) (lf 810740298346299432) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 7305793433487435923464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826572574799) (lf 3539291))) (node (node (node (lf 4765048839) (lf 16644333688) (lf 4765048839) (lf 4765048839)) (node (lf 101717107859607) (lf 139646433132608) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 91270471270436) (lf 778333) (lf 778333)) (lf 69826975260727)) (node (node (lf 1155209) (lf 131952334995552) (lf 1155209) (lf 1155209)) (node (lf 17114325175) (lf 1130538755796418572) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 15839461484) (lf 7315693637) (lf 7315693637)) (lf 14020088513050675347548)) (node (node (lf 6641602578041397330052) (lf 786496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 110514274869385) (lf 1130531063107223622) (lf 110514274869385) (lf 110514274869385)) (lf 9150634525732254580904) (lf 3227943)) (node (node (lf 1062952877763674276) (lf 1134999473396285480) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412365) (lf 1108004264716713992) (lf 53331750412365) (lf 53331750412365)) (lf 1144046262788374702) (lf 3309929))) (node (node (node (lf 13490004103) (lf 107213927219244) (lf 13490004103) (lf 13490004103)) (node (lf 136901614280873) (lf 1117004865827668044) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056395) (lf 891813892295540772) (lf 2056395) (lf 2056395)) (lf 135805995245751)) (node (node (lf 98966046916740) (lf 100067101294636) (lf 98966046916740) (lf 98966046916740)) (node (lf 1663171) (lf 10066550806) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 140750643200068) (lf 7449944167) (lf 7449944167)) (lf 14093884496544365527102)) (node (node (lf 100617059360903) (lf 138552156323916) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262142083443769540) (lf 17181925592) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68727060930637) (lf 3350935)) (node (node (lf 131403384938639) (lf 94564443078700) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 972891878117212172) (lf 16174948553) (lf 16174948553)) (lf 132507192074449) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p23992 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbec6d74d75892235d2606c05900be303273dc3b7063d39e615782ab04dd1d2e3a5878c83cf06844f941e183c20a940f34e7780ce36a273ac51b1b5109d61b482fd087209d2739c5690b5939c6718832e9ac70b746b14e6f80ca068472147638efe1d8a736c0eb004602dc2498391078939ae12c82b484d714641354e019c0214da734c4a51b89399e09e82610a420622721c13d1c85399635f845a8fe7147c3f94e63883239863e287af900e1eba188c2f3062105be09a816e84d71c04344418f80de04f4135818e93e704f412f89f29cbf01b41a14e399c721eba721c5211c85397612f81149cb71f7c39fc7c10e7e01ea72ccd871c351f863a087e10a6d395e3b184b90efe1f5a70fc0711c3d372624e8dc88fc7200c3f1474b90021d2a72ac03b0111394e0e182008ef7204c3bd829e867f0bf428a836b067d394609e89f28ff3199c3fc87629c9f19e4139432185f60c82726c32f019a1d3c3cd4e4b897a1772724c47b08ee1112723c2af0401387e28a82fd06ce387a226c44d0f3d0eee1dd83af090109a633484d484cb099413482b48ff31dfc3fc47d390061f4c25c418d827a06323f8c8010fe138d62758e349c8b15a42d84e4384c20632720c2f3005a0c4271fc5690bb938f62fb85110bb938d617d8e349c07071415a478f9c061e3a286c1350a1a09440b74e35808e38d271dc1350a1e05ba6e0c5171b8138e640387c5095538de21181149c6b0dc419040e981d2045a719c42b0c2a199a718cd8f0f3111363e08760886f13342f14433886e10cc240444b889611d42264da380e6368a717c61709ea1352716c4f51bed1d6e17d875a944f09445134e2b8a1610ac1984e298f821cfa713c063011109d628f8067068109ce13982a904e9389627486b50abd388e27486b70abd289e09a8a269c4317742f187150e151d7e3af874f8fea1d3a70fc43b068138760068009022136360048112944f141402d816e86770bf419d424d80da0cfa124c24d054609224f9c0731b191fce21c833a8ccb12e433287d310061fca4f2c36f09d615623f6c7ed144e0b044f247ed85760adc15c89f2823311cc23682df0e15045608c8015022919363398dbe8c8f04ec020815e8b6f193425f86468b6716dc25e85b28ed31fb43b44e1b8a0614e20f9c1bb03e5386627c81669c2f0b741364e1581d6044a3f0c77f0fc1336607580fe8d231b5c36a871a8d1b1a34263869099af335c66c85e719a9384e09e818f8a42063a12bc257102e1de63fe87788fdf200c3f74e11827e06fc011479780aa1e5a707c01709a9052625a84b702913836287832f85ea0cba705c2f500be0cc2704c2110569381e09e851d09a9381603d87558eaa380e401873a9c0317843ec4dff9bde1ea23cbc2f5065e01ec3cb88010e7137f659c8697167537ee1ac834d157137e620c88090f631ff43d847e98da21fa26fbc2fb06e600fc190461d89aa1b6430e8480900b14442ad479382661e4c0a64731900a1cc43e284ac9beb0b4c17447fb90121a64399c7330ff537ce15d86e09be3122436f430f85e60c3a195c2f5065537be40087969bdb04cc0a446e18da21b826f5c44f08b137a636882bf0dc1379e17984dd06a60c3a1d3c38b090e0e9a6f2cdd90959378e36b84a50d0a1c2a6f0c55107f2184a6dcc2d31b71377e36986550df1377616085890dc9376e2578dd985d6375e3e587cd0f11375624284a89ba7123c2bf87e88de312443784dd18daa1bbc378861709de13526e7c13b007a13dc11d81a702c91ca6023831c8e4f001c39487269b9b15bc1c94dcb8dae19a438584750c3d372625786ff1b8f356c3e147518ffa1d426e2c2e10e1d370e276819f0ab9370609e825f034606326dfc2df0e1136f610c82b49b7708441374db985760baa6dbc04701fd36d600d81129b6703ac08b470f8dae1c3a6d8c4f107720c8a6d7c4f900920c7a6d6c0ed056936ae022824101fd0cf617e833c9b530bf419f4da78dce1c826d1c2fd1b4508c611884f70c36192a36fc6d10dbd36962b485d89b47148c19f4da1827a063a6cfc0ef0221367607581109b3706f4103434385fa0d0a6cccd8b095d365e17e85230685365609e8523031d364e0de85a103c51d1e3fa87468f4f204c3d347758c2e190a39bc7370ee9364636a86f09b1f200c3c74d8d8a4606323dac8130f691d9e40387669b1735743e247b98f9a1ee23dbc7330f6d1e4e3c987c10eb1362624883c68e131b5c3844d878f1e200c3ed4d858c560afc3714d838ad216ba3f5c7eb0be136063b887fd101135fe0de82028ac7144c2ac45618ac212ec2b14d7d897612f42ec4811813215d46bb47eb9022204c3f347358e6a1faa6bdc6d3094616fc37c4d79827e050415a4d77837a078a6aac6d30b7e35526bac6d5059616ac3794d738a5e17ca6b8c7d105cd35be0a78d6d858607726b5c2251ad31e0c3b7c8070edd359e17f830109013596202842e9ac708446b0c1bd05860ad23e8cd5d0f051d6e27a83208bc320043ad45df8bbe13142f0478b8e6e1e2a392c7250fa212e23b5c8130ed5357e07580228fd317c437287e91abb201c4024d5b902620426acc2c303bd355e25c87d910021f426aac2d509461bfc6a9c2eb1aa32044409878085df126c4c542ed87ce126c257428b85de0a2c17644b38b8617ca258c4b308be12c26a7c2d105d9) (ReplayFast.packedGroup 6 0x133425e86489903009c027807a98ff03ac11c80fe93e706744f94c7d80920c823f0c02700f50ece3f0807a875711541d583b3086310d42188480879307b41e4436f89d60dbc3eb4c65808e1d6a3ebc0430fad310e0d484ed188308e40b24c3f89d21abc2ac4c3d89ca0c3a1b1c51506c530e62728e7c985f0e3c2b94c2d842209c23cac7950e8201ea1b1c363049930ae291818a983b13dc0b24c1b84220b741384c1988da112260bc4bb1b51305601e808898270b0c6bb4c1181720f0a606c065011130262768162980f13e40b24bef8556078a5f6c4f902c50cfe033833e97d700f40af4be7803603fa1e4c505032e05b21e1c3c308e20f225f2c5a30c191fde26e8e5903351fd60ff84b78a3a3682196c1ff0fed00be31a84d4804b303c3fa84b7034a019406f8517031607a4012837506fa0d14636802f079e01646458bef01160e7c019832c896f31b401783cf00b200941a280df18de0dcc25b44b580660e7c25a49c5895a1ea639587c4896b0fc43d587a91b1e37bc25a48078bd631d23c8c211048500be0128c6d138a0da4017880701be2fb4045819b00660e7c3c88747014127164e28c8c97c7071426a4a73898a16b24e2c7f500ca365a047c571011e0722403c9c5100e323a4e2c36906d63252409cd870a651fd66078c5f0fea31b4012834501be0f3c71747f5804a1fd4635480786fa32323fac36918dd1d96273855a8e9b0e746f3474b9d0a0fc2017c74b06d200ba3a5cc8d06be322a074c2df0569032e0318e1480af146c1a1402f86e63222012cc6d01d2303401780650682015c6048c1500ba032c0448025007e00e401d8c1317c6301c1cf874b1832145c3fa8e251822306c73784e1082e30741898e310f991d2e02e8e89085630747218c10819706846084057805e01941a08c6d0196015c1e7881280af31b40748c0d005e01941a080cb034a0224012803f0072145c0c581e90eca00ec3a687f51c4a324c02b81e918da31f45f58e2b185632140458417019a1d2c18647f58a2e06946458c811cde388c6178c99192e10ac20b8a728e9b015c6448bed185a31fc0458e8b1c460334648874d082e13846c783128ecb310461f8be5079e0164045839f065b39ec06640cb805e01941a08c0d01d231b40658057065a022401f803918d60f3c25b47279bfe0fc225bcc7118d239c45f4432d9ba600ba0cdc033100d032e03283410196022401f80391885032e0d08c3c805f31940178c111926305a017cc650a4e3034074807718da36143fa82f5079e01647478c39138a037c5f3808b03361d943a980cb0e9a1d3c3cd832f065a12dc0828727005e048a747c7f518da0f3c60680df1c5d3a3627083108feb31943fa881390263232632cc0f181a03a46368e8101be3a3461d805718d638bc6328be70a06022c197879b0e9e032a746c3cf18d5324e360845a981b31bc6068c9318f53a2e1ca839f191200fc275831e981b3a046064e898066140c4038e879c620cc2738c033100e140c7384c4397ca310c6208c3f0a060f3c02c80331ce2201a742c7ad0f213a0e3ec85329d03019c19e47f580ce1fd273fc391012d39f61cf830e9cf71d343a78d8f0f3612d618784b5065d03a603180e9001a044a717c0591cfa1e6c3a780cb01162fa2715cc7d073e2faa074c06301d202246c2c1ad18cd03a6031808900c60cf46368d8501be03a46e9c1a118cd03a60d880e918d60f3c60b845b04fa04526e6c78105d10ebe04883af1b9936ce6ee84dd006a1f6c6c783109b0b018c19e8c0d9ba631b2074c19118d6317c0748d851852093c6d940e9981a0bd46078c5f17d204d47068d85011600bc3d0824f01d21cba6efc503065d377626e85369ba731ac1a68c709b4b37fc1fa4d859c1a11362268e3a99271aec22d481388b61aec6494807873e379a401c4f1063d200605480228ffb14446d247f78a3a062a1a0c52306811fd628a83408fcb1b446e947d785f639ea3eac2fb1c5d1f3617a8e2a8f971b446ee47c18942377a1d3c3df074d0536099814c829704cc0a5430b85e60c2a186c2f306190c4e179831282e304d40b8433185ea0cc20b6c13502d91bee36986fa8dfb1b4c37e46f98da61be23dfc6d11b091b8e36886e2865b0bd419646e58da21b9237fc6d30dfd1e963e687ca8eff1f343d247538f9a1d4a397c77f0e5d1d063bf87408e5b1f04396479f8f821e7a3a4c7c10e911dc63fe87708e57201c395429f900e0a7a3d1c8070f451df6409877c8eef204c3bb47bd8fca1fda3d6c7f50f591d1640187448e47200439144b98fae12e23ddc7d5097111ae3df846a8efb1eec235472b8f7a11aa14fc77d053d001e39580068e471c8c003472d8e5a001a397c72f000d39f6287805f079e0cba71dc05f1c75093617e824c9c3304ec70c4e0d80be38326e6c2ff1b991bc636a86f08e530bec3944db185f636c26e1c5171b85187e36c861e839304fc0e447078dae1c1a385c6d70e151c3636b870c831704f40c54189827a06221c9c2ff0725059e09d816682cb04ec0b24161827605820b1c13b02c5061e09e8186863b0bec18e432385f60c8a2b9c6db0ae51bbe36a86ee8ddb1b5437646eb8daa1baa1a0c2fd068108760a0821c88230c04208415f8276057a379c6d50de50c7e17d831e86370bec18d4dc180de37026f1c2df1bc536560398d949b5f)) (q (ReplayFast.packedGroup 6 0x3f0616480c11aed3efe2e9860a824304040904f098afe3c227dec4d51f72060413741e5855e07927ddc22f03c9189e31387d29f7319b433b84d49f6f053c0dc4fb58b9a174426a4f3d89263cf225ac347096937263698dc89f0314147c04f4f85763d3a7d9c48508391fde1a687f69d130d34744428f89ea0a3a76cc2db1db13dae24c8d649c03136c7004f458a2e3daa702c0551c0930e61ef8f448793014c1e44031806230e274fc2d91d3d3ac61638eb0987b00dc61e4e4380be390a77ec4951df93b6e2468eda9ba700d46e94c93808e324a3f9c2fd0fe51f3602e87cc9bd335c46f4421d846608727cbc4f51f2d2fb60248bec9e6b125479a4e6f835639ba1a0c073068138660248e189f631b5416686f30b4a164c240840b09a93ebe17085d702ee35fa7d6c48707da12ba762c49d07ce3b127d5c1731c2d3a7e2508e9e9f5319b433b8f50851f0c6c249828e9f4f12742564fa5858602d46b1847302613e662a98f989f470f9c2584ad795ae12026e3c4ad1b8e1bf273ec2dd1cf93ac631e86ec811b080c103808d1d613e8615d8ea49c2701ac7094f9f808e3b327cec5ab0de13e6e17085d30e1109a633782689f3302d4164814f04fe35bc0dc82af00fa020c12180fb1c210ee616882e4875b0eb41dc8480843b03b410e4f97808e0c8a7cac5130d52157a7c9c4390d193e4628d85d89c03140434b853882db38040b64f8f80d2034a707c0191c1d0ef62788043077a0c8a7c5c4dd061d0d6e1ad8f8a9f1b15a428d85fb0bb936666cc86e49f170ed46d74f8984f604527c2c0411f093dc627386bd1ee13e1e03781129f0b13cc0ed81629c9b07b41e9891c8e7b0f4c72640a181421d1c39e4e0586960cba6f6ce051bd93e0e742830e9f0313640cb85369eff14cc6c3819a985701cc6154f7d8f060b927bdc7690f0d3de603280e69eef36bc7bac3b503c53dce273855c800b0e7c0024f718c06156a71ec5691c793dbe38886ee8147036c1004005868e00cc1f884b50f5600143a280a2861b1e3c1864f6d833e156a7b5c6b70346156a796c0451e593da626685b49c9b01647264f6780aa0cc27b2c5691c0d3d7e0ac81dc863f13c41b683b5063d3d767ae8f5e9ec70dd41904f61898a16d27afc6bb0ddd3d7627486b50ab13d6e1d18357061d3d6628b818a9eaf021c0d94f5582f206da7a9c5d11b513d462c7859b09a93d3e2448ec89dfb1c5c77e4f4d8e2e0b3424a8f351b2218d47a1477985a2094c17487790f093d2e36d856f09013d2609f813d04013cb61208f2c9e8f070c1034f45890e3bd27a1c5990b1a13527a0c6390c821352329c49d1d36371c25646238ca6188c34c4a63893212745314f3f898e12ec3244e9b85b23a6a79ec13118ca0f0a79dc53d1a5b0ccc1bf428f89ea319419080bd817a04c20eac47b08ee11220e8c1d5051e0742690c49d12cd2f4e6908bd3069634b2722c5fb1c893ce60b982049e6f09dc138817305113cd616686ee9e67101420e4f31892a3bf277fc2b91dfd3cbe036844e9e5b13dc0b34f2b85c2082633884a50e15081610482ab04091f2e2438d990f953ca62cf83be9e4f05cc1394f258ba63c62791c5b719e93c8616e81731e3f39e41014f1d89da059a777c3e11ddd3c6e3c5846a9e330b8438643a981320ea23b6c2530eee1db278bc52103113c5624487be9e2710340794f11828a088a774cee910113c3e297869c9e1b32ec3738cbe9e170af40a282289e13123c372416189e60582783c6730e153c1615282a1054605cc101870104dd3c0e27b84f30de53c062ba8efe9d37127474d4eff8376074a77ec2cd1b213bee24787ca9df31c542e9864c9def0a541124ef587160ea2779c63d0ddd3bc62778e449ddf0b542df84a30fd53bb62dc86fe9dd7119420e4ee98f621072773c101085d3b960bf8e169dc71cb43dd4ee18cfa1a0c76fc59d0b22135275bc4a11d6d3b7616a86fc9d73128c75c4edb857e18c437147b98f7210ba76bc0b11dad3b662e086fe9daf02ac0114ed5829e06ba769c211048d3b4623b83c49d9f0f04766c4f106413b2e39b87b29d2f123434c8e970dc53b261738ec78fa21b92762c5bf0fd53b0e23d83c48eff1dfc1d24ec187160e926c0c2bf1b021b8a75fc5d305c2080c035820689670f842594ebd9ab61bfa650c19319413aee3d9873704511ffe3c587fe9d7316fc37f4eb78caa1bf275ac62d0d313ace1c583d89d6301ac0114eaf8f4a12a2756c5a31d5702e40f14ea980e236723f5c7eb0dfd089e10782269d4f172437f4d819b020892752c48d0c521b8a751c4a31d393a8634c8733102d3a7e33186fc9d3b0b6474dc6570df93a6628b81889d2f1ccc40447b98f7220623bfc77f10193a5640487330d393a4e1c984809d230774747c1c10b593a36022815e9d17040432782709cfb05cc1004e7b89da0582738c071067939be2768e59807a058a6afc0691abd390e287816c9c6300b403d4e2f99160ad23fac06b0fe938ae028807a9c4b01b473a4e238bfe15726e9c4171d191cfe39f87609b2f13e41b687d6865b01ac1964c7d8082058a4f2c4f918f91d562ff89e482971d540a54c43808a310a10ec61b04393616037825f0319326602284f70482059264bc0430639324e1ae8320992313d41914c8f89f201241914c8d83920ad2645c571039132262288648990b) (q (ReplayFast.packedGroup 6 0x43661698db920da2442540c489090e121454050d78262008c23780f2a017091c30b906b201543563d284b0a1a70b442c48f4ea0b70fac82d50d185aa26b2778cf351de23cc22d8c4ef0b61433e0dd81ee8c8f2fb40b086470785421e843894aa057125481550bf89ee191254dd0bf153628ea85fc62b217d39f613e81731cf239f2866c4f70c95432e27981669c5f006c10b8e2ea193129438650c78282007c00b811304ed43162d3863b0dd93c662528f18a18713bc3254fe985923fa2860c1311932077285fc629146142f60f68ca6844b0adc1124e9d857a3a727f9c04503b93a761078ff288cf0aec37241eb9ab607ac2338e9c9fe703e4112461d8a3e18725f3c0f91e650a7e0dd82bd053d2a8e2d18fc2950b12ec2799064886f131c21b4a8380162f9a501ca03150a281c2c18aa29407280c2bf8ff294072a0c5014f9d85963e7285dc2cb0c6a1bba85cc2cb056942de13e826ea16b054c0f050b382a606c2858c1dd0ad242be27985ac812b02541c94a9b8c5a2a6a856c57503c142ae29380770365186e30d8644a153054c2d481e0a14f03d411150a5843209ba851c17305ba35fa841c2d52105103e207861e8ef3083c3bc4d81899613442ec4a918c62123407c8d80951f12842518a8c94470adc82f41eb841e07aa50ec2bf1e11285e09d813d0361054650b8a91144502fe0a880bf03c1285e5478a1d0b7e285a547c5c1151d428625d85da84af042c12b509f842e09c20f5c6d30cae07aa84ec7811ab63ada81dc4912075426e1fc85550c2540ee2d2863b0dd51bc616f903a805f124437886ef0b2616940174ae98c5a0892552c51509a92a465488aa495cf2b9c574829ea0eb05cc73e8205055e41d23b9ce7d055e3eaa049c1fb0125095e16c866304ae3a7a3a9c1230ea61dca0fac4f303e9426610b82b4a12f077c020909589da05920fac03d02c907c60fa829703e1424e27681e0a1231e0c1dc508f85b23ae2603c049180d30760f181df00823072846c2d51d71422e15c81ce9f9b17547e64ea18cae3a820e9c2b903a541a616390690de5239612380450489238647288e10b7e22fa541c589150542261998384815b02b473f5087821626720aec0fd02ba0922347cf190e121294290868ea10b14840db50839aa61bfa83ac70120e9420609f813d040541fe252870ea0fb32ec63381cd17e541ee6be8162a0f313cc2d7417782ee081283bc2110c7e18dc7de4e038db6380a83ac1f904dd385e0fb8e16a0e7139c2ad8fdf898a16ba7b7c6d91fbd322e163863d1edd024e0498c8aa0e318f43888f34817b124c16280bca0df1034240506d85720baa783c2df1e0d41ae12184f7048d41a612284f31fed419e1608ea4a0cb06c40dc80651b41418e7f282b4a0c312442cf86f2a0bf0b5417541eb85ae356c3bb81eb0ef541763398270987b0e7461e411d8ea2047282dc52d0be941662a98612a0af173c384458f8b96163a823c101023d3286288904697432e846388ca1175d2e865d081970332317a82ac53d0c19414e5d98ca7032631ea5d0cb9b032a2e82776c2c302b23bb281fc2c302b240fa828c5170ab5413e205866b0c6e3fe25e4c34917914136108826ca0972ecc61b811b18a541260318110a08f144c3875045855e0772821c2db1d6d2a3e2e48a8e9523170c548422f845e0ad2820c2110ce609ba81fc03903b940ce1a28538896f019425b4fed85c23fb278bc30308353bb605d81dc9d073bb410246618cbe19843928e82830f3c5c6ca818700de112a80cc2112032358c36c9032a07b0aec371503b8d0a1c3a81cc63d206f1c5c79a46fd8dfa40d625189869d63168438b8eb083d707ac37d50338422358c16e86db1f79163e2c78c2ea063053c0f0502f8bae37127f6c5d70baa3fb2816c7110ce604643774f7d8b46078277fceff05721d9c7be4ee78c9e3b9a815cd671ba140a62cf86f09d4f128c753502782e609ba812c46f08f60f1a811c5530c1540860a08ff0a03f06f417085d31f3601ac2908d7ea03b06046bf4ed188da3b4280dc6db03820ad280cc2c302b618fc12250178b72183280ac2a90542091a7f4c0c11fd1404e08c813084ab1c5432641eb853a07ac12a50119aba1b92109c2131ac1403e2a5863f0d913a5e3148e96817b03f405e500d80de062a805c643048d402607d80fd0045383e16f82110aa21c546e5864d0ce63fbc6f185cb0b9e09bc1388e0f1c0e0084089500788da04c2802c2d31245400e2b481dea0030b0c157822f03b93ffe2e189869c9712ec7254ffd8216047a5f1c2af054a2f8a7fdc2af054a09127fcc2150c3d3fde1228247008a058a43fc87d10fe13527fac11f0ea61e2246fc8df11c213527f9c58113f5372e10a86371b950db61e3836d078939a63388e689fe3084c0114fef8c7e1b127f6c2c31ac235e410a84d49fd718a434c4fe9892604c27e5c6831f953f9e7eb8009007e0d0c1c2406b840601ac1034fe5871e0e440e44be39af22f8c15a4fe385a2252a035c06b03193f86143814f03653f7e10a82b483cb07941254fdd856a35e40e084d49fb7056c0f04fd989e23f5e1c3837f00ce0d0a7eac09303913f4e0ac81e0845708ac15a4fd1891a16043724fcf8586124c0608131047207827e6c5d709a93f2e33e84d49f9307046174fc785a235c27e2c5d30aaa18327e1c2c91d55) (ReplayFast.packedGroup 6 0x1b6417e9108992717643008acc800715e400187d2963f17ac59b41a7834e06745924b15808a31fa56fc357162a38dc58e835b163e38043ed87df1b1e38a456f435b8db21b5c356835a95bf00b46e98ae5008a08e407f80eb1c562bf20d3c1a7161d289e23c82fb027613e423986db08fe187458f8359162a38dc1ae8c93163a2b9470080290fbe38a408d807b15fa013421d833c91cf0d246e9431f8db21b548b641a7834e0c7c55a435b8a3e10e4344431fa2d60c7c2f087d906b606444738b2483b71b6c36a8cef15be076c83c48e786a214145808a2716710d6e1ad8b30879313741ab8e4086b70c7c2f087d922d614145928191054e11cc71b835b22861d841e48e5b1b2e08e4098476189b62ce21e4cb2b06b2452429b435b863e1d84714916b03220d6c1e4835906ae2d3a1e4cb2700a638c21adcb251c6e0c7c2f087d922d614141ad836116510d6e89f8191164e0d5c29c869508b90c7e8b58b25035206441e4834506b20d5c1a88b311c6e3e4c0aa815704fe2c9c595835b05f604ec18f8505026a1b6c23f847908e62ca459c8b350c3a45a459d8b37229a185434b85e722b615944738d569f272c9c5958e5b9c32012602482b3054e459a1adc4d909b62e2c5b7835b16c538de36c86d504761ae485f43c983222c948b583c91c371414029816f049e1b5c59384dd16022ce470d85391c021a5459d8b311f26289c5944e1b805a396a580c6d90daa08ec86643c9a2d62c940c886db08fe1b6423c84730daa04ec17d84f90792192c30e8b3b1c022ce411d90bf0d662cfa325c3c90a0a2ca4513864b1671289e36a86d709b614dc70d85e50d2a1c6459f464b89f21b6436a823b0c950f268a1850500a605bc12787d907922cdc28d851916522cec5138e3716010f261e48ae30fbe38a4029807b004e035c569516d847642fa8b5cb2503522cca8b4c6db05660ab436b851b1c4a08042f151679b2e0c7c0f151658d7e2e2271bcdef1c6e143a1e9c6d90dae1a243458423049e1132066c05307a60332226c44d0a1d458e3048acc954b1b6c36c82fd154945860138029159d457e36a86d70d2a1c627adc02709b23d6a8aec3a3061d3e4636d86d71f211a4e21c8692a2b713642f38534a2b32dcc1a88ac0a2af2d9c8aacb5906962b328a9c6d50dae1c628a8cac116ba0d2c5a84c9389f2324a8a7c43b1ce14536348860aa297452c1a683531699452e5ad8349169d069e0d38b24a29317ac59491478a362cda8a2c5190bc5450e36d86d902760bec27c84d4a2832d7c5a9834b158544fe26e84db16ad3e0e1ce84df1f060fda89ec3ed0afe366289dc4dd0692386a89cc5110a3a06ca89bc5050a7105b6282816ca2430b542449120a26b12147d351338b823722898c3fd0b46183a897c2c10b0236627f6c6d71fd944b601684df06210c4e2728312a2570b0c6b0901b0bb939560318e549a6f34dc5f0834b1a513d8e05b83c29c1700fc7b140cd811607b4066450f8a1e382a894c1e91c85053601b814ca24f354c76e4793893a206476e46a98d461aa43558d0e86271e4c189512580ca062a71cc485093238e47994de9856e16046f44257841e095a891c49d05760b546ed512185761fee6ec8fa688331fec81e43998c52123c3688405093237543e187c50f5e357420c86e30dbe0a441cc877c9d8f0aec2c08ec720d9447e31e8eaea23b0f9c2df82ed223717c439a87c8a2330ba486ad0d50f11445e1708708a18b12c46ebcdd720bd30be2c98c2ea1030adc1744ee9893212b2664cedb0c623ba2662ccc906ae0d44662504184f64102707c27b1c1d3d1616590c4951f12745474ea785b63a9a207c4e91e89086e10d840e9f6312547d8408da10202326ccc4891b31408616290092042092a75ec49d1d7a12b288acbc306a62f5a670c24518ca090a610cc2119c2327a889c2c10dc544461508270a21f250c74f8966a0230aec808510d893a12644d2510b80de3852884c52309a9340e5da8349176d3326664834b199d13ee67e834b1a050c7631f84fa83cb079418e44fb82b613ea87bd0f5175f2f0c87b8bd697572ebc5d4834917553abe16386f290333abc40c4ebd9d7a1f0a883c2a905420912882c4b12207375c1455101892a1bca115cba104562ccc55a90ff832e2c3a87ec2d51b9143ee1ab8d1ea1eb43d4692834b1a6143e687a8bc321ef0d245e550f586a20d5c68c48d38912121446950f38576417a878c9e50785435e16290092042435a124cdaf06361ca427a8248a1df13a42768244a1db09fc38d4a5d8912121452e50eb857224420f2c04903c943a6243848511593f761638f410de5371e24e8dc69ed331bc64f819317593d8625f8f689cb30b148108247048a04ec8044caf89260efa654cf4f10c52e9609d8ba4992b13cc72c4c8389763d82631c2c31fb931863c18d5d20792e9609e81ae974734ac69c835117a12e76278831a846b0b7c33e90a4845708d411540e98dae08440744199974a2e740ca819917452e765ce819718c12e966418ca903262eea5cfcc95173e06540cc8ba4973f2e7c0cb8c62992b32545eb8193195d07961618043008e0792873c4ff0a6d439664d8ba7032e32e2871c2b90576220a525c489090e292a870c2c51fe335e47f882b4a1bf1f441454ce183da338286ecfa1057635c286dcd5d1df52fd65fa81cd18dd)))) (q (q (ReplayFast.packedGroup 6 0x2bb44e88af3034e1b544eb8e3715f218a44ea86bf15f503860d3839d073e2bdc7c28ace80bb13dc39e4003964a2cc471b8b391662000c02e8b9900cb1afc348405d9662038402e8b330d5a05c40328b0e82e31b6436b852104c21a2a032c5e50d5a1a440b48e37227e140c356804900ca0f24287842315d62c9c4738d8f0fb60c441bc845880bb2cc435680e100921b6c36c86d7116201941858503063e1a243458423087a093c130805d00be05c428785db0f4207a485f405d96222b9457e8dd300ba3a1a18fcb311162148459085190a422cc471b804901c21ab4458806506161b5c0b8824f0d1a108c1e4850e82e32cc471b88b1063e017c02481711bbe0f261e98798863f0f4c3ae417180be2cc471b913f0a0622c4024817107920c7c3ed83d39b1e189a1e4c5c317250c7e36b831106f218745c9430b8dae2d4c57a8dd3082e1e342f08def063e13f42908519162e2e0c02f850f1c1a108c185868c863f1b6436b86890d16108c130850f162d019635680e10092069c2dd82391d1a12ec279828504c201945998acd1642065c1e943118cba14da185c24f02e217242e18aa080070384192862f0bca2c94001830b16e620741c1430b80062c9431785e50a1603840248e3706f20c2c1888ac31592137434b85330fb61f646c78def11ce1f345578b1515610c463178b2500060c2c71b850b01c201240d383110b76135c279831f07921f6c3ec8d8f1bde1f3458a8b091eb60494568431f834e16ec27984d7005a01245c08b15160e1f343cc8d8f061e0e8c0928ad8862318bc5928003061638dc28580e100920c445c28af51ba61e346f78f670846459422b43119c6e142c26e83c90fb6363c0248aeb1ba62ce2185c0491c6e03845a9913f0a16179418f85330fb237bc1bc8ab71ece108c22b86bf16b1000e592862f0bca142c0708049034e2cc471b800316a60c7c89f85330fb237bc3e68b030d9e23ac55b40039c6e142c02481a711be1b3c47484dd00062c541858ac907921f646f783108793179402488c50a650c4628588ea861713742f2850b0d2e105c29987d91bde23ac557400391d213742f288df034e1b3c71b850b05ea012400185bb06162b2455786971026374a185c8ef1c81000e26e8049034e12ec2798d8500062b245c58b1d1c82361c7c0400389ba185434b85330fb6363c3f783c906220c2c3198003158923a607088df034e1b3c71b850b00922e1456188e911df1e346f788eb9ece108c22a48e98092374c58a8af491bf11e4327847d064a113c22a48c58d2e2ce2458c6bf22a5207601e8b5109ba142c0248dcf16f21a5c29987db0fb2363c6f788e70f9a2bcc63f8b048d9f00f41bc8e268cbb2b340cb8b208c5f0cbc59f4627972a2d644738afa8b770114620432f8daa1b5c38e420b816a35da070c3dd09da038402a820b06ee0ffc1fd8aad11de15042dd8b7b065e2de43578b7e865f1b5c36d85d916ee2d44555813b0db2135436786d5065e23a447588cd11be22c4460848d0dee104c254838b0f5116ee3518b7e865f142417a80490daa19742df85bb065e231445c881d0f3218bc31348ef84160ddc1ff86d70daa1c645bf473d8db21b54321465d8daa1b5c45b88ef0afe2dd2105c0dd0415187630e85c30b9229d230eca710b8229ba105c0e315a6069c276865d055a0acc10380490db61b64153813b0c3a078c6048011001213547ac820a8c3b069c276865d009218145078dc3041713f459b8b0f15c6022c0f6873c81c30394070406585660a9c03240e1834e458c070856106ee2b02070cacd0d762b02030c54109a901261a2820b00c2012430e8daf22a2283450880e122a92ab636d86d50c0a16b2508ca11069e0d2c5a74a1195760d1c55b4a0d80c20d1430e8daf041601248a88ab9169a0d545ad80e116cd19762888e228c3b0124030820b068a27948a883bf22ae038636a86d701c10efe0d3847f08e60f047c283be81c31aec304871880930384030820b22822b0c5af834f22b201245b540e18416018430e8345034e0acc15380e122a22fb46d780b91eed18766fd8abb06a22d6a070c20b00c237ec070835106922adc0248aba81c3082c0308dfb15722d6c1ab80491699019607081e280c3082c594865d04160394556914b0c3a018c032806100320d140d386db0db211e423e813b141a13b426a8a1109763e5429d8dea955b19741058345034e2fb46d782b300c201941538ead1652284615682b304021b5c2ef8ae3161e393459b4049834e01245f64a0f8c0a1572506cb53068e2daa32ec345182918765a88b5d068e2da2136c1a705660a9c0af816509e6078a105c20b068a09b219ccd57161d0c7e34a869716820c7c5ab426d93ca2c9a105c2fd0db60acc23f86d908f20ab423986d7056204ec1798f9309ba0d5c1368d570c3a135427e851b182e0134038806d00ce0ce4558827704162ab45598acb158e09440f68135141e283450881710b8a197472b4c179f260d5c1a28ab5182b069c60a426d9f260d5c1a284f709e612ec26e82f3055a0ac41268c17009a01c4039806715622acc5608ac515922ab42829169158e15940f690cd15960d6c1368692a19b04d430a8251097242fe3b18170a0f3069c0444f9396662a9609d84ed15491a4e36c86d70a3e1a4a72dc60116cd38c66c38dd29b2f00b43a64d578db6) (q (ReplayFast.packedGroup 6 0x4ec6ab84f717163804677835b168d04d600183dd077e01240d389c301c3091c552800502762ccc59a819709e60ce2002c005048d017617e86db0db204ec279914709a9001655a803d034e019c59883690111000e02e8b2b000a000c02481a702da2d345af82f309be13b40708c4316022bbc5b18dd30f1a04d45b386090d7a156a09ac4fd0a22144c28b8b6116ca2c4c2b28615026a1c920b6cf9300bb2cac00181db00ba2d345aa8f910c022d6202ec1db1656017436d86d702da05c4563851b192505b600180e5157101760ed8b2b000601745b080e116ba396c4588b6681c3000c5a1405d83b62cac00284d90092069c02e8b0101c22e3c0b685e5065e2e4a0b6c02d05e6136436a86d702da2c6c09a8505032e014c7c087db0fb22ddc6c785e106c20d6c8968f8b02de27344e78b910c5215e4330416d9ca2093c1308b910a021a5c30a85330fb22ddc3f883610cce108c1a040e18db61b5c28d85e30bb207a42f280e121fe012456f805302d901760ed8b2b06160d8402e8b488617076c59586db0dae2ddc28d85d90c022dfa0edcb2b164a091c0ed80050bce0c2c3ec85e100922ad40708b0f032e386a185c00500922ad4070826b9f022c3a123c0031651076e0018b2902e300f4033836520f103860d3847908fa148c728807313e609846d4834306c21122002c00316522a9459982fd0db61b6436b813b000a146c26a85d909e618045c6405d9b4645a2002c13b000a01746ab84f316690176587819701ca2ad2002cb27000a13740248b3709fe14e46ee85e522be2cfa002c049034e1f6c6c78b351f0a2b4c0198f8b072a02a43038b3e8007076c36d86d7000a000c28885d90bfa2cfa001c005164e03841ce839f0006069c02e8f850bf22b8202ecb2701c20e7459a400380060efc0548b8100ba05c2070cb3300060efc07080a9000a0c9402481a705660a9c36b817100ba02640f18247007a41ea123cb35070217b453641718db60acc15686d70bb2177c28e820081c32ccc00280e10bca012402e817115c501760d3832d15a62c3c02e819701aa2ad20b8c3cf0e4e0182070c005164e017400182470c2617940708049034e1b6459a8b3315c6137c18f8171065a1e3434a8b0f1bde065c2878ab5164a108c6e7826b1bf9091e00285f9167d05c628184dd1efd038602c83cf0969001659b8003077e2c9c1e6800501c22cd4054c6db0daa42ba002c003077e2c9c05485e502e22c9c0d38f85000a00d61cf8ad2800b2c9c1e681a71f0a000c1df86db0daa13cc2da81cb000a13740248035061e363c1234005800a2b6201ac4f3034e3e1401a8033159e0bd62dd8ad4848f0f3402487ab07e105c600183bf164e1834054c4ed079a1b6c36a80a90b5a2cd4070c39d0bd229e2054c4ed00921b6c36c813b0bca02a41ce839f166a069c7c28310815329e453588ab0a7a1352030c059079e377a02ecb2700060efc17a8049034e1b6c36c86d50dae04ec030803500ba137c0b884ed01520e744e189d710de21b44ec830f09aa1e3427e85410a22144c29e89d513a617a42bb8b910ca21c92054c17109da01740308003077e01240d3813b01521b6436a86430d6e2d12054c6db0db21b545b780a9082e03844ef88710afe135429e89dc82e30174030803500060efc02481a70daa05c427b82470a060c2c5b7841713be27442bf8db286171d346c383c8848f2dac5c2839d082e27420b8c05d09be018401a8003077e0bd402481a70db61b6436a86d7027605c41238b6b073a275c437886d13b20c3c4e9857709aa1e342f484fd0bc22e0c3928e070a322c5c5c3865f1c75091e0b8805d00060efc0d381db073a17b44e941db80062caa0b8c05d09be15d403080350006012436c86d50bca2ccc28185371b661f6c20b8d8f0c261d345b48b6f0d62190a02ec06100060efc02486db0db21b5402e8b6d09e616b42f2830b16d6140c6d9841716d22dbc32186b116e1017600183bf0092069c09d817103b613dc02e8695048e1b6c36c86d516ea2dcc2d6853b0aa221ac26a4247834e11fc23c847308fa1fdc5ba8f8515ad076e030817100060c9402481a703b6149c1bf89c7082e2de20edc06100060efc02481a703b505c60308003077e01240d383d302e2076e0ed8379082e271c4388b35034e1b6c36c86d502763e142798ad909aa14f42d641db81ea0a9c2398099026105c600183bf07a601840d38171073e274420b8b3882e3018400183bf07a610f434a850301ea01240d382a70daa0ac41bc8dd3082e1a5c3c689df13a236cc6f7862b0bca0f844de81db1c1a091c0b88b0e887b01243fb913b1c620de21e9c6d90daa13dc32186950d621ad45c487f7171a069c7c28ae08793140c2f68ddc86f3069c5c58f8515b903864eb886f13a21354314854113a902a636a89c7139a18a45b489cb0d762dc2030c06101c201140d380a900062d1218fc03322b90c2e3018b7080c3038418580608623180c570430b873e0e741858ad5034e3e145a3430b834e16ec11c84f31d1a02d456d406181c2011400183bf034e274403080a984723a3405a826c80c3038400183bf034e21bc36a89d70092270c64c8045064a1b6c36c813b061618a431889d5137602a41c084ed00c102a643782b308fe01fc72c80a901b6025a185c0e1034e32645a540e180060efc0d38af101c2) (ReplayFast.packedGroup 6 0xbec1e945219a26344434b8d1489c302d409844cfa23612c225ac00303bd11f623e8ebc89570b1c779447d85aa20ea1f8c49d10d10c7e18f885887a7124c1e9432985763c2218fc01910ba20ec424830ba2063e8a180c27d1e4d0ab617f82fb016e124c1e383c10aea0f746cc420b8592082a08bc351178100863888f9c80330c2c18083f106161c5436b802100320c7c7838d670652045c241847d1086214442488651066213c1c586d1080a0ab458589c4863f212424b83f106161c5441d82fb099e188479a84b51086214443283df07160aec25587cb0f861f143e788270f4e35743c580b50dca0c4c18f883307fe095441f85b9064e0f52267c49707e2210c428848707be12ac3e28d5d099e40f443244cfa07220bc267884e861720ec1858713059a40a4421884907be4412185c3f1107612d427088b3116a22b47d0880d0f4a0c2a270c4b509c1143e209877c89c3138442444fb895a0aec6ec43c985c20f22270c86107be126c41d84af0f8a35744328fa1109d137e15b80f90c5a3bdc17444d987be12ba267c0f91c7112d62448487116911f624d884888f3168477e44738b3e3bf222cc2cb0b421bb2224c14518cd05c61fe849102e110f603c81228853048c3a8878505d10d061a084fb17750c0617e802100320c0438a8de3094a19c4088844e882b03fc09843f185fe0bec24983fd07a702dc1e043d181320f8477a43c98ba6081a1dfc493016e04c219cc2d506710ede24a80e306f30b34098436585c235fa1b0c49119150d6e10882df20b90d06681835106ae33e219cc2b7213a417a197c2bf1ae23b6a194c6d5092a359a18fcd2307463002189c2bb07710c461ef87ca861f1544309430b895a126c45542f59bae3e9a136c2db1d7909ae0d0818c83b70b7c820417185fe0bec79441658356059208ec171199902a615581dc80230bec0ed826b002202a408e81ad19f60d1c68341db85fa0bec68c8011015209ac695835303b509ae07280a884570b7c83a401181520d1400c80110111047608e8d1f069234e208ec34d068e3492054c2fb05fa02a487a822b023a09ac13642f3998e0d2c66642f19cc2106a135c4c105f60bf405490f509920d1413542ad82162142136c0a905fa0bec680834b19f509ae2ac86bd1a6d04763048d36815308ac054826b0c120472135c2fb05fa34da123c0370625047617e82fb175d02a61a284c905fa0bec05490f904da2f5a054c2fd179602a408e83271171047617d82fd1a6e2f741358417068a130426482fb05fa43e45eb855901522f2c193822b07ba1a8c5ef842b085222fc6ea811d0f8d02a613582fb05fa0d1426484c121f22f2c5ee8bd709c2156405488d71192104c12388bb09360ca437a88d7090a207c34a822b07ba0bec17e90f917ae2af455f82f11a6e1aa46ea871117be1f0c3e2889f11b61854332877d1aba0aec2b386e4848f237446c84cf099222ec2ec824681531304264834505f60bf487c8bd70ab21a5411583dd17ba2f2c55e8abf04d6133c18080a917be111424b84a50bb22f6c47082ad117223342df88d4855b185428584e10826105415688c107a21ea46ea42ad85e20ab441086650b7a231a156c5bf109102a617d82fd21f22f5c1a284c1099202a2136cc3f1a6d09ae17d8bc284bb09040f042478b7e2f6a115c2fd05f608ac5e18bcb068e2f42115c2fd05f608ac1a783551a3108ae17e82fb1a3e0d2c69541db9a6206b468041a786ae2f220cbc3fb078505c6671842b189905b61ac84dd005a0c3c3c7804e826b18140f040e184ba39aa054c6a90ab1013e027835900f5019602a802b1bd901766628baa80930ef47cb8130806b0b042c084890dc900162b490a10b59000e0028035168a069c00184f917da16ec7f48c8e806b069c0018bed191e0edc15982a71ee9001600184f9000a37dc598400580ca00147c98b28800b0194594813b000613e46ab8527156a2c940d38c07006a289c00191430a362c7c0d38c07156a04ec27c8d570a4e00d4592823b000a13f4024805300ba01ec71487df0ec214da032c32507ba000c8a180a90a2e01941c289e480cb2c940328b3e81532ad402a80a90bca001400181a7180e012436b8b35161e3e14569802701c22ccc58f803500f61ce42f091290bbd03862f286d50dae2c9459f86bd0e3102a60019143009202a45998b0f0a222cdc1e68e0d0f361eb41f88b31072a0dc46d740a9956a2c3c0d38003180e149c01a8055064a0014024805d164a1cfc325405d800613e40d3802900ba3e1457b85bb168d017600184f9034e009c17a9160806b01dc15982ad04562c92002c0030aea069c5f682b3054e078c0d3800317da02e46474003848e01740d38e5100e6148c552800500ee000c1ee82ad056200d46d18343070e10ec21c8b0704e2046c57a80450472049413640358276091c02e8d5709ee135c0d38e51006a001400180490bda2c9c6cb8d8f0fb62ce459282611676140434b853280bb2c9c0018035009200141238aa5166617b46cb8d8f0fb609aa01acb3500ba000c0d38f85006a2c9a02ecb27048e2a945998005005a01dc1238aa500060f7409a8387077e01240d386d709ba379c3c68d8f0bc21f6c07089d902da02a402e85e521cd05b626e80e1048e0014024816d16321414029913702de093c32b869319dd05b607082470092))) (q (ReplayFast.packedGroup 6 0xa0a348c2dd04ed191644a82d7111117ee2fd820480c30f3c030456584f221c220cc48d0c52106211bcd8b1dd1079e1978295152100c609e813b107a00c4310823704fe09f435b81b301be159442a883703ce22a417487831aba1a4442288968acb0b342b2423790aa08dc01884c309a6191441e82cd0506228c16782df106e22a431082e90f121e9442f88671052127407a87d1077e2102414c2e90f0a1ccc09e813b085242ac34e47d1890e12b211bc837107a00c413c8621046e438c42a81e705d21e0c6ae88630d23122481e4237907a00c411b823d04f2188409e813b092a04c406f81b30a4e1a4415c88248d23079c17482978f0a1ccc34e885e83cf0b44418403190b620f441b885f104a21540f38691057206440a0813b109620b443188a3059a125416786f305d20a5c2ba87830f0a1e2412587670f5e1d443d280f5096210a408f8051006244d43e84031859e121441282b905c220a40dd8eff1bca11948458031083520b6007813f002e007486e82cf052a2074548882c83cf217c79a88630912448443381e704f220c41c9884a83cf217c09e8283105a0b7c6f181e70c9e431a447c48909590a5e007801f01fe20f442d8283106e22d414b88b31126437444788cb091231848404893912603e446848b5827a04ec79a88a3059a125437982df02621c7c06f8603036522ce14b8c3490b720dc41e827d1062211641e827f1152215400f800f05a20ee43c087831ab635744168825041e211441481bb01fe212c07c8ae6908b04f44598867108a12747414845827a04ec06d81b3108a154c75c885a916704f409f82e10406228c2e98863006a216a454c2b7057221d2452c12b056920f64528ba5010e20f2452c8a5104a2e9406f8a170996130c1a28559027641f43018cc286f312541bc47ff85d21ffc34d48a5942e154c2ab8ba501ca216c65a88b311520f9c45248b387de0f9445e4565801e007c2b248b19982311c1288c9a915b17dc63a4891827a04ec5998b0d032a2c3a405c00f002e0ffc04447698dfe17a42574297852e23b4449862d11a10a5e14b888f0c522242315c13b18f5064e6338ba70326326a14bc62b0c62233a0e9c80b101e1da43c581d3052e0b9a443c2d105a6221a455c2d510cd229e1078a9091471b541668d788ae71c7c6c844718b1a11c4386846d08ee3644152857288e30a841558d9108e215ca450c7e11b7d227e340884e87470b740de820705920ad410b82190d6a0e8a44ec3e11d6522662e9870e90e305cc6dd486f840e1ea4100486d8da21234395486b838a30ba3bac4e90ee921a624c883e90cb1a0433d84d490c30aec764485d9cc210721d1c1bd074521660de8d9b074708046bb83a303b9213e25287068b6312547988f35109e16c21bfc32718b5079e315841880630d5401841d99b82079c1bf41d783ae076415a40a181160284640475d898a09ec10884c709761d72428cbed192a0f0a427c2cb21763d146c8859509a9146628c8d910ad21a22424c06d0679210e2b4851b09a920fe24284ac9077154c30847d1933612143c487a5095a126c4c7439385763a943e883128087010c1de832309ea1bca048c56b01220e4a008c0111abd20ce0088e58905f0044810482b8022318a413c0111fb9208600890d6903f00447f8481d8022438240cc011201100be008802e9027004483b480180223f323fbc0111fd91fc60088be28fdf004480c47e180223f2a3e6c0111dc10236008808c84d3004413447ab80223ea23d4c0111ec91e3e0088f988ec3004476f475d80223ef23a6c0111f611cfe0088fb48e7b00447dc473180223d32393c0111e851bd60088f508d9f00447a046b580223b5a349c0111cd91a360088e108d17004470346898022374226ac01109a9008e00880228ccf1294338870680c30d346d280608ccb09ec6dd4165807a059230ec489093a1872330c0df0261197e2468cc88acf0aec7e3903c806300c43c787e08a67000c586429f853e1e0a260d0db0f0511f606f81dc87e30abc152824283a305140e840af802202bc40043a3802213cc7b2430d805a0c3403d43a1801a363218fc31f07422ffc1ce8bfc87430e841d18d1e863f34ec601839f1a4d0bfe09984e5006e3b8a17ecf9d0d6235d217dc64f1ed505c638b90288033122427d4011909221640b8883b0936234c25687cf0f16004442c801905f505c641d801110b205c424d90e9095a1f0c6ad801905fa22dc16a8ea70ace0bfa17ec859002205c4874849b07be12bc17e87c31ab63a9c16a83df05ff0b3424d84af0f9e1e2c17482b9104e168405a8d7710550bf6008853310b10bee43490f310c9004618f8010855b440c256401190b2004444e88a3090a197c23e4011855a216400883f110d1004624a82cd05fa0bec242866121d2229c17f801101ca130402e43f190b23e9c3e18d5b0cc90ab641d885910ba0fc443282bb227a0ab4421466585aa212475c885c8cc343a41fd82fe8cbf228445185bf1131197616d91328c97308c85e8cf28c6702d40ee44c987fe1322317c8191d3516f62de8c668993154430844c1899213047ae85588c4f07dc070461d8e621b9225ac2b3096918161a68359177d1766246840501f233222decc9b032a32e22b3c84907be210a2b2c495082914e65fb819517e114ce00c886887a70b646e442ff85fe) (q (ReplayFast.packedGroup 6 0x379414c829b1389010e166849500860de40238f97064613c4274482d8d721afc377482781f2209a3bfc77f1df5209e316841e904b32842ac4823891a218228fc51f049910b6327842c90431884274481985760f842e187e4901718a46fc441f883e11842104801858e18f481647f1823e3a2c34c47ef824a3fcc07f47e182a615240dc47d584223b4c125827918f91f360de836b204630723d5c5a10e263cc232fcedb0cbe203423287a5107d1da654d8a39153218c45534761816e0b3424a859f20c2226476883c51e7a11ec0ea835d089d1cfe6df873e812f070c04b475d808a42523a6c7890f4a1e046ad82d5093a12243b48f4e8e9702e4768473f909e045239ec61f08de11ec1e28c8e801f003c42c4731801e224a393c00f11291bd600788a08d9f003c42146b5801e219228cc00f0a3116c600785b08d27003c3ae40af801e02ba008c00f00211a26007882e8c8b003c413462b801e2082301c00f103116d600788a8805f003c0174539801e1fc2286c00f1001135600787ee89a7003c3f044d1801e1f32134c00f04d1132e00787aa8987003c3b0447d801e1d321b5c00f0e7d0d7e007873c852f003c398413f801e1c9a09ec00f0de904ee00786ce8253003c35a40a3801e1a4a02dc00f0fa900c600786888047003c26a401f801e008a00ec1d702c5005e02d850c801f0dac01881910c56003c35e8289058a003c315836b0d7a00c40c884cb1ee204fc144812901d21c6c2748621002e0a2c41b4017801e18ac1b586bd0a4e0a5a007c031027604f45d080df002e028c094862b001e1c8438f82cd1199003e007812906d618ac00f827b003a1c740e6c0ff06f10076315836b0d4e00c4448812909a2132c16f885f094a3884387401786d618ac00b801d0e2a22ac38b812904f604ec09f86330062064409d813d1742202c26884cb0986134c43a887f10f2220c44282b71e9e22ec0a0c575202d00761b5803103220a2409d813d1742037c412813f027635b200bc031032204ec09e8ba1112204a41b5862b001e04fc00b801d02820a2406f82c5103a03a4167871b06f203d446741418396028c1b5862b0e2a22ac018813b027a2e840a082a10322037c38b812904f61afc40584d10986003c00f80ff077e16d4191831f108105061b5813b006204f45d081910c561c5438b812904f6202c44884d1099635e409388af0bc618342ba814105161e046ad8867195220b20a0c88d01f2226a051c031027604f45d08129027e0b74051412986d600c40c88281058a005c018813b0c560dac0c882870d7a04f45d080df112235e40a086b30502092c06d847d1016235c0078089108a1c5435386bf003e04a4088883705c60a2c10288250f0617e46ae88cb0c060f141af8e49004a073429c4603908a00c40c8836b050e18ac23e8717108221f477d83df118511f6018862b06d6064414386bd050204f409f813b1742180c161847c8c071914315836b0062064414386bd0c061d2c09e8873110221dc0b58ca50b8621ea322c1410c560dac0188191050e1acc09d828110460a8412580f50d7a180c3a58645027a2e84467c077106e0ae421448cb806204f409d8ce718e606546514823806218ac1b58191050e1af44488281001e04fc00b801d10391d2e09e8205006204f409d80db1741180e4678d8106d600c40c8882305010dae09e8031027616f4315836b0abf1aec65b436b80620644465813d027616f426584c30abe0dac1ba83450c56156c2fe86090c06319c65d8cb5197a32c465983cd0e95235e018813d027633546368195193922be018813d027630a461881951865208e007813f002e007436b82e1103918ae018862b1986208c3608ce4904700c409e813b20a618ac0c884cb0986157c1be8ce48063208c4228030910f15547ab4645910e1912455c8ab106d21f6471887d0b1222ba3f4c58107ce12243f448d585a23b1a469cd111956065464348d18b021fa2467c4d109961772466c6d705be35e21afc4cb002e0d0c1af836903aa32ba465c13d0276064a464c4910de5231e30885690c2523162a98267836e00f40d8426384ce098c15a48c1842e3c4a3a5c39d187a17a43a548bf807e0dcc60647558a221d523afc66d043209c2235c48f071611aa366c6c70d521b32274c2cd2201096627484e70dd503ce12f825901e503360f680cd0ebe390a45ec2c121be1b9245dc49d210512d660383c287470b747a481bd040205fc1d182dd0db21b5c6cd86db037a080434584b50b3a35f242cc2dd037a08040bf86d50596216484c86b490b30b2c36a82dd037a36f442c48b9894a19c438882e10e1522de0608fe90b5635d445acc9903c122662cf881387fa3d8a3f8c27b1025075e00181d6834f0d4c0d344718e2611c2272c2e111310d6e13d835a829b13940a643b185561fc2048c3b1012105962768164896b0a9c25a48b38b2e3f22454c6d52055228e16490c08d1f0b84347481385ba204a0f2cb9d03c91de615b8778912f139c54247ef84f61fba3f8c2b30fe122562528dc510d62192449c4a510ca1c2a445c2190c3d2226389902890e3122424289de90c706f4551485f827a431a42dc2cb0b563aaa42ac0b91ef9212e36a90b8908b04fc09d8632907b0b8415a4633859218ca315c13d0c56329c0ca8cea9063083c112482d917a3a9c4454829847a) (ReplayFast.packedGroup 6 0x292c55384af0f8e1ccc3e187a70f8a129436b894312ae25644b287cb0716240444f8961105e16e42e785cb07b2031c06280f70ce2388437982ab209e130c011815b1ab103de4b286d1106a35743d7896312b63a947f586290c460a4432c8df10e5616142bc840709721eec397830901ed20be252882f12ca35744e58963058602d44ad8feb0c52193c6f8870f0aea2fba44fc6d1071612bc3e28d5d0f4615fc7848ec11be20a44395841312b5019603289188b6b227c15085b495571c4433348218c9e1a0433d869911262082032c065155611c43898f310b321ad44278e4519b52aae4ab8aa7090e12bc3e487350c7725644b088e9120101964ab84a50f56019437885b90d0a274c1658aa7090e12bc3e187c50f8e1e9c3d78751092a02d409880f50afa100e5538959125e258c1c583d5023e0c9408084028afb0b7c34284a50de21b5c10880e901fa03ec895868d0a3a043c4dd422784f2053c6dd817b0ce901964ab8aa7090e12bc3e1894312b21e9c1c589610b860f5419282cb094a125405a806512c619c43888c8b0c7642ec5428f3519121ae42008d0880cb02d41658495026203d45538487095e1f0c4ac87a7071625842e183d50f8e1d443e487350f8a1dbc0e581230be617c42be852d0a5e15d403288f309d240c43108227125d100e22784031136256a553c49b12b12a9615d911895470ae482f4aa185720ee2474c5c311d11bb616386410dd92a260ab824a91d3160c2f8430f87fe0c3a31fc2b91be918be24e862e8b77413c31f802282cf1afc35d81b0808b180c1bc404182ce01140208378807300e4474403d807a00ec1f8903e8a830ccc2a085ba84db17041364675951217722ddc6750a4903067f480c10b752a6e2d1909a8bb715a428885f70bb52a66277824a951307048014a858896111470e841494ff139c849488b9c7e222a53cc44f08de04c407a812294eb129437849cf83c618340e091449117273c2ee44478816222a0c7c18f088d02060bc810f01020cd403a48c1821a2302445c67f11151efe4cb87bf133129ce0a981b2832b31bc64f819519b929c684b81e294df329c675819518f50c6618c802294db12ec5394a6ba04a111251cce9103c128a60a78ffb1add270e23789c31d5211122ddc1dd0b76289e0f184f303b928660bf810f1c9d285624484871429285e22786a5088d28462a490b2902311c435a80230b9e213a1d3c38b090e0e9c40883a4941f181c79d84c2863b129479241e583ca0c72506c4a50b2a169c3fb86b51b890c4623883110275163e3458e78863707042c741e5863613d40f249f38d6a213a4efc2d505a2254a4eec983131a3e844c549d98b523f6a4ebc2d505a628624eac4910c890f5e24d838b07be0f5a393c50d0e4d274e25287111e0d211e252884693a327940f046f3925e256c32f89648bcf34fc2f38d408c770b2c31d86f2939f07040f1483d8dae06f441e456f83c60784022868c811b1fdc04640958ade02524e6c6011bc5272e49789650f7e258a4e3c91f12523e8449349c5951228a432f8a7e938711bc60c49bd855e3eea4ddc21104ed16a62d48597004524861c783c691df18f46ba48ed87823e7c1e248eb8c521072117c003045d045e5e981a7022e345a20ac46f081a10522a5c5410a96008a32fc0f90cbd22ce7a588b291d300ec1bc48e784fa06ba471c40b0c3d238600d840d1d25073600581cc91bf219c48e48dd9e6a13a42d0871e91b71214243897491b3258423c896484a705ac12948d78c6218a449e48cf8ba639a2466c1dd03c2139c74746e7829e35bc0f086e71ff5232e2698f9a9187005400480fe9097144410240ed837a1fbc076884a917b006c0768c8c91771884418469183021a423e6c62d0d39116638b82cb0b4211647a286350f9922be13491169157085c00f48a9859a1c4479a903b005e18d4286866f222d228683880fe913718b407c8fb2912b170c0f948938b4e1654011489188ae3392446c1d70489221631680f9044915f6295857d0be9220e2e1889c91033ebc2e982e10aa61c547df87090cd2130a43fcd531d450c5e24d898480970c5c025487d8946420a17fc6d91b790a4e14982fe800f0a4c003472f85261cba391c2930e451eee14987ba8fa70a4c3e944b9852612e2392c2930e491d2e16989208e5b0b047e8441f8b461d2a07bc293083e101c07b872c8df3171c37c850b07a91fa616087e890f73fec1f88621024a42b436f48798a5e17d243bc2d51aa63b6230ec2d50572354c7534141891218740a08ebc8e9b1d346dc48759d4a362c41f487385a6376a433c3e70b7e43f2432c3e7225d217e0a1822890b3213401148578a8e184a335c6750cd6008a426c40b1ff111c62e584708de7169c37948478d0a1392422c0f506f1210e765883089c30b2427048399ad220c2417c7150ccd16c638886671e62146c16687110cce00bc14b85690b610a3e1668839051e20bc1bc45198e021462420c58111791d861fe87609073011c6328ecd09d120de071860d0dce1842417c3bd09d10a4e42b8293090a213223ec4a50de20b7c34282cd01d208446168277047a14740fc8d751fca11f2188c5cf113d0a4e149883885f3126c1884293908e126c14942f781ea0efa14dc5cf0ccd0a4e17c82f7095a0a6c3e1829305221df211bc489046e1efa14dc2f905ee))))) (q (q (q (ReplayFast.packedGroup 6 0x233c26c409d800e003c4a180650f86356c04e896107da031c7958e690ce222e407b40c792c2259c8478958813b1f143b789430bca02744b288d9207240dc480895b125e188474e409d919e259c69086d30f8a35742438efb12020b2405a8d770aea1b946f8829112b625641ef87c50f461f0c243838b0a1e0e9a003c065001e001c2438aa70959001e4a189630f86356c74d89670f8e1ccc3e2854112c21f1406383ed12c61f0c6ad8e9b12ce1f1c39987510f921cd43d787a30f4e20d424381e912b20e2c20189010b0621e41d28c390132026c04e837901ea047c091810702061c8c00387390e9e01ec064834b07ad100e25286d712c602d4506882106f2371407a85b9080515066ae8487063a174c389882f0a822592007c065001e1be4392c7d1093626241f684b08df3121c423869d92d20f7c4c7849d0cff20fc4c146598aca41a2328c2970e2e174429d81810c8b081406e8610880f24344899039080d188e16e82c9037a02d46bb8a2705fe130c1b5901c801f440c00744d5a14e0de2203ca2311f9003e3e28d5d00ca003c20384d512ca2ab44e9890112ce25642c184872239135677d8f0912020afc26a892e880f019400783ed0f921cd43e287a30f86356c4b180c7155a24044ac8583187221e404c809b013a23cc1bc84070aca193c3428d7b12cd101e07a8963106a1f1c3a887c50f5e24bc08f812300a2256c32c889b00f6101c2c2c7230e71031e1f680c68a833bec480400f8f8a35743d7848712c2003c20582970ba206042a0862312a9102e4b28efb12021354379400f92c21f1c3a887c51aba121c00789011df62594205892f0ca22562205c2cd092a0b7410887d51c061614322813f081619fc46f458585ba17443438205137603442c2465192c2211c4b3838b1a420f7c3e18d5b0f4e1be43e28d5d090e003c4808efb12ca258c3e387330ea21ebc3d1876f0af630e404c837901ea047c0918051006e256a2c3c0cf01a2007a2bdc7c51aba3bec4b288350f8e1ccc3d7876f0aea161c2bd84e90c421a6434e86510e4a1f644ad80f90cb2209c7858ddc801f0b740de820b001e18cc0eb821113952a26301813b15112abe55780cf01a218aa557c2051e8e05d431540ed85c228340764aad859a1b5416e80b51ac603b41bc48ab819e034445547d58daa0b3416e8211056a070c7018495030205fc322813b008a180c2cc87d4954b130c1054a7b82fe081253cc1bd1f4a08bc31946a1816a1a82528c27b1835292e4b08aa71f59136669084d912b12836170821305c206f45068c131ab202c4046c15b01192926389831c948f25943e58900801f1b5416e81bd05961a8400780b10156034400f8dad11811fa62e187e893fb0b5c0b590ce8f773a8474d479f8f3e1eea4ebc97b07ce25ca4dec90f0c5e23fa4b4c4af1237126c24e898e91d316747ed44458a3a40320c7c18f0889237e09d8ff8917f0ae415d89fc90230f8447440c185920302235c6d108d50076279801c89b3121c26c40a1804e028211fc713102108be11f822e90cb0b0c4de4793893621923bac2b91aa91a861658d9288b33ac422c429b8e2a0a6a349c6a10ee9159e0d088be8acb0b742b244fb85ba1a4a0e9c2b903a5097646d8981093a379415c82b71206097449843e985a6249a188c2d305aa24aa0a0c0d70089048600c8a7a80cb05044b9814100ca04841f18968828301941f4812107be25aa090c12112e60c4409081410936246c540897f05a613ea0a0c12112e6048403283dd028211443c984f787ce25ea0a0c49b00ca0f9c090831107ba246c4bd82d30282260430e84f7120505063d589030572236c6f2412191be0c44032812108a2121c1f683df07ba24744c6898905a615442b38141131d159e33887150d86378c3108567128d237e032831102420f7c48e898d13160b4c86e898282430484228806507da0f7c1ee879313110486188806507be04844eb83dd109e13dc4c788df142b0ae448248df893a121c6f2489f8572379227bc5a1016a237412e837903c2326427b85550c1a10dc324412180ca1254427812108e21c4c2e78de30de20a0c661484f87da0f7c4c4414185760502422c2b71bc91e4e2a88297008634b2378c2c702761bba188c06512b20f7c4ab430786223cd2054c0a914920f7c52840a987ce0fb4523406580ca0c1c37880a9142a24ac89189288e5f0adc841425d816a23742d0825c81531bc41838065123624ac24382d5093a1e4c25787c70f9e1d44399878b21022454054903911be2492054c2c712560b5449391190cae0ae448b88fb042202d446e83790c4203d411e824101521fc2378c3071231196618288268b6b1f0c6ad85b48c47256c1829039125e03e481b862108410c1e882830687672a944dc43078c46121c4ab425d84ba0de201bc2bd0c5a03e441386990d3a08a40918f0b006e0c1c18285010765188e0328d21095e1f0c6ad89670b6b3a9c4ac45858202043408f80af108915e624d891c89732a94488430989362622090c4710e26129442785b52191019688280651231031e4b2857f12c612c43e28d5d1be218a44ad406580ca12940638de30de21a1407bc5b914962a9c25787c70ea21f146ae87c30f4e12944ab895912ca1f2c1c583d9113e24041ea80c312c20c9438a860113960b0c05a80e700ee048453c40c780ca) (q (ReplayFast.packedGroup 6 0xb0c10882b5037e406c0ad84d3052230b46dd900d030a147430190070e1d0a4613d82390e42404a0ebc48712ca02d44ad84051aba126404d800703ae07842ba86e505220c9e436838b12b1075e16f82c30422406c05a88e909a605e436b82b5037e05640eb8c8f064e30b46dd900d030a1474263883304aa190a193c2df04f608e422b8131063e11b408c86010e1d05060a08aad0de5050604d800712ba0b2405a8327090e126425687c50f5e24bc1ea902d0c4205021eac3d5084b121c24c84ad0f8a35744b08a1d12c90f563398487093212b43e387510f861e9c12a87150b72046409880f5023e25944ac86d107160f7c1ea842b084e2e5c3be4327816a121c24c84ad0f8e1ccc3a887c90e6a1f143d187c30f4e10943d5837901ea047c091896112c6246441a8109020a25641f684990716170c6b9889d07aa031421583270d32188427485751872009c2c28c80884b126425687c51aba272a201c62d17cd0a664898aa112a5026e003809b0532100a205c9130c7e24aa201c4870806102624c82ac880f0c448404403a21a2a5c1f8d103107d05e605a8279029e35bc1f881bf0c0601f40bc8ed487670ae417a429d8daa358a14cc09b090e440c7d3429390ce27a2117c4c908a9074666c909f01fd073e33187b88137259c04d8007093a121c4b083ed12ba12a43e187c51ab61e9c117895881330af40a281d1039e026414e84d4845f1b4c1c585bf1af63ae41ea842505321caa04dc487000e026c1178a6312ba12b43e187c51ab635744b38e9f12861944205422f800e08ba118ca551df627da117ca63090e259c25685b512310886497814197ce256a076c0cb04e5038603f80e68137121c00380e114c612b44ae80ed12ce121c25687c51aba1f0c6ad8e9f12c624044a187c11df616e44b286d5059a026c00787d50386048610280d10281026e24384ad0f8a35744808efb12ca1f0c6ad87c11d6e0a6432a87c70e661d443d185e5125e1a6c34c84ff0c4218942bd8f3509d2181c2cc804112b21b4c243838b07be30e42e28ec10efa31b404d840904420a4c084811e81db1f0c6ad8623221d0386243800714c612b43e18d5b12ce257448c904312c50196365827104de154c29d900c800f03b4201800700ca038409088b9117e08bc11884f715023792118c8b902ba25fc4ba81e7126108be24d89728243001c4c0800708060384090890312e61dd44bd4121800e100c11780e101da08c481c8121130212744ba8265890a3792118c007080608bc4bf89810912001c0708403117e1fea117c2d51301057633c82dd058a09ec27d8211209e294450c8e030046043429c906b02ba007c12281c3045d038603280ed01c222e446781071cd1038603280b501da100c00383b301c22ab40038981000e100c27b8065037a0b240f1857512e63b144bd40e1876606f405a82c903c615d438e8265037a02d416481e301ee15a426280c700060b7433c90a3056a35fc11880e10d8a1b1c2288f72876706f405a82c903c615d4311845904cb13dc25c425d9bc6211c390412185720adc4f340ed8806001c032812104ca0ecc076825d0572240a12ec4f704b903b616686d5037a02d4063837901da02d41bc81cb092a1c7c46e882911463e5c5fd8cff1a1e06440198dab08ba029c0758345010e1d1462c8bbd0e7638aa1d9c265000e048403286a1076629244c043b3800e100c4be890307662512132c0070806048403284071302099425284f709ca174c327867b0d022a9445f84d912f913de168894489b344643ff83dd0a4e18342ba84b99e9e25fa203c49d05aa00644bf41218806001c090826593ae441212ec9d7223104860328007108e260403288470242100c00382d504b904862018007080e1c846f18981093a0b5413288bf097213dc09044b9800e100c3908de3218a2602132c72100ca0b7400381bd059202d406380c901ee078c001901b0ad2358c30d8d7f2146099407090510a422712203c403000e01943118847117e260454082f48807001c4ab43d785a200621d9c2b91d36354482f43a7a2060bb21d2c2bd041e03e4574415582aa06e217cc08701cd081e0688a7a83d3125445c82e1094a371410381e90d020abc0e28287027641a20f4c2cd05c212946e28207040a3d1c33d8681055e07140ba8a89004505de0578044820f175407b409d8ba205da007c2dd1c11001e032800f000e02740838725094a139418e867b0d021c4c55284b107be251c4c690d31209041e243869c8207126c4c640f7859202d46bb80c90b59027604e8007109e4412064c2c9037a02d451340c7837a18ca04ec007001e019404e87cf0f16233c4ef9081018e0f7c4a38933062640e44c640c7919e246c3e7878b13be42042f280c70192101c81c82b920be2502064c0c9062643ac1dc40c991fe1f2c4a840c7919e246c3e28d5d0f461f0c6ad8487059206f423c80b51aee289c2ba8467137224fc4c686ff209e3bb41d385b913320c8c182897108a2283c264409d8f9e1e2c04e84a509ca0c7433d86810e262a940638313131a0f7c06382d107720ae425c40c791fe254417c8946813b121c04e83df128e262c329898e813b246c3e7878b13be121c04e80c7113e244a063caa3137902764ef87c51aba0b2405a86a11aee0ecc2ba8467136a18bc4a84007813a292c04e800700ca) (ReplayFast.packedGroup 6 0x26a40508923020a051c49c40a185720b943c287330ea21e0c3b387810ed60b340dd85c313fa07bc0f9811f0246094434c87ff0c4214b446480a11e01051e1d289928213421c08f410585c212942c285990e1d031616686d505be16b41df80f5018a12944e98a750d0a26a414587830f0a1dbc3a88147127204240828414828f03d4823847c82130b3405b84950daa24e40e481050569031616683bf01ea0b7c15c80c511521c448388673205a248c798864d207624e446186210c6a0b4c3d485b4818b267416683bf01ea02dc16f828b0f021e0c3c287b50ede1d44399811f0246040403b80c5021203a44c981c3080a01144c380d102fe01d424f89bb064a10b2084c9a905be24e42eb8f37020b08344428992818b0b341df80f51352267414587850ea2047c08087330f021dac16f892305a606ec06280e901f63f9408289bb02d23ffc0f74105892a1b54327867d0d32104431084810e063cd2062c9a905161e143a8811f020a042408081230e66214c16f89390bae261c0dd82d305161e1c39a87830ede1e043b582b90b8607cc0f780c502d209cc13b8289041a06441e882230c42051c46487230aea1ce42f7804f0be1175e3278eb5132516d670a83d1041a09da20ad047056a07e413b41c99fca15c424081c9001610522d6c1e912f116662eb85d513aa04ec2d2884d0e4d161616684950cf61a0428c872710d6160e2d289d483d307a44d3452f837618fc7bd908a83d307a448545278d4a1a9c65b43d19ad642020f4c54103d20f440f48711072a41c479a8ef10c42199c4ce894b1272264c24580f910862f9a1e8c711072a3bc432641e9934e242c0f4854084873bbc4c341e99352160c15c852f1fc60b9c3c3873520b625bc3c287510f061e8c4c383e1102217c443c85f5124616e447b8527010e161412181e91326033c068848b07a20112121c94b022a421c4ce8c4b04863ff22c2c283008206e22bdc923001e24e22a0c9870eea26b2297c9a7121626a414587870e6a160c82d898712de0f8440885f510f2248c29388f702e6021c0d981b704f20102294ce4704ed010616684951e060102290c2a90a270abc10a886e87ab40d476e43c98e263e6c0188513210900c62388f9b1e4a11b401843078e260c1a0efc4710e260f5408c86830791023616581bd03be35dc17086d704260232287c7691e4512ce4c388f70a5e12ca222c2df1b7630b4222870e89f71ad44264139a00a0ba209bc13702721dea27bc40511d513662e98f9b0cde01aa26ac7151e0d131e08a8c528973002c0e444a985ba05cc13e835f2149121e2a2859d0c2511ae3c5846a88c3118419d429f85a6083c14f863e84b31c4c12c42299ad208a2234c289001e0a1a230c84908b3146c6d18204885f0024069442799fe2fec1cf8d08884b28e41578a98880714a4296833082b70b2441e408f9e6216643d5849508e20b3436b82df07aa056c04743ed8a8a008a1efc48908cd0f5638984710de20ea625d83a8879319f4269813f0dd90ea62e786f480cb1c5403241cf893a0b6433181cf08c2371a1ccc3990136255c46d84088733001c04d8976839f3a7c08581ce872f19340ed844506b507363018130811f1bd42e78e2f027e0bfc04781cd03910c9e28986448523042c4a1406584220b7c3398e0f04f63e6c22a806484b311c42e98f25119611b42cc82590c150a363188be684a7353c4a8422185161e243d28ee9062e12b204dc09b090e001c2048220846309e48264221890e0c5c156415b88e21c4c46585991b2105062e7802281771c542e9888104aa407a054c00b001202ec022409b890e026c11880a920e2056c24c84ad0f8e1d443e287a30f861ed424a81410442094c4b083ed1202160c4a1896302163ff432d80f5085e0de423483a884a7121c04d80a9046241c424a815b0442126425687c90e6a1f0c3da8141042224044b1896112b60fb42c1840510f223cc13c863b123215947738faa8443126425687c30f6a11c438986f10976173c37a82908153121c04d815b093212b43e287af0152094c3888f350c420882129c487093212b43e287af12c624bc201895a848703d41db40a98486056c0a084990152291a121c15b0136121c1188713059a12543778621093212b43e287af044108c60ad8141090e126425687c51aba08c41ef8a4682b7001c4ae41418282056c00380b50136121c08a824312ba126425687c30f8a1ddc6ae832720e2259412981bd05c2032407b8d6f0fee13140354253890e250c085891912c215fc78486df051a188412988f304fe28a2129c2d704a50c9e2438499095a1f0c3da82919286256c0858f6b0cb6258a121c4870f5625744b284991286256c256810b080a1f0c3e287b51ed6196c4b1871516160c9a094c6d705c2084c0de82c307923afc06781291ebe207a0adc1410136001c4ae80b5090e126425687c70ea224bc0ad842506f203d40ebcffd1285056e49787ab12ca17644ad414181361b5c0a08d630282121c003895d093212b43e287c90e6a1ebc04d8487016a05e44ad815b20e21eac1bc80f51e661884274857512c6258447983ed10f1056e05a895b02f2026c16f86d70586084415a81bf12ca075c0ad829104f60d6c0ed8243201a06143014291880a126400384570e422df4602886d07160e5c1cc8a5282b705e405a82df0dae))) (q (ReplayFast.packedGroup 6 0x162a1cdc3e70b86133a1c4c3f910ad0dfe22e8ce486db09ec3398444864f29341f38a5885fb11fc831429d8172168c8788854852f12442d581e884b32764011424381720ff42d183c310aa44c45f2871b0a761a8c357873d004508fe32d84188453126c1f38872844719546e3421d89360062107c2b910ed07be1c4836c83bf1c5c24884aa83ab12641eb41d187fa168c82c417d87fa02e42d184b510a903be0b982dd04fa19cc11a8e7d1e4e3c8485b850d019e0344077854d04ce007a0bbc7150ba618420a9c3b1040505361fe8646827f17142e387d2821338fc25d8d8281d73b4426a40bf80d236d47c7408ba22a2f4203fcfe7192100ce48581ef1271002e005842e8063021403f801e801b00c41658033017216ac6bb84911f3a35d404f808b0e3e07a42ef815105fa1acc34f80bf118615bc7e188b70036003407582ab01a607440f9875b1b1207548438c56817f00c4019849109c1022e01880331f3a1c44045409f916e12442708855029e16ac1fe8c1105963ab40df80b91aee35d44618c6501a607ca045c031006602e42d5808b011f40c445b408b806200cc45b803100663e7438982cb0b56124405c8d75017e216c0f082ab02a602e46bb8f3f0c92222c30b870f08ee3b441e383fb0641010e0588fd2806700c40478033008606f405a84951e6a35bc4514043806200cc04782cb016a0de43508043018e35dc80082390aea056c38f895f12f226b44c989a70da60a2c5918cb117e6149c3c3839f0116330439a86f70be100ce0478033013e18f479a409f80661c44018808f1d6218f42748575013d02a615581c10e6100ce08480a9006604861438cc2821302a401880b506f2042438f88dd0b4222d2084c0a90e26257c49189791352269c14587870e6a12ca054c08f006202a431e827f016a28a2054c031011e00cc084814f016a0de40548f311e6a03ec3198595105204ec346807d02fa3b52084c0330062023c0a780b506f202a407d863320621b9c07a88290556070434685a711ba01f44af894b1a9e1e143a88109094a1ad4426870f2272224a019c031011e0a74018808f006618f4274857510023ac404fc95f134e25e412189ac8117122c7868cb105160e6c2098f1a8067048409f808f043e00c40e580b506f205e446e8043047a326467f8bfb190e00cc0a687570e8e029c04f842701160374612413f8062023c090871f0b4202d41bc8179116a2372090c08f03be00c416580b506f205e42be845712f226744d389231352264c4c3849f0966122c202838b165e2cb43be87e6811f257c0478031155a252c49c8031016a06f4319814306f203d415b820f04461dbc848408f811e00c423c895f011e00c42d080b506f21eac46e893903c203d486886210286028615b822905d1023e4af8031016a0de44d389791272248c4c380f5056e170c16983e121021e0c3c3876f0e6a17c42ba84e903c2188442f40319216028404790390061023e047895e813b043c0868176811f023c10e81211fc60ae417489a90f02356c04e41218062028449181211e6a3cc43208639027e0dac4d68f9b0d1e0c9a10ec3d1006202840908f350c8218e44d6823f210e18fc3c087b51352252c4c38993133a127c32d8d648243028438989ac811f087404780a100620ae4163821f0daa15ec4c389230386128c3ea90830b7204820bdc495058e09e40bd853f036206dc7968660843b028401881df21a241b404787811ab63a9c4c341eb89221c5c2cf86eb0c6a40a4150903b08e209a482b8022813b252c32b83d48093033c7a34037877a039a018c90b127202840f58031052e14ec38b85d10c22132481b82cd08e6125477e8049008200dc07280dd013a11641408341089227220f5c9390062028414b853b1dfa163481b8041059a125401b86d506fe0b8c10e813101be20dc14b853b0e2e07ac89c8280843b087445e82b5097203fa0f5c259037207ac0d8437fa06e188414b853b1dfa1634277871704d20a6c2e7873f210e1c2416784c90c2211541db80f511860cf429281690792293c530837f14890f264a5820f0eda20c2018c90b0062105209cc11518b100c649c80a1006e0b3409c803113520af44d6894b12be0b441dc86570f02356c37e403185061c4c01883c901b6027209cc139127107ae25b80e50c2104e60508041006e0a0c09c8f351e7e41942aa845d196d04e64d480a10e260af44d6895f006e04e43c0894b03d6248a01bc90b0142104401b8651082b0104144825991ee112449c403792be1044050825921a2194416e8173082a10b44858037127110b61668899077e41840238db7190a3cfc66c821700b609da01bc5e513520ae451187830f0a25e44c9876f0f5e1d4439980f9085200dc028811e882b028412c89ac8823257c047892312160f4630e8986811f02844d68713011d0e962548022835f19e40b9827d1cfa036c0d740c58922159413c80c503763aba050c95f0142269a0f9c3fb05f1072613d81c883df051447b41e9858e447c2b941bb858e0b8432081ba839318f4108835f0cb106ee31c81470a1a36ec43581810275051e248851910d6134a062c5930b4a134a050c90b0a820ae416681e9018a3f8c2d683bf01ea252c17287830ede028438890711e6a22ec49c40a1859a0efc07a894b1fc60ae417287850ea204244c387830ede) (q (ReplayFast.packedGroup 6 0xb1c2cf90610c8218e41b5886b040a183428b813a82d706f41618f5e828700fc1e040c38b4a0ed441290f6811f12643e187c50f6a35746b28999132a00d44834007811e001c061817a82170b141df40c38216075c1cc896509123ba43e287af0186256c2d18489080a3fa407a83fd1e2e3042061c90109123ba43e28d5d05821b942ba83990932256c43a89630186124c202842300ca1c5408a8291161631744368455016e07ba085c39903be108c0b5408f800e05ec085808f0286075e16b840882870e642118fe914ba03d4774896512b6061c3e287c70f5e1d4427b896303ae0d6c88581da811f042c04783988217001c0bd810b05ae3ba43e287cf1aba1e2c86c8961120200d44b2410b892a0bf4176863d03d215d4163800702f6042c108827b048a050c0c3852f120e244c242826d1219061e4b0895b030e259a085c17b07320bdc24c810b060e083c7fa8d4e860f250c0e789668217042c148820f929a23fc107895285fb001c21182ed0e3e2242176c00702f641c416382ed04220b7c074839905fa0efc07a80b7092a0c1c242895b120e0b4c88282b907ba10a41e280770b263f54073430789320ab4256896112b61f1420287af1f6618841ea84e885db108c08a8457189a1264148810b055a12144a4409b872a026a171c60f0c2214ec09e4007800e0e620c7cd95031d094e2448485152905ae16390610922167c1fe83bf016e115c07d83c51e7a0e441c78031008a275419b853d0709027615582a11d59001e003817b013a05ac4ae81df134636e43c08d5b05a6122443085750576261418b8ea71bb626941f187151bc225b20b5c00702f602740b5817a8483413c38a86710536199c2e585bb00461514361416b848205ac0ef82d704a6246c25687c30f9e356c3c582e2848302dc16283bf07fa168c75688e9053a07840e08fcf08a21544120866b0d910b8e31f840b1d4e2412129c3fd209e1c5414d8667027a090e2e580230a8a184a0b5c95b154e25641fe904f107e1f0c6ad876b1d4e259c38a829b076e199c171813d128616e4480905913fa23ca04ec09d12ba26844c88485130a0c5c25687c30f8a356c6ae8ea71f4226944d182c711110276162816b013a0ff405b83bf04a6168c75688e910ca0b8c0e0871b0486178c288861284a70b5c1698253121e0bbc4da82c11bc9094e16b82d304a60872171c4a50dae0b141df80b707fa0c6c2d18ead10aa304447488650d6a0aac120873d1056173c387421d933208744c1425385a6094c256849b21ba2632129c7c50f9e35743c58fa10c7e24420b5c09d02d62592061c96705b6030c75e416b92c6256c31482c509120ff41df8aa701ea20fc43a87c505821ebc48084210b460c0c608409f85822a9c43a409d858e418418384910b3e0ff444c809f016e0efc6328ed1078a08cc23d8391071e0bf402289d505c60cd4343809d089d030e2e48958800f001c4cf8399000e030c0b5817a830f1214136416b82d6268c244895d1b721e243d282ed130905ae4ae88ef06c22424886820f1349001e003817b018605ac4b082d3030e26c410e8988830f23bc1b0890d136618744c4416b818605ec0b58007030e094c48d82d706660f9c4c6874d131d0cce32e8873057626e2129c18705ae0ccc16182d3077e03d42be825307ba0f9c4c68983057636e47a787830aea37943d783d11ec5094e16b82d304a6126c4c690d51b71094e2578ddb0f9e0aec3c5825286670b4c86c87890f4a0bb44c68ec712090b5e24484851331061e163863d11de0d8446485751236061c16988771d8a28520c3c39b131d05ae0bd80c3058a001c4ad83bf016e121407a826d12ce41c44b28333154e07c42be883f0f8a1f1c6ae875102d609fc16b416b928623cc21e816b12aa11441fd81871959030e061817a87ab15d41cd89588187030c4cf895d220a0f9c4c243d188ca3c5a061c0c307aa0f44390896312ca07c4003895b0c5212c43e28d5d1be215d47e78cc287ab0ccc1e8c28b0f061e246ae87a50962277424d83e7079320fc4478a9e8667258448089650fd22562061c495000e0b141df80f5016e030c0f8828b0f061e143c487af0ea21e94199899507ce260a199c3dd000e121441f849708ca126c48d841b083a2624181862107de047c1e183c112d604042d2859308f613ec35a80230666113a0f8c96107ce2562061c0b70dba12c43e487cf0e6a1e2c145896312c2256c4ac85c303e217cc6b980c30a5a23cc0f98954878f172c2dd4265857209921dbc4a509a905ee0bd891485af053c43d8d6e82f705ec16b839912320edc4958311093a24640ef801912510ede1cc81df125201941db891680cb1c546f1806485af0e341cc817b058a0efc07d8361017a24644928929076e245c1ad80e903b601bc34682d711f50ede168857900310b5e3c9891c82f70e6448c817b058a0efc07a8929124e247c4e3848905760616314880910ea1ec4775417b85ae027c163888920c2167c24883fd016e0efc79e83c501f608cc11e8f2d07220e3c17e804500622754171817b0a7a06140cc88f0811f02e42d5808e871b2464495891f093a0fc216bc2d7124a0f9c48e42d7a20a2462133c1b104ce432a0f8c3e70b86126c41f87c30f921dac3d3873511060f6c26781f11ae617cc1ec805f0a5614b4201838d089a1e6416b87e3112a) (ReplayFast.packedGroup 6 0x67e04785d9043e067a0e1c08f0bb2122424c84ad0f9e1e2c0e1828b14bd099e3e7878b080e259a0e1c08f0bb2122424c84ad0f9e1e2c511895a811f0e6404782e3038606144b28499056e24a416981cf85ae37920e1c08f05c626d40a6c2fd1331023e1cc808f08e626e41cc808f08e625940e783990606218c0478473043e0adc17a89511222099c0a6887103860bc2181c08f073211cc4dc808f073211cc4b2808f073211cc24c82b7210624a42e4898c85fb126441f84850c5a39845f3408f811e26e44b283391369023e1cc859f113213a41818621011e266c4ad82fb8672265a0bec3fd0b4641640be426790c6154c0b9827d0362099c70c881285e3112463782eb8d7e31ea171c1bb07310b664cc886913450b1e78c85d50e610ab654d817c811b1b5c17080b1042602342c385a70a42358204fc4ed013d02b622880ac853b0b7478f4299891a13da14bc3fd05390a362cd8388829b05f40a64265897e12a20b5c48d051902c6058816a84b313141d4423782f6282a003c21f000d08ce1648fe9191e0772113c565044d029e6bb89ce814b11b44e14001814e00040524231867e112a115cbf519bd088624c895c843b20e41dc41c985a624a20e1c93f028a23e20ddc2cd1111067e4cb82371269031606289b481d70f7c371857501d6235a0c2c71507fa174c7cd866905c5060e2e981770e2a040c27388ae82c70b7c13b41478582234209dc2d112a1041638a8f248207174c38a860e81c326543c98982818b26bc3c9898a80d71294272831d0ba63f14306854700d5030e4ef82ea815b413c3388e69201e143204fc19f03d1023e2428869080a398a022c2dd14f100d636b82e104260112007c00f006a1b5c10f800705c2084c1cc804582b60b0c0de80b900ea05ac0f18a27008a007a01ac399001e0b0c10f8007037a3ab40078399043e001c16181bd0172078c2cb8a271ade01d404788ef0e3a124c7f480c1114600d430186cd08aa0344827866b04b21b140c1884a811f0e6400782c3043e001c0de8ead043e001c0078399052e1c6416181bd017207740018d6f08d200d4061400f801e0e6201ac075021602dc30180d10159003e007821f000e038424480c5006a023c04f8103119e0882081c00f043e001c04f80c5006a023c08580f501c212244cb82ef095a1f143e78d5d0f160f7c1898575129e211c4d082f10606204a04fc21f000e003c0628035011e042c07d80bd01c212244cd89b7013e246c256409f92260b14244821f000e1f0c3e287cf0f6a35743c591130532188416e821104f6057417e89a50386040c00f408f92c6259c38a82e10ba6023a01ac10b01ea03140708489001e087c003809f057600d4082813b055900d6244899b030a00d204fc901013e256a09dc49b0022211c4a341058dba0e4c168821c818b038400784890189040e0bf8ee50cca040417d40c5821603d424e84ad0f8e1d4410f8007024601dc03a80b707fa031407340e1801e0b1408180e1090a0b5c444899a81c303844b2898d09360ab2070c10b001e087c07080068207003c0828103090a0b5c81c8996820b042c07a82c5001e087c0038103090a0b5c4ad890720c20ae4310823d0466417c3dd878512921d4439982dd0fe1040e007821f000e040c4b283b31221040e08580e180ea04ec062c0d10c05023e6e583fd05c500d64cd90671225003e1cc82c5018a003c10f800702160b5c07a8035136225844ca82bb01c200444cf83c903aa1f144a687af05ba084413d8f330c420bf40e1860302fe3b9433281010c9e023a070c21f000e05744a682d10612379201ac0c505ae003c0818105002203843e287cf1aba1e2c01a828b1201041610f800702ba041448088ff05760b446f2849b1209041601a8793101e1e2c4ac8313128d040e08580fb018a0b5c007896512220ae408180111bca0b5416889b912a20d6c7c381da8207087c003815d12a20b440818de4818b0e64248800f0456087c00382c70c7a23242c981c906c204144ef80c5136624344ca849d04c903160628913120e12144338904818b03143c487a5028e266c48d883e828f12743ba867e820b250c4b0896712b60b642428ebd0b7e2562070c83f1dd22642062c9df20d9003e1cc800f043e001c03a82c5016e0efc30180d1015a0dfa061c45d1a1d02b61fd80e0809701d401883fb01ce0344025801e80eb070c06780ac808b0344289401189320c5a007c105043e001c38f82e1008a003c0628173046209e41d08f050021003e3908045043e001c38f82e1020a115c8a982c7045606ec0a380bd016e0efc0078163047a070c464868901a205fc4dd80cb00e20b847b4820501ce1c141fd80c311e9011610f80070e3e041408a83330e420b84163822b017a02dc557850d1ede070c049804503e6118403a4333820a115c1438cb6863707dc40e4307a1ee23d2082c21f000e1c7c082872080d70b84380867b00d508ae25d84bd0b0502ce1fd80b3010a0f0c367838080230b84108822b01d205cc2b282310386004480542f1890a20fc20282f085fb08440078003048901d603e817500e90bde472883285db0d3c698420f88de3b0a035c3b100d507be0de80c082ab020c0aa41e9840a080428883b083bf43bc7fb414381ca037c76780b301ca050a0ebca4d0b7e297a0ddc491042206ec834413b87fa)))) (q (q (ReplayFast.packedGroup 6 0xae001850e8033000c4af40118c6237a2007c679204d001e35e84488007011c001800f0056010400387ed05ea0062003c00f000600ac0208399016e001c0088575005e0062020c485091228d2017c0470006003c7d387c51aba0f7c49f40198006003c00c402b873202dc001800f000e067c020802f01d6167c239802b08ae08ac4f6402f808e000c007801900a2016c242802f1465016e1d9804680a30e64003819f008e000c00789eb13e21214149401980322502023c00f000624ba017c7751455000e0178003056e0b5c17a80191372197c4cd402f808e12740018a230f121e9441f802f073211cc00782fb00562642023c00f073200bc0158019005e03ac4d2402f808e12740018a230f121e9441f87811ab600ba023c0030032266c4d98485074e263a017c995211a260a001c0c5000500461648d768007259400180eb0732003c015895c8007000c017894312c2256c0f889590b7e12141e94003800e0b74008802f093a0e64249800f008e000c4b2896112b62574480804101f220fc15e87c30f8a25646ad876f1d720a540d78f1111e5011e01780190e3e25944b0895b1e6212142ba911d12b1004601782571286256c211800f0732001c17e801110d2258c31087c512ca35d427487670ede0b3448085750b4a164c1df809906be230c4798e15060100be00c89668007031c001802e802303e409d400780320e3402380070022122416d80511d7a17244994051893a197c02d4011808e0b6c003839900a224fc49a892f090a09b475e893b0b9200ac008405185b612741cc801900b612144228051030e00ac4b2405b9306256c2e4872e80a30b6c24e8051108a2572028c2db093a00640758845030d011e00c891b1336001c00c894104ce20fa015c3fd016e167c44c82cd08e60de483088c3008e3cfc64280a300b61d82008c0eb000e2a2c516848500210066007801880431c5433982ca803300ac01080eb011e0064028893f126e24cc423849b07ae24b200cc02102f6023c49f805105a6006424d8932811f0b8c015c00f00a200840154051804224ba01cc2e10dae124c017402b84d24412010c0390cbe1b4405983990136008438a821f02fa07ac0c2808f00560edc4a48907123e2cf414f403981360e6401081eb030a072405940218042197c1cc8493043e1b5c01c82e1005e038448340398166008432f8489056e26544c18229123d0086059803900420b5c4d883a7131900be16484e1037a36b43f7402b84a60042010c0b30732124c1ca80b7056e026c10f8711059a22a4017903b1b2200840208379098a19bc07a88c3005612144c884a513a62aac2d887311b3a38f428e8a85059e113c228882d08f610a4147814311a633fc1a08c5900a20c32015c21f073202dc1bc88c301ea026c38882cd005e19bc26284fd004201042498d91207622a405982b7002212944e98aab0b621cc46ce8e3d0a3a2a14167844f08a220b423d8de508520a3c0a188d31a0a321c1a0849b00561e5a008c2b700221d2c6f240398166108c01c910305b100e605984990732124c05b82b701361c4416686ef06f200e431080f5043a048c4a4413b890a21a4202885c8073087c1cc809b0e2222a42118038823f0b7c3af40b38166031632f895a8167259404d80b30ce212941cc8493043e1c4416689d3155616c40178d910042147428881988167026c0598a5d044212b43e28d5d12ca3b6c4ad40b387321c4416681710166257204dc399018a06ec04d89af0276026c4cb811f131504ee04d8962823f12141d3409b818a0e6416681bb077e03d404d811f0c5a048c232889b0f661e2c39b84de8247121415b883f1bca1f1414a876f0449047e4c1830b1329026e1cc80c5059a0efc07a81bb01362a9c09d87c50f8e1ebc3a88733023e048c028895b12c218b441387cd1e1e00b429687951f1504ee41f8327096103160a6813b0cbe031452d81cf05a20fa412e894e839f0bbc00c40c5829a04ec32f82bf0732258c0e780c509123ba454940c589121f146ae86e50aea268407580c51f82243a0e7c48907d20ba43c487a51dd226820a6c13b09123c5440687a5095a126c407878b0516256209dc9b5029a25940e4825d027642043c187890f5e35743d281cf08be119444d87be839f20fc4cc41c983920adc4c6849b039d0c0e03380e6829b05344d142f18e42378a165c2df04aa0e5c0ed8dcb0b96154c7f7868a8523145c13941b580c6044a012c0db0049066624880b700820efc54288c31b3a1144416844f08f6050c0da819911e509a649d83e71265090e1519110844704f4121860e83ab172c1f640b3859a0efc07a8f350c42075201cc2cd077e230c70a8f310b263cd427782690c6a3e7402084950daa0b7c3268e2f1c7a1b3c3d488a11b6e09cc01c80b304fa20b45cf830683ab256c0f88e38838719bc82b419f817216ac1658d7681d7023c007892f073202dc04784990386122425687c51aba067c00783fd03aa0aec49680eb1269070e0cf82e3011e003c49f419f811e003c0cf892f0912003c15d82f51281067e047800f125e023c0078399033e11cc49f419f811e003c4a0808f001e0b540cf84851269067e00782231279023e1cc83fd0932108c10f808f09120afc0e180b7095a1f143e78d5d0f161b942ba8ed1033e1c5482c84d505020454145829118b1) (q (ReplayFast.packedGroup 6 0x15342758231052501c602e8e69021207fc6618715001a368c2528671053e0b3c122807102aa05d46ce844f08f6103400f80af012d042602e84a5014639a42ea85bb209e14343388cc30e2a0a7c167855f0d9201c40ab816680e332e429881f080bb330c38a833d059e00342528671048a0b1407d8493016e017408482a9038e0394038818f06821aec14940719b4601c445882ca838f23b423d8311060611ec7248a170d761ac4824910713ca045a084c33d016e124c07e82c519861c54006904f094a19c43878e4b0642071c1e188ed02121b3c72490010d6222320e3ce4b016e124c167904f01ca071c1a086bb1c7a29aa0e3c51b1f1a2484011405d816e124c07e82cf0c060e4447680e501ba39fc15581c70e1e17747258e750a220c8402e433d99861c5420082cf053e0bcc65a42319caa08c218dc29b078d0a8e73c866504de0a8c538431180d23cba182c00d0e350be67f082828573183414f8cd705720fc2176c43f08820eb215cccd70bd617b467642b18a46145c08b401580360054069403380660e1c16742a786c2312a113c2c305be19343398227072d09ae135833c80af17f402b824a84d7015c82a834280f301e4167424b870a09aa08bc381022e0b3a0fed0f7059d07e618282ce839b0b140e641f785a643720f9c5910b96183a03fc07f1fad018e08a83a100c609f404441d98ae2163a0cec53b0cee17440c08524831f2794670418d83b237040fc838705da063c04c84f5054e1b54158825f00de06340ce81690202367412582bd06160f5c0f3877905f9071616a82b8831f37040ec81f9070a397421f8441070e0bb40c7831507760eb412f8443088201bc0c68dc11b3e3674088849320de04c41c782c500460a0c47181f30d661fd430781c4831f39746e081d903f20e14220838705da097c0378da1031e367c088800d03ee039c096906f075e024417c41f78fea07f40fb82b5025e41bc470856b05f3183414f871d062107e60ec8dc103f20b3a176c1d91cba3704844852304d70bb416741d984be01bc0d08d85097638746ce8e2703b20a040858322838b0c4414f418f9cba097c03784a5031e028c13581c4831f1294037818f01e204420fccda305d907160fc825f00de397417086d71c3a3674088801b06361b5c170801b094a042c40e80e7038a04b447041f99cba097c14184a50dae01bc6cf811101e2063c1708e690fea07e445280e684270ffc17c412983ce0bd2083c19f0006437417a408d830e0c9c753817080db01b402b4035825202c436b82e10426161c0468035020e366a14ac2951d2e0bea1e2c2bb058208a2100c1bd01ba038c2fd808b0401088e6e58222874f16e441d4245858a084416f80e91bc61a1453a8e790e4209c428e83c50ae201bc0c585bb074e09121efc2af1c2d0bb65d182ed07be2f2a1f5c5b707d50fc667385e919d10fbe471821b02250f160fc8e78873f0b742944313873e066c742831286230f142f385e90bd63522130c1b303720984709430b851e026c17d88a706150b6e188819f05b605ea1f6c45d1a19050e36986d102850ae615c84c105d10fae1bf8cbe87d317941f3c71d07c705442ef8cf282b30b0c1f181e080870b0c021815907c710940ee43e18bbe0c5a0c2c26910fa06121efc34d17ad0bb61ac82ec87b7134c13743d98e42076c38e43d587aa0f5e006817c87ab061c193829f10320b321e9c3691d010f461258211050d069e1d08e26822f0f4408b81a70c09016e15d805a87a3045c1e88355068e2f321e8cbc5069e346a11fc23f05950f2619a8018878b35346a585ed1a850ee616a912683d3423c18541a5834a07a218bc71d19e50bce1f283eb062d0a4e1798bac84db2e744e84123824609b43968292876f13bc12243b589763f7a12ece950dbd088612e862904410ece2aa81b68753003439043a782ae21621cdc4eb09e2184a1ccc45718b90e4e19a82e8871b0a8c8224215800621820efc6690c6e372c10a86c50542154c0ef4039806a00e21c4c0b90b460ff41e1437986aa0de2001c003200905460018150801b000c006437f80061da2030c00300c10de60018f8286c3000c84343398006434219bc00314050cd60018fe28667000c52143278006248a18ec00314410c5e0018a768627000c1fb430d80060fd2185c003147d0c260018a7c860f000c4c942fd8006290217dc00314ad0bd60018a1a85df000c54e42e380062a3216cc00313390b5e0018a60859f000c4b742cd800625e2165c00312950af60018938856f000c4d4429f8006269a14ac00314c90a4e0018a30851f000c512426d800628ea134c0031479099e00189f484bb000c50342578006242a129c00313fd08ae00189fa8453000c4fc422580062802110c0031409087600189be83e3000c47b41eb800627020e7c00313c5072600189da8377000c4f041af80060fca0cfc003142506660018a1e830f000c4c34185800628ba0bec003135505ee0018a6882e3000c4d6414d80062a1a0a1c003155104ee0018a088247000c51b40eb84fe3eda070c07100c60e02062c59d216902ce0de90b11aed028e340902e8137000c53340998db21b6c011408f89da3db2045c2a117dd016e1f587e480a3326c7288cb2808f144414e4041800627bc5038edb140100ce04580331a720d54692403386b243ea017c0030065) (ReplayFast.packedGroup 6 0x30d408d8c51036604a46868263025e10ca0d9c25f04b6221c15a8c8f025e00cc2188116833705540fe41998a22392c2ac418f85120faa0b6c35f04ed054607c86310ea63c2a0a3c1470d7e1a9c08e41479966311c2158cb70d4a3302096cbb519f207ec67e403f807e348a092c1250a9a15241d48ce4824b15342a7845c80db18440368116820f123442040cd87a20a2204ec1fd10060272056c0ad031e07945e340ad979e083468e409d9a8a34cc0fd8bd8803b054405a8179003902466ad808c80e7273453a4067801a017e38e8cc280b719f410882df00b50076006801d07c1016600882f0805b027401640558b660cdc678402184f60082027cccb19a2071c5d9403f97aa071c697402d8712215438a810f07fa07441118c06805305c443e8186804b041c0cc401798de005c0128c6707fe003463d86bf0e410096633802d005231a40568c7118da00943ed8d8f0336035c5f44025805a00fc0128c6b015a31c40148c6909ba31b400b804f18f210e4036880718ea13fc120404f815a31c40148c6909ba00fc02a8c6d002e140481982410d2e17942f68c7b18ee369c639402d807e00a46348017004a31ac1b48b9b005a02b463884dd18da14cc607816d009e0e7471480e718e61f7c633805508ae0244096843080ab005c0568c710d2a1ab4819850118f100fe00b802518d60da45cd8029015a31c4299819117420ac46338d85187600fc0738125051500fe7288c2b00e631b41968627100e0a7c308860d0d7e1ba438d88470685009601480ad064a045c0128029015a0c9408b8017010e00a40568325022e108c6348c6d18e200fc60780591d12037c5f4403f802e108c0568c710a0603545f4819b1d121e3402f8def18be08ac19683cd18e900a663382eb002e0dcc5cd835d18d601540568c710a06115c21182310f3a1e843de87630e82019c0668029036607fc3fa8261049e097c13c8c79187600fc63b800d0b6d00a65cd8055002e02b41968c5f174207240dd8e3b049e0a1400681cf0c5231dc11e8c29005201ea066cc6d181e018407385ed077a31ca033c01706e62e6c1ae8c6b00aa02b46388503084608c43cd87ad18da201c63a83cd046d005e0568c71002e2e6c0fd8c6b019a005c0568c711736028c636821d18d207ec6358533075602b46388017173608746348729051500fe34b8e32802f039463380ad18e231b410481df18d231ac716803f0ace09d40338c770112317c63c86970c2a06441e980ad18e21414211843b1876005c12887f8819b453c61d40ad84da31ac0668b9b06fa099c636818f015a31a2066c26d18d6051c6368377038e31a471a836f18522fa403c811b18ce30ec06e86c11b82303c3aa8c5f019a31d20a3c14718f61aec0f6414784da31ac0f2837118d217940a3829318e6142445642938bca07940a38c730bee31d41e682371bfe3812136c33f04ce31b470f8c3b06ce09b2145c11b185109b65cd820d023631a471a8c2884cf099c0f6860918f5099e35d8c7a83db00343908c7a82d7123418341458582051407c86311d7605aa0eec3610163311462781ed1815007610882c3037a02c460982dd003a07720d0c2df02c609c40d0828883ef00640fb82b684cb0a7c2c08256848b202c7d0407b868a01ea120c3450a6d08de1a2830c84630d14198422b868a0caa10ec357059d083e1f282ce841b0d54167420986a60b3a0fdc351059d07961a782ce83bf0d3416741c786960b3a0e1c349059d063e1a382ce81470d64167406b814601aa052c715014905d638a81de82cf00341ec415b85be0f6a007c2dd001d055e1a9831282ab325c1364147805a0de2094c08707650096072802482470034876408f8a2e023a087c715038503de2668264815b13ac70540a3894a028a035c84700d5029617084d880b70264415401187ae02b473488cf0baa016c087829f001a0c2c008803901ed004615e8335014a099c00882fc821f0f5c056805b01de043c14781eb05f618c476d80f915222024106877102b63c2c114410f815a0f5c467805b021e0e8c006828b0f06357402081231db60c1a093c1c903ce0872087c0ad01de39a479581ff01b6043c35f86bb21ca07c2087c0ad1cd2175406d81fb01ba19c402d810905c21b5c08781271b5a36dc17f80330a960b3c73a8292821f036c0568e6901ba19c408485d5094a028c79588c10b0e32dc35e86b30066092c22383191b51042608780d102fe0e7a082c5871ca502b61eb80190006016c15e832f060d02964538306812f1624166405d825208da02dc4a5209e016c13f827b00ba0a6c38a810504820f5c33382090d8211442dc85cb05420aac0118097078a00641e48070812f3ab426181e480e30b943c0876b04ae07c416589fd064d017602d827b003200340be82bb053e0cd417487831aba0ca41658307059a123408580b711aa218411c90ad04ad016e02d801900e2017408583d480b70064038829f00ba00340568e69006a0b3c2dc817d00b6025c085822a812f016c04b810b0611025e246814702160bca038c05d0e2a199c104831b2029017602e8451048219c40068245014a02b42528019001a0a7c228904f07aa02dc1fd817d0596353c3c18d5d07920c1c246903d10c22104310857504ae1b2410788b30a95017602e8e69209e143466186710212368c03882cf0d76))) (q (ReplayFast.packedGroup 6 0x1d466d86bf0d4e063422582a6811b334435f86a7031a112c1b08c4880eb0f341e586ff02e101460b48cb500a20f341e78cbd065a307a00ac015196a00641eb82bb00e60b943c08d5b030e05c4165802909460ee474f83cd0c9e0b6465988b1087632da00ac07307ae0a0400a80b500320aec17287811ab601d411c84e1090621842ba8c13011901d6063808c802b0f5c1e28075050201cc00c82e70f06357400a82cd0162071412b40758502003438e83e319b602cc006871d053e026c0c3810b00ea083c07d82390062414a059c00d0e3a0f8c14f82c500e60f5c05a80c7041606f40f7823b047215d411980b319ea04c461b8ccb19e6120c20b886103ad033606d803281770d8426340b182763bec0a640af8bf2430c36140ad86720b4c16883271df20b2a052c29f211a07a2051c1d903c5026e38e8054812b024c1488558812715840928562807f02b401f408b8116158409282e10ac60664383408b904a04942b0408985ce1e0c6ae8efb05990196032825707fe0ff400683dd02fa0c1c166818703f2123c2c4838b0efd0196072806480d707041af8e7880cb01ac1ff83fd00f205540328ba880d701ac0f8407386720062035c00b00d616e400c83d7057600a2036c185051d01ae072800b00d6154c03983fd07fe066c1fe806b0aa60064036827d0d7e0f5c4ef860b057615d417487831aba1b9424782cc80db01ac2a9807307fa0ffc044812d00da2edc0e18bba81131f841ff8daf0fae04d40dc406b801a002c38d807307fa0ffc0aa80e508ba34a40fe806b17c101ce03983ff1b4608041ff8da301ba01de325832680e7039406e83ff1b4618240db820500ee39c4039827d010307741934077836e003403b871b14ea0be203bc205036e1afc610832680e70ffc6d18607001a1c6c1b2802500e60364424851f011641fa039c3ff1b46181c61087f301c6022c38784351cc901ae1ff821d00d60034304855300e60d8c6d182050c960092039c60907fe071c668406d87fe071c10e800d19d61c6c0368da3199d01b603b81b70d7e3372035c6010bfe33aa032c3ff07fa0c1c0fc82cc804b009418e406185f60a3c2ec809a802b0ff41eb82bb016e042c05e818702e203ec25190830b72172419380750b0e180c7bc8204801701ac00183ff00161c5400a806508aa0d8408a8c5c8017000c0728003002a002c1ff845300d601cc13c81f100f22eb2005c06b00060ffc1fe8249002a114c67d8d0f0c12342c0e1821d1a023a045dc400380d6000c005806101021c540ba860f0c26173c0ea406180c2002c036810300e501b6030806b002a020413f8f8900d902060398061801601ac1eb86dd00ca018404085d30c1a081c162821105be380c2e9804904f20194301808909ca11d423681cd01ae02bc07982048113134c34984ed0199018600a806b00ca115c65b400b802a0f5c005806b000601942ba80608017002c00a8361022a022422b8c548113002c035800302ea022438a855302ee184446388970281022600a811500da01c6052856d0305002e035801501123e2413f827b058a002c03682e11c06060a036c3c900060f5c1e2801506c21c5400c80710b7208bc626400b80d60b1400183d701120f1413d801506c23e2413f871505520abc116810f014a06241e48327001602c42dc80710031002e00580db01ae04c42368db10e1a38f403640898aea000c1eb801500c3179400c8457060e0adc030825705b21234233825d03a6101466981570489020618381f7064d01ce00a802080d70f5c02dc01900770c1c0f382bc805b0bec16b828f045205140f54003802a0f5c01d80bb005a0c9c001811506c20c1c00c818705b20b3415d8405093e37d457f846a80770054001802187ae0c1c00c82b7047e0b62001c019002a188c05a800304b2016c26a8673004211b427088c315063854069803b061e084c261818b0432058a01dc0030c46016c01084d508da13844618a8301a6005470a8259068609542e5802d016a055422a806b090e039c011803b011209f408f406b8bfe03940fe405b8006005422b805b07fa0ffc16681551a5207e4183405b8006096405a862300d601cc1568fe910aa2a6c146841f0472016c222407383e6005422b8259059a01cc647839b03c20c8c37a8e3d1fcd01ce0f982591fae0c7c53f85f70de901ae00181f3002a115c16f8259016a188c14b815506760b3418f859d09a2130c37a870b0232086471e847509c2092c30f80cb034208f41384003802a1c5431183d700d603d400182bb05d21e0c3d78307056e0a6416c406b80060aec270848305d21e0c6ae80610dc500561eb801100c2005400c800305760ba43c18d5d02d61b8a00ac011002a129401a84e5078a193c14a884700220c1c19a90dd056d01861838629056d005636e801106fe16dc00a884705060c2c1f682bb07fe01ac2ba86e1101e1e2c1c940158dba00441bf85b7002a0a0c65f40159bc629d42e785fd00e60b7c36e801106fe16dc36b85e5002a024c040845d184e34f46a38061014634d473b8bdc8103084c040812b015e02d471740938022063a00ac0110dba0dfc2db807314ea378c2fe85f90b9e111c2e5802305be1b5c005801501b603fc04a809305120cb4872811b824e07aa04ac45d1c4a092a049c0d7018a024c18a81968127024c06d80951762) (q (ReplayFast.packedGroup 6 0xc35e83a880530b84163402380061ff4851400fa0a61af40c9400b80060034839400780060034536876480070194001800707ae0b6c00c82bb1b9a001c048400980d618ca003c08900ca003c08180070012057400a4009811200242a88065001e040c00a800b07ae008c0f5828f00f20bec0a88623045100260448065001e040c1eb8015057216e431183c500520062003c08900ca003c08180150112003c01780650206001c13d82110032012406780d1058a0bda003c02d0c460224032800f02060f5c1e281710016002454790830b72183c15c81f104ae001c15e400980ca38640af8beb1cf600241358116805b0f5c311800b005900be007808900ca040c0178015001e00cc2e685b901120194081853907ae0a3c15d806c805f18840188623005e03e418340338112019430786af057100be044821f001600cc056802f014100ce005802d07ad00c60448065001e040c00a400f8112003c032800b00e20052007c08907ae006415d80ad0aea003c76483d7091a188c112400f81120f5c00c82bb015a00c4007817f03020b742ba8d7108ce37cc77d848d0c420c24265813d04320fbc3af40318032022413d802380760f5a007c089001e09ec00580410ba2008c2fb85f90ad201d401881091ea600cc35c84470986058453783d70016046a019c08904f6002c032824b03ea0172018c0230112003c02085690bee01d413d82dd00ca003422880af043209dc0868037006602140828030806f022413d800b001a36dc1de8c070096188c7b0402381123be400780410bf215a42fb80750ba20b7403284a700c602340118099043209dc01b86190d7201fc1d68fd6806f086c1f781b500d200dc070408d801613cc53781f080c7022400780410bf215a42fb80750ba20b74032846108aa1b0c12584ef00c6008c10c816c80eb022400586ad06be13cc02ec19503e10106007808900ca010435586a70c210106020820505ba080c1578089001e019413b807500ba184435f86b3088e0ec427880cc80bb0b7435b844700b901d610280d104060abc0448e5f022603c403a86b70c3e017203ac2af0112019430886bf0d66092c30f80631fb20ec2020c20501a20b7410182b3054a0abc6bf8089001e003433b819d19061a440208e15077d010604480650a76184435f82ed0199003e044800f0cee174414e400f81120b7402b805d0082003c33c829c80bb15142fb8152801f022416e805700ca01043088203053a003c1d886a51fb1015e33690a48083002c1b584f30b7a07c2007c46105ba002c04480650c22080c102829d07be1a940d3824a8017006400583d7011205c40078575015a0aec17487831aba37cc233845f077218540468507001a050c3c08463026e123c020827d0aa6064434a80650bca32d465c84db0a6a1f6c3ee813f0f5a06ba020c06500060052007c0190112019482c8715002a010402b867904fa003c0b98e7d042e23142c340578112019482c871502e2154c15c8187002a09f4193843701460172020c08900ca41642a982b90e2a00640b883d7015a01042dc82d909421bfc40a8d5d02d6119a020c08900ca416400c804100ae022438a801504fa08440808fab02e2061c193878f00bb187412b40578112019482c87150aa60ae42dc8019015a05c454786ff10361e2c40b87b700820b640448715002a1e3c18382571aca193c2b2863f064d010602081010032022403290590e2a005413e83d70aa60ae42dc80ad02e20aec54786ff102a357402e86210d3e1ac4371824300ae123c04382cd016e3cf202ec089015a019482c871502e2154c15c85b9151e1bfc40d878b002a09f41eb80750d4a0c0421b805c80eb0224056806520b21c540b88553057216e454786ff10361e2c00a827d07ae015c36480830cda018402ec05d014602c2030cfab11561dca020c08900ca416438a801504fa0f5c2a982b90b72003405280a705ba17342e88173074a06c40db84f9142206d410b90b70c9e018405680750df620540248d5d01aa01041e1809680c3003403082d6814f0294044806520b21c5405f8019009301240b840a380ca02d416480c5014e028a052c08900ca416438a801504fa154c15c85b9014a1a94180824304e614742f18571016602d40f140b380320b6c1eb817100ba2a3c37f881b0f1602c631f8256814b022403290590e2a005413e8c5480af3d5402b408980320194044800302e1023615d82d505d2420c3c1845f202102261eb82d5056e4374183407584d2079c177404987ae0aec0248187064e17240144049802a0f5c15d80490b7200a2024c3a304ae0b7415d83391e720814024817f011202dc24980e710a20734039c02f002d014600683e6802b061c03983d7001a00541ee8065053e1c741f18171094602942df881b0fd61e2c2ba858104160f140618228802b0144661801507ae003438e830500ea0aec15f83c50f1e0a3a03ac019060a0054006871d0aa605c4251807307ae0b9c3c087831ab635740464051802a01cc1eb8051060a1af4091807502e20aec17387831aba1e046ad84a3011b1bfc2dc82b90aea05ac3724075801a0c2a028c0510032005403983d705760b9c3c081711ab6128c37f83a70149014603983d700320aec0b882cb10fe0ada00ac01903e20054728807307ae0aec0c38051050e0b9c3c08d5b011a) (ReplayFast.packedGroup 6 0xf5c02d80050002004c0018033001600441b08c468007004c0038003001a0164010835b00de076a003c007016a000c0048001000a0064007800d0c0607342368043003e18ac00588c100420db4033400b8002005401980110229000600280070002053c7db80df0035001600c800f0012001c16180010006003405a800b000a053c13c827f1ade40c40ac8a39002a0aac2ba8a6d01fa180c278807d14e6365400b83830cea432422b40178002117404e4005801600640048003053e00340be801704f60b34010857f091e01646788215000a05ec0cf85c1062d005e00a80170065002e001800d0e3a0ea400886bf04f6002a00dc019000e0b0c001800d03c20e341db8a3880330064003801b02f2005200dc007017200646b790a9001e000400d801d01d609fc008803d00fa0454315401d800e000c1d480a90175006e0bc80068033000c0098019075200cc6f180208033000c00980170022003c085860300320d6c03781668033001c006817d07920d8408a8019188e3f3c18385751045005e0088009000e000c11380ba8027000c0048050801f003c00381bf058602ac6b7801b00260024001805101d20444019801106c20304623400f800e06fc16180ab144e078c6b7801b00260024001829f001a39cc536805101d20c9c088803300220d8405d8343189e051c2e182e28013001c01a80450029001e00c825700060a7c006817d020e0c1a000c007000200240d18cc28013001c000800303460022003c0070006330c004c55f0751001e0008517005a3614004800704f61aac3608e51089602ea003c0070012087c0018001081e00b4006817d0a2e023c2ad876509d6000c14f800d19ea005c6788ccb018e15fc2c08221048d001e00480010a2e3614001840f005a00340be829f1d3244940c58c2b1cce09ec026800719a233d46298cf7011e156c3b2850b0c2a10ac00b84d719e208c409985770f3d002614486c1005a3392003c0010a2e000c2ae84eb009d0006007801d0012001c00080df14fe036c16483a3005607840f1816504f601aa00ec0090002037c00381db003a00a40b2802d00760782004c0070002037c53f80db0012000c402855b098a009401183a90de9008e1028003001a008a012c003000e000406f8a7f0012156c26280db100a08142b0837d001a002c01c80238e3201da007c009002a00c40194009800206b40078009003a004408a80070006150c06d80df00520b2444580808013003c00081ab035a049400380090029003e0008087024a000c00685590a22003c38c80150046009406d864a801f04940018001010e156428884c5035a00e422d800b004e003c0ad400b86c2045462640078002000c0068007001600dc09281ad010e156404984c50a2214541da8003053e003401780390e3233c40728cf30bd2336a01cc003075227ca017c11508b600ba01bc007001600ce00183a90241009e0018125035a021c04a400b800e002a011c001000604940d680870ab2024c02340078002001c0d68033003a020c001829f001a008c03083e88047000400381ad006600740418023021a19e401385871cf9008e011800100060034065803705420efc02a40378002001c0d68033003a049402b802701b6069200ec67305be004400e82728067008c0008007035a00540088361027100be458811d0665008e0008007035a1a8c0118003001a1c74008811506c200ba011c003001a09cc38e82df00220076137800f842e06d2003c0330d520004007802300060a7c003801d00220f5c1e28581027608a46aa8252803b0004737801d04f60b1407687908047124c05b8003001a139c1da85af0aba15ac1bd8375078100760008e6f00e5003e001800d066e16cc003ccf10d7a32ea000c003001a001c000801d0046003c73d8c0903b602f404d400f803a000400781f0804700040038023006e00e401d86bd0abd00ee71e864c8073000c0008037000e0b7c0ed8673001a016400e80b503c20a8c84a875d0d7a0e8482540378006008c028402b85b6000c006817d053e15d42ed8317003205c443085c1091a0bd2011c00700060b74014820b0ffa35fa00ec001000e049413e801d059202d403581e3005600a4011402b803a02d416480070002049413e806b03c6150c2ab8003001a017c001800d00b219cc11a82730b5202fc20080e6803b001c00088e704fa000c006801d004e016433981db04e60e8478e40278006014200ec0070002239c2a185570006003416e80f701de027c38e80dd049a279401f4001800e0004005c0030752330c006800b04f200aa005c003075200340be800b04ca33c2000c007000602d453f800105ba00a41058d7f00462012000c007000600340108059003a02d416481cb00060ea4003824f001a329c5d98cc317f2014c1448027032206a40f688cd072a00043a187490bc21d640a4816e8043000c1d48890800f000c01983a9000e0d8408a8398800f00cc00183a90042005400684a5000e01546538bb3198602dc0298283050e2fe410f810b032206a4013882903da022c03d8cf509c6052a003c2c9016a29fc054863303c6001c2cb8e3d13e5001e00381a9198500860108033802a00c6008811506c200bc35e80ba805f316435d8c548053000c006820b00720d940648e728043000c1d48015004200a40928120805b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23992 : (runProg 6 (evenMask 217) (s23992,get4 s23992 0) p23992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h24 h28 h44 h64 h72 h76 h78 h80 h88 h103 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s23992 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1195 u88 88),(R (R Z5489 u106 106) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z7015 u64 64),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,Z2874⟩,⟨⟨Z177,Z4354,Z177,Z177⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5800 u106 106),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z7515 u28 28) u44 44),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3042⟩,⟨⟨Z512,(R (R (R Z5211 u15 15) u79 79) u96 96),Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6248 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z7698 u28 28) u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3242⟩,⟨⟨Z980,(R (R Z5284 u15 15) u79 79),Z980,Z980⟩,⟨Z1867,Z6656,Z1867,Z1867⟩,Z2749,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1327,(R Z5579 u112 112),Z1327,Z1327⟩,⟨(R Z2162 u44 44),(R (R (R Z7111 u24 24) u44 44) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2946⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4540 u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u93 Z1484 93),(R Z5849 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),(R (R Z7572 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3080⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z5229 u15 15) u79 79),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1762 u106 106),(R Z6448 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2616 113),Z7742,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z1023,(R (R Z5300 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1940,(R (R Z6806 u24 24) u88 88),Z1940,Z1940⟩,Z2775,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4218 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1353,(R (R Z5688 u106 106) u112 112),Z1353,Z1353⟩,⟨Z2233,Z7311,Z2233,Z2233⟩,Z2990⟩,⟨⟨(R u78 Z293 78),(R Z4636 u103 103),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1509 29),(R Z6004 u44 44),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z7641 u24 24) u28 28) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3098⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5246 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,(R Z6496 u28 28),Z1815,Z1815⟩,⟨Z2662,(R Z7811 u64 64),Z2662,Z2662⟩,Z3359⟩,⟨⟨(R u93 Z1077 93),(R (R Z5368 u96 96) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1972,Z6840,Z1972,Z1972⟩,Z2796,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4244 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1395,(R (R Z5738 u96 96) u112 112),Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R Z7490 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3017⟩,⟨⟨(R u72 Z392 72),(R Z4696 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1594 93),(R Z6100 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z7669 u24 24) u44 44) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3180 u64 64)⟩,⟨⟨Z931,(R (R (R Z5264 u15 15) u79 79) u96 96),Z931,Z931⟩,⟨Z1849,Z6588,Z1849,Z1849⟩,Z2679,Z3505⟩,⟨⟨(R Z1144 u88 88),(R Z5409 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2033,(R (R Z6868 u44 44) u64 64),Z2033,Z2033⟩,(R Z2838 u103 103),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1199 u88 88),(R Z5502 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2096 45),Z7054,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2883⟩,⟨⟨(R Z191 u76 76),(R Z4378 u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1465 u76 76) u96 96),Z5814,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u45 Z2332 45),Z7522,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3046⟩,⟨⟨(R u12 Z521 12),(R (R Z5216 u15 15) u79 79),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1730,Z6276,Z1730,Z1730⟩,⟨(R u49 Z2587 49),(R (R Z7711 u28 28) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3259⟩,⟨⟨Z984,(R (R (R Z5288 u15 15) u79 79) u103 103),Z984,Z984⟩,⟨Z1871,(R Z6672 u64 64),Z1871,Z1871⟩,Z2754,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4198 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1333 u28 28),Z5622,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2206,(R (R Z7203 u24 24) u88 88),Z2206,Z2206⟩,Z2958⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4570 u112 112),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u93 Z1489 93),(R Z5868 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7582 u28 28),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3086⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5233 u15 15) u79 79),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1771,(R (R Z6460 u24 24) u88 88),Z1771,Z1771⟩,⟨Z2633,(R (R Z7753 u44 44) u64 64),Z2633,Z2633⟩,Z3320⟩,⟨⟨Z1030,(R (R (R Z5304 u15 15) u79 79) u112 112),Z1030,Z1030⟩,⟨Z1948,(R (R Z6819 u24 24) u88 88),Z1948,Z1948⟩,Z2779,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4224 u15 15) u79 79) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1357,(R Z5721 u96 96),Z1357,Z1357⟩,⟨Z2238,(R (R Z7334 u24 24) u88 88),Z2238,Z2238⟩,(R Z2996 u106 106)⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4652 u106 106),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6020,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2513 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3102⟩,⟨⟨Z906,(R (R (R Z5251 u15 15) u79 79) u106 106),Z906,Z906⟩,⟨Z1821,(R Z6520 u28 28),Z1821,Z1821⟩,⟨Z2667,(R Z7836 u64 64),Z2667,Z2667⟩,Z3378⟩,⟨⟨Z1091,(R Z5377 u112 112),Z1091,Z1091⟩,⟨Z1976,Z6848,Z1976,Z1976⟩,Z2807,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4252 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1404,(R (R Z5746 u96 96) u112 112),Z1404,Z1404⟩,⟨(R u45 Z2306 45),(R (R Z7502 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3026⟩,⟨⟨Z406,Z4716,Z406,Z406⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z6187 u24 24) u88 88),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3199⟩,⟨⟨Z936,(R (R Z5268 u15 15) u79 79),Z936,Z936⟩,⟨Z1853,(R Z6604 u44 44),Z1853,Z1853⟩,(R u113 Z2708 113),Z3531⟩,⟨⟨Z1148,(R Z5435 u103 103),Z1148,Z1148⟩,⟨Z2041,(R (R Z6947 u24 24) u88 88),Z2041,Z2041⟩,Z2843,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1281 93),Z5531,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u106 106),(R Z7084 u28 28),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z2891 u88 88)⟩,⟨⟨(R u65 Z227 65),Z4458,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1471 29),(R (R Z5831 u103 103) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2363 109),Z7536,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3050⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5220 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1736,Z6412,Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R (R Z7722 u28 28) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3291⟩,⟨⟨Z989,(R (R (R Z5292 u15 15) u79 79) u106 106),Z989,Z989⟩,⟨(R u109 Z1906 109),Z6696,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2764,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4206 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1342,(R (R Z5633 u106 106) u112 112),Z1342,Z1342⟩,⟨Z2217,(R (R Z7215 u24 24) u88 88),Z2217,Z2217⟩,Z2965⟩,⟨⟨(R u72 Z285 72),Z4608,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1495 93),Z5968,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z7633 u24 24) u28 28) u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3090⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z5238 u15 15) u79 79),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1789,(R (R (R Z6468 u24 24) u44 44) u88 88),Z1789,Z1789⟩,⟨Z2647,(R Z7776 u44 44),Z2647,Z2647⟩,Z3331⟩,⟨⟨(R Z1037 u88 88),(R (R Z5308 u15 15) u79 79),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1960,(R (R Z6826 u24 24) u88 88),Z1960,Z1960⟩,Z2783,Z3710⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4232 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1380,(R (R Z5728 u96 96) u103 103),Z1380,Z1380⟩,⟨Z2276,(R (R Z7340 u24 24) u88 88),Z2276,Z2276⟩,Z3000⟩,⟨⟨(R u72 Z332 72),(R Z4666 u106 106),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1554 29),Z6040,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z921,(R (R Z5256 u15 15) u79 79),Z921,Z921⟩,⟨Z1828,(R Z6544 u44 44),Z1828,Z1828⟩,Z2671,Z3434⟩,⟨⟨(R Z1118 u24 24),(R Z5383 u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1989,(R Z6856 u44 44),Z1989,Z1989⟩,Z2820,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4288 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1409,(R Z5767 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3031⟩,⟨⟨(R u65 Z447 65),(R (R Z5194 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1659,Z6204,Z1659,Z1659⟩,⟨(R u113 Z2554 113),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3208⟩,⟨⟨Z962,(R (R Z5275 u15 15) u79 79),Z962,Z962⟩,⟨Z1858,(R Z6628 u64 64),Z1858,Z1858⟩,(R u113 Z2720 113),Z3566⟩,⟨⟨(R Z1171 u24 24),Z5439,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2053 u8 8),(R (R Z6959 u24 24) u88 88),(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R (R Z2864 u24 24) u64 64),Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1293 93),(R Z5565 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2157 u44 44),Z7089,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u113 Z2927 113)⟩,⟨⟨Z247,(R (R Z4524 u96 96) u103 103),Z247,Z247⟩,⟨(R u29 Z1475 29),(R (R Z5844 u106 106) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),(R Z7550 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64)⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R (R Z5224 u15 15) u79 79) u96 96),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1754,Z6432,Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R Z7734 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z3311 u112 112)⟩,⟨⟨Z1005,(R (R (R Z5296 u15 15) u79 79) u106 106),Z1005,Z1005⟩,⟨Z1930,(R Z6712 u64 64),Z1930,Z1930⟩,Z2771,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4211 u15 15) u79 79) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1347,(R Z5644 u112 112),Z1347,Z1347⟩,⟨Z2223,Z7307,Z2223,Z2223⟩,Z2979⟩,⟨⟨(R u72 Z289 72),(R (R Z4624 u103 103) u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1502 29),Z5996,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z7637 u24 24) u28 28) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3094⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5242 u15 15) u79 79) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1811,(R (R Z6484 u24 24) u88 88),Z1811,Z1811⟩,⟨Z2652,(R Z7797 u44 44),Z2652,Z2652⟩,Z3351⟩,⟨⟨(R Z1041 u88 88),(R (R Z5312 u15 15) u79 79),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1967,(R (R Z6832 u28 28) u44 44),Z1967,Z1967⟩,Z2787,Z3722⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4236 u15 15) u79 79) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1388,(R (R Z5734 u96 96) u106 106),Z1388,Z1388⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7352 u28 28) u64 64),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3008⟩,⟨⟨(R u72 Z383 72),Z4680,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1566 29),Z6080,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),(R (R Z7663 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z926,(R (R (R (R Z5260 u15 15) u79 79) u96 96) u103 103),Z926,Z926⟩,⟨Z1837,(R Z6568 u64 64),Z1837,Z1837⟩,Z2675,Z3495⟩,⟨⟨Z1139,Z5389,Z1139,Z1139⟩,⟨Z2001,(R Z6864 u44 44),Z2001,Z2001⟩,(R Z2834 u103 103),Z3793⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4326 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1441,(R Z5792 u103 103),Z1441,Z1441⟩,⟨(R u109 Z2320 109),(R (R Z7510 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3035⟩,⟨⟨(R u12 Z475 12),(R (R Z5206 u15 15) u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6224,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7688 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z970,(R (R (R Z5280 u15 15) u79 79) u112 112),Z970,Z970⟩,⟨Z1862,(R Z6644 u44 44),Z1862,Z1862⟩,Z2742,Z3575⟩,⟨⟨Z1187,(R (R Z5459 u96 96) u112 112),Z1187,Z1187⟩,⟨Z2068,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2068,Z2068⟩,Z2868,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1196 u88 88),(R Z5499 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,(R Z7017 u44 44),Z2083,Z2083⟩,Z2877⟩,⟨⟨(R u72 Z179 72),Z4362,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5807 u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨Z2329,(R Z7516 u28 28),Z2329,Z2329⟩,Z3043⟩,⟨⟨(R u12 Z515 12),(R (R Z5213 u15 15) u79 79),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1712,Z6256,Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R Z7699 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3243⟩,⟨⟨Z981,(R (R (R (R Z5285 u15 15) u79 79) u103 103) u106 106),Z981,Z981⟩,⟨Z1868,Z6660,Z1868,Z1868⟩,Z2750,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4190 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1328 u28 28),(R Z5580 u112 112),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2189,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2189,Z2189⟩,Z2949⟩,⟨⟨(R Z270 u8 8),(R Z4552 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1485 93),(R Z5864 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2396 45),(R (R Z7573 u24 24) u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3083⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R Z5230 u15 15) u79 79) u112 112),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1763 u106 106),(R (R (R Z6449 u24 24) u28 28) u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2617 113),(R Z7747 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3317⟩,⟨⟨Z1024,(R (R Z5301 u15 15) u79 79),Z1024,Z1024⟩,⟨Z1943,(R Z6807 u28 28),Z1943,Z1943⟩,Z2776,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4220 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1354,(R Z5693 u112 112),Z1354,Z1354⟩,⟨Z2235,Z7314,Z2235,Z2235⟩,(R Z2993 u106 106)⟩,⟨⟨Z300,(R Z4642 u103 103),Z300,Z300⟩,⟨(R u93 Z1531 93),Z6008,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3099⟩,⟨⟨Z883,(R (R (R Z5247 u15 15) u79 79) u96 96),Z883,Z883⟩,⟨(R Z1817 u103 103),(R Z6500 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2663,(R Z7814 u64 64),Z2663,Z2663⟩,Z3372⟩,⟨⟨(R u93 Z1082 93),Z5373,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1973,(R Z6841 u44 44),Z1973,Z1973⟩,Z2797,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4246 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1400,(R Z5742 u96 96),Z1400,Z1400⟩,⟨(R u45 Z2301 45),(R Z7494 u44 44),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3018⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4702 u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z6124 u24 24) u88 88),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2531 49),(R (R (R Z7671 u24 24) u44 44) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3181 u64 64)⟩,⟨⟨Z932,(R (R (R Z5265 u15 15) u79 79) u96 96),Z932,Z932⟩,⟨Z1850,Z6592,Z1850,Z1850⟩,Z2680,Z3506⟩,⟨⟨(R Z1145 u88 88),(R Z5410 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2035,Z6887,Z2035,Z2035⟩,(R Z2839 u103 103),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1200,(R Z5516 u112 112),Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R (R Z7056 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u1 Z195 1),(R Z4402 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1468 29),(R (R Z5817 u103 103) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),(R Z7524 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3047⟩,⟨⟨(R u12 Z522 12),(R (R (R Z5217 u15 15) u79 79) u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1733,(R Z6289 u64 64),Z1733,Z1733⟩,⟨(R u49 Z2589 49),(R (R Z7712 u28 28) u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3260⟩,⟨⟨Z985,(R (R (R Z5289 u15 15) u79 79) u103 103),Z985,Z985⟩,⟨(R u45 Z1873 45),Z6680,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2759,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4200 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1335,(R (R Z5625 u103 103) u106 106),Z1335,Z1335⟩,⟨Z2209,(R Z7204 u28 28),Z2209,Z2209⟩,Z2959⟩,⟨⟨(R u72 Z276 72),(R Z4592 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1490 93),(R Z5926 u44 44),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7587 u28 28) u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3087⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z5234 u15 15) u79 79),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1786,(R (R Z6464 u24 24) u88 88),Z1786,Z1786⟩,⟨Z2639,(R Z7769 u44 44),Z2639,Z2639⟩,Z3321⟩,⟨⟨Z1031,(R (R (R Z5305 u15 15) u79 79) u112 112),Z1031,Z1031⟩,⟨Z1951,(R (R Z6820 u24 24) u88 88),Z1951,Z1951⟩,Z2780,Z3690⟩⟩,⟨⟨⟨Z87,(R (R (R Z4226 u15 15) u79 79) u106 106),Z87,Z87⟩,⟨Z1358,(R Z5723 u96 96),Z1358,Z1358⟩,⟨Z2239,(R (R Z7335 u24 24) u88 88),Z2239,Z2239⟩,(R Z2997 u106 106)⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R (R Z4654 u106 106) u112 112),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨(R u93 Z1535 93),Z6024,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3103⟩,⟨⟨Z907,(R (R (R Z5253 u15 15) u79 79) u112 112),Z907,Z907⟩,⟨Z1822,(R Z6524 u28 28),Z1822,Z1822⟩,⟨Z2668,(R Z7839 u64 64),Z2668,Z2668⟩,Z3382⟩,⟨⟨Z1095,Z5379,Z1095,Z1095⟩,⟨Z1982,(R Z6849 u44 44),Z1982,Z1982⟩,Z2815,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4276,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1406,(R Z5753 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2312 45),(R (R Z7503 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3028⟩,⟨⟨(R u65 Z434 65),Z4720,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6188 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3205⟩,⟨⟨Z941,(R (R (R Z5269 u15 15) u79 79) u103 103),Z941,Z941⟩,⟨Z1854,Z6608,Z1854,Z1854⟩,(R u113 Z2713 113),Z3536⟩,⟨⟨Z1161,(R Z5436 u106 106),Z1161,Z1161⟩,⟨Z2042,(R Z6948 u28 28),Z2042,Z2042⟩,Z2846,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1286 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2144,Z7085,Z2144,Z2144⟩,(R Z2892 u88 88)⟩,⟨⟨(R u65 Z232 65),Z4462,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1472 29),(R Z5840 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7538 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3051⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5221 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1737,Z6416,Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R (R Z7731 u28 28) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3292⟩,⟨⟨Z992,(R (R (R (R Z5293 u15 15) u79 79) u106 106) u112 112),Z992,Z992⟩,⟨(R Z1920 u103 103),(R Z6700 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2768,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4208 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1343,(R Z5634 u106 106),Z1343,Z1343⟩,⟨Z2219,(R (R Z7232 u24 24) u88 88),Z2219,Z2219⟩,Z2967⟩,⟨⟨(R u72 Z286 72),Z4612,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1497 93),Z5980,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z7634 u24 24) u28 28) u88 88),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3091⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,(R (R Z6472 u24 24) u88 88),Z1799,Z1799⟩,⟨Z2649,(R Z7777 u44 44),Z2649,Z2649⟩,Z3333⟩,⟨⟨(R Z1038 u88 88),(R (R Z5309 u15 15) u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1961,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1961,Z1961⟩,Z2784,Z3715⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4233 u15 15) u79 79) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1381 u28 28),(R (R Z5729 u96 96) u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R (R Z7342 u24 24) u64 64) u88 88),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3003⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4668 u106 106),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1555 29),(R (R Z6056 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z7660 u24 24) u44 44) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z922,(R (R Z5257 u15 15) u79 79),Z922,Z922⟩,⟨Z1830,Z6548,Z1830,Z1830⟩,Z2672,Z3437⟩,⟨⟨(R Z1119 u24 24),Z5386,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1996,Z6857,Z1996,Z1996⟩,Z2822,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4314,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1410,(R Z5768 u106 106),Z1410,Z1410⟩,⟨(R u109 Z2316 109),(R (R Z7507 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3032⟩,⟨⟨(R Z455 u77 77),(R (R (R Z5197 u15 15) u79 79) u96 96),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6208 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3209⟩,⟨⟨Z967,(R (R (R Z5277 u15 15) u79 79) u103 103),Z967,Z967⟩,⟨Z1859,(R Z6632 u44 44),Z1859,Z1859⟩,Z2731,Z3569⟩,⟨⟨(R Z1172 u24 24),Z5441,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2054 u8 8),(R (R (R Z6971 u24 24) u28 28) u88 88),(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R (R Z2865 u24 24) u64 64),Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1299 93),(R (R Z5567 u106 106) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2158 u44 44),Z7092,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u113 Z2928 113)⟩,⟨⟨Z257,(R (R Z4526 u96 96) u106 106),Z257,Z257⟩,⟨(R u29 Z1476 29),(R (R Z5845 u106 106) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2384 45),(R (R (R Z7567 u24 24) u28 28) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R (R (R Z3077 u28 28) u44 44) u64 64)⟩,⟨⟨(R u12 Z567 12),(R (R Z5226 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1759 u106 106),Z6436,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2613 113),Z7735,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z1013 u28 28),(R (R (R Z5297 u15 15) u79 79) u106 106),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1931,(R (R Z6794 u24 24) u88 88),Z1931,Z1931⟩,Z2772,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4212 u15 15) u79 79) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1348,(R Z5645 u112 112),Z1348,Z1348⟩,⟨Z2224,(R (R Z7308 u24 24) u88 88),Z2224,Z2224⟩,Z2983⟩,⟨⟨(R u78 Z290 78),(R Z4628 u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1504 29),Z6000,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7638 u24 24) u28 28) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3095⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5243 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u103 103),(R (R Z6488 u24 24) u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2659,(R Z7798 u44 44),Z2659,Z2659⟩,Z3352⟩,⟨⟨(R u29 Z1044 29),Z5343,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,(R Z6833 u28 28),Z1968,Z1968⟩,Z2789,Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4238 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1389,(R (R Z5735 u96 96) u106 106),Z1389,Z1389⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7363 u44 44),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3009⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4688,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1568 29),Z6084,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z927,(R (R (R (R Z5261 u15 15) u79 79) u96 96) u106 106),Z927,Z927⟩,⟨Z1845,Z6572,Z1845,Z1845⟩,Z2676,Z3498⟩,⟨⟨Z1140,(R (R Z5398 u106 106) u112 112),Z1140,Z1140⟩,⟨Z2002,(R Z6865 u44 44),Z2002,Z2002⟩,Z2835,Z3794⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4338 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1443,(R Z5794 u103 103),Z1443,Z1443⟩,⟨(R u109 Z2322 109),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3037⟩,⟨⟨(R u78 Z491 78),(R (R Z5208 u15 15) u79 79),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6232 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,(R (R Z7690 u28 28) u44 44),Z2574,Z2574⟩,(R Z3233 u64 64)⟩,⟨⟨Z971,(R (R Z5281 u15 15) u79 79),Z971,Z971⟩,⟨Z1863,(R Z6648 u44 44),Z1863,Z1863⟩,Z2744,Z3589⟩,⟨⟨Z1190,(R Z5476 u112 112),Z1190,Z1190⟩,⟨(R u72 Z2069 72),(R (R Z6991 u28 28) u64 64),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z2869,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1197 u88 88),(R Z5500 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z7021 u44 44) u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2878⟩,⟨⟨(R u72 Z180 72),Z4366,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1463 u76 76),(R Z5809 u112 112),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2330 45),(R Z7519 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3044⟩,⟨⟨(R u12 Z516 12),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1723,(R Z6268 u44 44),Z1723,Z1723⟩,⟨(R u49 Z2579 49),(R (R Z7704 u28 28) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3245⟩,⟨⟨Z982,(R (R (R Z5286 u15 15) u79 79) u103 103),Z982,Z982⟩,⟨Z1869,Z6664,Z1869,Z1869⟩,Z2751,Z3616⟩⟩,⟨⟨⟨Z35,(R (R Z4194 u15 15) u79 79),Z35,Z35⟩,⟨(R Z1330 u28 28),(R (R Z5603 u96 96) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2203,(R (R Z7127 u28 28) u64 64),Z2203,Z2203⟩,Z2950⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4558 u103 103),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u93 Z1486 93),(R Z5865 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),(R (R Z7574 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3084⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5231 u15 15) u79 79),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1765,(R (R (R Z6452 u24 24) u28 28) u88 88),Z1765,Z1765⟩,⟨Z2626,(R Z7748 u44 44),Z2626,Z2626⟩,Z3318⟩,⟨⟨Z1025,(R (R Z5302 u15 15) u79 79),Z1025,Z1025⟩,⟨Z1945,(R Z6811 u44 44),Z1945,Z1945⟩,Z2777,Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,(R (R Z5712 u96 96) u112 112),Z1355,Z1355⟩,⟨Z2236,(R (R Z7320 u24 24) u88 88),Z2236,Z2236⟩,Z2994⟩,⟨⟨Z316,(R Z4644 u103 103),Z316,Z316⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6012,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2511 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3100⟩,⟨⟨Z894,(R (R Z5249 u15 15) u79 79),Z894,Z894⟩,⟨Z1818,(R Z6504 u28 28),Z1818,Z1818⟩,⟨Z2665,(R Z7818 u44 44),Z2665,Z2665⟩,Z3373⟩,⟨⟨(R u93 Z1083 93),(R Z5374 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,Z6842,Z1974,Z1974⟩,Z2801,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4248 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1401,(R (R Z5744 u96 96) u112 112),Z1401,Z1401⟩,⟨(R u45 Z2302 45),Z7495,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3020⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4708 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z6184,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2532 49),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3182 u64 64)⟩,⟨⟨Z933,(R (R (R Z5266 u15 15) u79 79) u96 96),Z933,Z933⟩,⟨Z1851,Z6596,Z1851,Z1851⟩,(R u49 Z2682 49),Z3514⟩,⟨⟨Z1146,(R Z5432 u96 96),Z1146,Z1146⟩,⟨Z2036,Z6918,Z2036,Z2036⟩,Z2840,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,(R Z5524 u103 103),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z7082,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u65 Z221 65),(R Z4426 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1469 29),(R (R Z5823 u103 103) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),(R Z7532 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3048⟩,⟨⟨Z554,(R (R Z5218 u15 15) u79 79),Z554,Z554⟩,⟨Z1734,(R (R Z6356 u24 24) u88 88),Z1734,Z1734⟩,⟨(R u49 Z2590 49),(R (R Z7715 u28 28) u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3261⟩,⟨⟨Z986,(R (R (R Z5290 u15 15) u79 79) u103 103),Z986,Z986⟩,⟨(R u45 Z1885 45),(R Z6688 u64 64),(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2762,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4202 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1336,(R Z5626 u103 103),Z1336,Z1336⟩,⟨(R Z2210 u44 44),Z7206,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2962⟩,⟨⟨(R u78 Z282 78),(R Z4596 u106 106),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1492 93),Z5960,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7605 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3088⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z5235 u15 15) u79 79),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1787,(R (R (R Z6465 u24 24) u44 44) u88 88),Z1787,Z1787⟩,⟨Z2645,Z7770,Z2645,Z2645⟩,Z3325⟩,⟨⟨Z1035,(R (R (R Z5306 u15 15) u79 79) u112 112),Z1035,Z1035⟩,⟨Z1956,(R (R (R Z6822 u24 24) u44 44) u88 88),Z1956,Z1956⟩,Z2781,Z3691⟩⟩,⟨⟨⟨Z88,(R (R (R Z4227 u15 15) u79 79) u106 106),Z88,Z88⟩,⟨Z1359,(R (R (R Z5725 u96 96) u103 103) u106 106),Z1359,Z1359⟩,⟨Z2240,(R (R (R Z7336 u24 24) u44 44) u88 88),Z2240,Z2240⟩,(R Z2998 u106 106)⟩,⟨⟨(R Z323 u8 8),(R Z4660 u106 106),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z6028 u64 64),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7653 u24 24) u44 44) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3104⟩,⟨⟨Z908,(R (R Z5254 u15 15) u79 79),Z908,Z908⟩,⟨Z1824,Z6536,Z1824,Z1824⟩,⟨Z2669,(R Z7845 u64 64),Z2669,Z2669⟩,Z3384⟩,⟨⟨Z1114,Z5380,Z1114,Z1114⟩,⟨Z1983,Z6850,Z1983,Z1983⟩,Z2817,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4277,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1407,Z5757,Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R (R Z7504 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3029⟩,⟨⟨(R u65 Z440 65),Z4722,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z6192 u28 28),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3206⟩,⟨⟨Z959,(R (R Z5271 u15 15) u79 79),Z959,Z959⟩,⟨Z1855,Z6612,Z1855,Z1855⟩,(R u113 Z2714 113),Z3563⟩,⟨⟨Z1167,Z5437,Z1167,Z1167⟩,⟨Z2044,Z6950,Z2044,Z2044⟩,Z2852,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1287 93),Z5557,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2153,Z7086,Z2153,Z2153⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z233 65),(R Z4470 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1473 29),(R Z5841 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7546 u44 44),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3052⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5222 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1750,(R Z6424 u44 44),Z1750,Z1750⟩,⟨(R u113 Z2604 113),(R (R Z7732 u28 28) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3295⟩,⟨⟨Z993,(R (R (R Z5294 u15 15) u79 79) u106 106),Z993,Z993⟩,⟨Z1924,(R Z6708 u64 64),Z1924,Z1924⟩,Z2769,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4209 u15 15) u79 79) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1344,(R Z5636 u106 106),Z1344,Z1344⟩,⟨Z2220,(R (R Z7235 u24 24) u88 88),Z2220,Z2220⟩,Z2973⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4616,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5984 u24 24) u88 88),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z7635 u24 24) u28 28) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3092⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5240 u15 15) u79 79) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,(R (R Z6476 u24 24) u88 88),Z1800,Z1800⟩,⟨Z2650,(R Z7779 u44 44),Z2650,Z2650⟩,Z3335⟩,⟨⟨Z1039,(R (R Z5310 u15 15) u79 79),Z1039,Z1039⟩,⟨Z1962,(R Z6829 u28 28),Z1962,Z1962⟩,Z2785,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4234 u15 15) u79 79) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1382 u28 28),(R (R Z5730 u96 96) u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z7346 u28 28) u44 44),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3005⟩,⟨⟨(R u72 Z380 72),(R Z4672 u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1557 29),(R Z6060 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z923,(R (R (R Z5258 u15 15) u79 79) u96 96),Z923,Z923⟩,⟨Z1831,Z6556,Z1831,Z1831⟩,Z2673,Z3489⟩,⟨⟨(R Z1121 u24 24),Z5387,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1998,(R Z6862 u64 64),Z1998,Z1998⟩,Z2828,Z3773⟩⟩,⟨⟨⟨Z139,Z4318,Z139,Z139⟩,⟨Z1411,Z5785,Z1411,Z1411⟩,⟨(R u109 Z2318 109),(R (R Z7508 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3033⟩,⟨⟨Z459,(R (R Z5198 u15 15) u79 79),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6212,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3211⟩,⟨⟨Z968,(R (R (R Z5278 u15 15) u79 79) u106 106),Z968,Z968⟩,⟨Z1860,(R Z6636 u44 44),Z1860,Z1860⟩,Z2734,Z3570⟩,⟨⟨(R Z1173 u24 24),(R Z5449 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2055 u8 8),(R (R (R Z6975 u24 24) u44 44) u88 88),(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R (R Z2866 u24 24) u64 64),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3942 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1304,(R Z5577 u112 112),Z1304,Z1304⟩,⟨(R Z2159 u44 44),Z7093,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u113 Z2933 113)⟩,⟨⟨Z266,(R (R Z4528 u96 96) u106 106),Z266,Z266⟩,⟨(R u29 Z1477 29),(R (R Z5846 u106 106) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),(R (R Z7570 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R Z5227 u15 15) u79 79) u103 103),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R Z1760 u106 106),Z6440,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2614 113),(R Z7740 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z1017,(R (R (R Z5298 u15 15) u79 79) u112 112),Z1017,Z1017⟩,⟨Z1936,(R Z6795 u28 28),Z1936,Z1936⟩,Z2773,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4214 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1349,(R Z5646 u112 112),Z1349,Z1349⟩,⟨Z2225,(R Z7309 u28 28),Z2225,Z2225⟩,Z2985⟩,⟨⟨(R u78 Z291 78),(R (R Z4630 u103 103) u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1505 29),(R Z6001 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7639 u24 24) u28 28) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3096⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5244 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u103 103),(R (R (R Z6489 u24 24) u64 64) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2660,(R Z7800 u44 44),Z2660,Z2660⟩,Z3353⟩,⟨⟨(R u93 Z1070 93),(R Z5345 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,(R (R Z6838 u28 28) u64 64),Z1969,Z1969⟩,Z2790,Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4240 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1391,(R (R Z5736 u96 96) u106 106),Z1391,Z1391⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z7382 u44 44) u64 64),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3011⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4692,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1590 93),Z6092,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z7667 u24 24) u44 44) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3158⟩,⟨⟨Z929,(R (R (R Z5262 u15 15) u79 79) u96 96),Z929,Z929⟩,⟨Z1846,(R Z6576 u44 44),Z1846,Z1846⟩,Z2677,Z3500⟩,⟨⟨(R Z1142 u88 88),(R Z5399 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2030,(R Z6866 u44 44),Z2030,Z2030⟩,(R Z2836 u103 103),Z3795⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4350 u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1448,(R (R Z5797 u106 106) u112 112),Z1448,Z1448⟩,⟨(R u109 Z2323 109),(R Z7512 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3038⟩,⟨⟨(R u78 Z502 78),(R (R Z5209 u15 15) u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6244,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R Z7691 u28 28),Z2575,Z2575⟩,(R Z3234 u64 64)⟩,⟨⟨Z972,(R (R Z5282 u15 15) u79 79),Z972,Z972⟩,⟨Z1864,(R (R Z6649 u44 44) u64 64),Z1864,Z1864⟩,Z2746,Z3591⟩,⟨⟨Z1191,Z5479,Z1191,Z1191⟩,⟨(R u72 Z2072 72),(R Z6994 u44 44),(R u72 Z2072 72),(R u72 Z2072 72)⟩,Z2871,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1198 u88 88),(R Z5501 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2090 45),Z7039,(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2880⟩,⟨⟨(R u72 Z186 72),Z4374,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5810 u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2331 45),(R (R Z7521 u28 28) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3045⟩,⟨⟨(R u12 Z520 12),(R (R (R Z5215 u15 15) u79 79) u106 106),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1729,Z6272,Z1729,Z1729⟩,⟨(R u49 Z2586 49),(R (R Z7705 u28 28) u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3258⟩,⟨⟨Z983,(R (R (R (R Z5287 u15 15) u79 79) u103 103) u112 112),Z983,Z983⟩,⟨Z1870,Z6668,Z1870,Z1870⟩,Z2753,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4196 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1331 u28 28),(R Z5606 u96 96),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z2204,(R Z7155 u44 44),Z2204,Z2204⟩,Z2952⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4564 u106 106),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1488 93),(R Z5866 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z7577 u24 24) u64 64) u88 88),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3085⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5232 u15 15) u79 79),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1770,(R (R Z6456 u24 24) u88 88),Z1770,Z1770⟩,⟨Z2628,(R Z7749 u44 44),Z2628,Z2628⟩,Z3319⟩,⟨⟨Z1029,(R (R (R Z5303 u15 15) u79 79) u112 112),Z1029,Z1029⟩,⟨Z1946,(R (R (R Z6818 u24 24) u28 28) u88 88),Z1946,Z1946⟩,Z2778,Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1356,(R (R Z5717 u96 96) u103 103),Z1356,Z1356⟩,⟨Z2237,(R (R (R Z7332 u24 24) u28 28) u88 88),Z2237,Z2237⟩,(R Z2995 u106 106)⟩,⟨⟨Z319,(R Z4648 u103 103),Z319,Z319⟩,⟨(R u93 Z1533 93),Z6016,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7645 u24 24) u44 44) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3101⟩,⟨⟨Z900,(R (R (R Z5250 u15 15) u79 79) u103 103),Z900,Z900⟩,⟨Z1819,(R Z6516 u28 28),Z1819,Z1819⟩,⟨Z2666,(R Z7820 u44 44),Z2666,Z2666⟩,Z3375⟩,⟨⟨(R u93 Z1088 93),(R Z5375 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1975,(R Z6847 u64 64),Z1975,Z1975⟩,Z2804,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4250 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1403,(R (R Z5745 u96 96) u112 112),Z1403,Z1403⟩,⟨(R u45 Z2305 45),(R (R (R Z7501 u24 24) u28 28) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3023⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4711,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z6185 u24 24) u88 88),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3195⟩,⟨⟨Z934,(R (R (R Z5267 u15 15) u79 79) u96 96),Z934,Z934⟩,⟨Z1852,(R Z6600 u64 64),Z1852,Z1852⟩,(R u49 Z2687 49),Z3528⟩,⟨⟨(R Z1147 u88 88),Z5434,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2038,Z6946,Z2038,Z2038⟩,Z2841,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1255 29),Z5526,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R (R Z7083 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2890 u88 88)⟩,⟨⟨(R u65 Z226 65),(R Z4442 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1470 29),(R (R Z5828 u103 103) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z7533,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3049⟩,⟨⟨Z558,(R (R Z5219 u15 15) u79 79),Z558,Z558⟩,⟨Z1735,(R (R Z6404 u24 24) u88 88),Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R (R (R Z7717 u28 28) u44 44) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3263⟩,⟨⟨Z988,(R (R (R Z5291 u15 15) u79 79) u103 103),Z988,Z988⟩,⟨(R u109 Z1905 109),Z6692,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2763,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4204 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,(R (R Z5627 u103 103) u112 112),Z1341,Z1341⟩,⟨(R Z2212 u44 44),(R Z7208 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2963⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4602 u112 112),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u93 Z1493 93),Z5964,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7612 u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3089⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R (R Z5236 u15 15) u79 79) u96 96),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1788,(R (R (R Z6467 u24 24) u44 44) u88 88),Z1788,Z1788⟩,⟨Z2646,(R Z7775 u64 64),Z2646,Z2646⟩,Z3327⟩,⟨⟨(R Z1036 u88 88),(R (R Z5307 u15 15) u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1957,(R (R Z6823 u24 24) u88 88),Z1957,Z1957⟩,Z2782,Z3708⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4228 u15 15) u79 79) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1360,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1360,Z1360⟩,⟨Z2241,(R (R Z7339 u24 24) u88 88),Z2241,Z2241⟩,Z2999⟩,⟨⟨(R u72 Z329 72),(R Z4662 u106 106),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1553,Z6036,Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3105⟩,⟨⟨Z920,(R (R Z5255 u15 15) u79 79),Z920,Z920⟩,⟨Z1825,Z6540,Z1825,Z1825⟩,Z2670,Z3385⟩,⟨⟨(R Z1117 u24 24),Z5381,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1984,(R Z6855 u64 64),Z1984,Z1984⟩,Z2818,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4280,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1408,(R Z5764 u103 103),Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R (R (R Z7505 u24 24) u44 44) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3030⟩,⟨⟨(R u65 Z446 65),Z4732,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z6200,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7680 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3207⟩,⟨⟨Z960,(R (R (R Z5272 u15 15) u79 79) u112 112),Z960,Z960⟩,⟨Z1856,Z6620,Z1856,Z1856⟩,(R u113 Z2719 113),Z3564⟩,⟨⟨(R Z1170 u24 24),(R Z5438 u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2047,(R Z6952 u44 44),Z2047,Z2047⟩,(R (R Z2862 u24 24) u64 64),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1292 93),(R (R Z5561 u103 103) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,(R Z7088 u44 44),Z2156,Z2156⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z244 u77 77),Z4506,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1474 29),(R Z5842 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,(R Z7549 u44 44),Z2382,Z2382⟩,Z3054⟩,⟨⟨(R Z562 u76 76),(R (R Z5223 u15 15) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1751,Z6428,Z1751,Z1751⟩,⟨(R u113 Z2605 113),Z7733,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3301⟩,⟨⟨Z999,(R (R (R Z5295 u15 15) u79 79) u106 106),Z999,Z999⟩,⟨Z1928,(R Z6709 u64 64),Z1928,Z1928⟩,Z2770,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4210 u15 15) u79 79) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1346,(R Z5643 u112 112),Z1346,Z1346⟩,⟨Z2222,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2222,Z2222⟩,Z2976⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4620,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u29 Z1501 29),Z5992,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2498 49),(R (R (R (R Z7636 u24 24) u28 28) u44 44) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3093⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5241 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1801,(R (R Z6480 u24 24) u88 88),Z1801,Z1801⟩,⟨Z2651,(R (R Z7781 u44 44) u64 64),Z2651,Z2651⟩,Z3339⟩,⟨⟨(R Z1040 u88 88),(R (R Z5311 u15 15) u79 79),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1963,(R Z6830 u28 28),Z1963,Z1963⟩,Z2786,Z3719⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4235 u15 15) u79 79) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1383 u28 28),(R (R (R Z5733 u96 96) u106 106) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z7349 u28 28),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3006⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4676 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1564 29),(R Z6076 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R (R Z7662 u24 24) u88 88),Z2522,Z2522⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z924,(R (R (R Z5259 u15 15) u79 79) u96 96),Z924,Z924⟩,⟨Z1834,Z6560,Z1834,Z1834⟩,Z2674,Z3491⟩,⟨⟨Z1128,Z5388,Z1128,Z1128⟩,⟨Z1999,(R Z6863 u44 44),Z1999,Z1999⟩,Z2831,Z3774⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨Z1412,(R (R Z5791 u103 103) u112 112),Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R (R Z7509 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3034⟩,⟨⟨(R u12 Z474 12),(R (R (R Z5203 u15 15) u79 79) u112 112),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6216,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3228⟩,⟨⟨Z969,(R (R Z5279 u15 15) u79 79),Z969,Z969⟩,⟨Z1861,(R Z6640 u44 44),Z1861,Z1861⟩,Z2736,Z3572⟩,⟨⟨Z1186,(R (R Z5456 u96 96) u103 103),Z1186,Z1186⟩,⟨(R Z2056 u8 8),(R (R Z6976 u24 24) u88 88),(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z2867,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R Z5578 u112 112),Z1307,Z1307⟩,⟨(R Z2160 u44 44),(R (R (R Z7107 u24 24) u28 28) u88 88),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z2942⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4532 u96 96),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1483 29),(R Z5848 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2393 45),(R (R (R Z7571 u24 24) u44 44) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3079⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R Z5228 u15 15) u79 79) u106 106),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1761,Z6444,Z1761,Z1761⟩,⟨(R u113 Z2615 113),(R Z7741 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z1019,(R (R Z5299 u15 15) u79 79),Z1019,Z1019⟩,⟨Z1937,(R Z6799 u44 44),Z1937,Z1937⟩,Z2774,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4216 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1350,(R (R Z5658 u96 96) u112 112),Z1350,Z1350⟩,⟨Z2230,Z7310,Z2230,Z2230⟩,Z2987⟩,⟨⟨Z292,(R (R Z4632 u103 103) u112 112),Z292,Z292⟩,⟨(R u29 Z1507 29),(R Z6003 u44 44),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z7640 u24 24) u28 28) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3097⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5245 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2661,(R Z7807 u64 64),Z2661,Z2661⟩,Z3357⟩,⟨⟨(R u93 Z1076 93),(R Z5347 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1971,Z6839,Z1971,Z1971⟩,Z2795,Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4242 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1394,(R (R Z5737 u96 96) u106 106),Z1394,Z1394⟩,⟨(R u45 Z2297 45),(R (R Z7489 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3012⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4694 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1592 93),Z6096,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7668 u24 24) u44 44) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3179 u64 64)⟩,⟨⟨Z930,(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),Z930,Z930⟩,⟨Z1848,Z6580,Z1848,Z1848⟩,Z2678,Z3501⟩,⟨⟨(R Z1143 u88 88),(R Z5401 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2032,(R Z6867 u44 44),Z2032,Z2032⟩,(R Z2837 u103 103),Z3799⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4352 u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1454,(R Z5799 u106 106),Z1454,Z1454⟩,⟨(R u109 Z2325 109),(R Z7513 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3041⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5210 u15 15) u79 79),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6245 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z7696 u28 28) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z979,(R (R Z5283 u15 15) u79 79),Z979,Z979⟩,⟨Z1865,(R (R Z6652 u44 44) u64 64),Z1865,Z1865⟩,Z2748,Z3613⟩,⟨⟨Z1193,(R (R Z5483 u103 103) u112 112),Z1193,Z1193⟩,⟨(R u72 Z2075 72),(R Z7009 u44 44),(R u72 Z2075 72),(R u72 Z2075 72)⟩,Z2872,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23992 ok23992)
