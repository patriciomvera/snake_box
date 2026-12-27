import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s23164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 117660629778496) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789314) (lf 108860778528776) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577798375)) (node (node (lf 9740205138888510980100) (lf 864780749256523806) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062952877763625100) (lf 954873083440300104) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879004368910) (lf 135249997512726) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 1949928)) (node (node (lf 711647915559436422) (lf 6715398548333900709904) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424767508503) (lf 1107970729612066824) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603545) (lf 8560181053094384680996) (lf 48934106603545) (lf 48934106603545)) (lf 115457138711704186634616894)) (node (node (lf 7896026205551489900690) (lf 7896125281440327368728) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1581245) (lf 13288128539) (lf 1581245) (lf 1581245)) (lf 14967038111) (lf 3309873))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 139652339056726) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973286981) (lf 8781623031379431981064) (lf 5973286981) (lf 5973286981)) (lf 1908967)) (node (node (lf 110511187435657) (lf 900815593925050414) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176664260774) (lf 7527082325669036064814) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 135250937036836) (lf 1744981) (lf 1744981)) (lf 16443662517)) (node (node (lf 10035244958226898321416) (lf 7896107262643771342864) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9076653868811560468630) (lf 666610811988508686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 8560181070686570725444) (lf 15101272279) (lf 15101272279)) (lf 3449251)) (node (node (lf 10330573028832560988180) (lf 139648580960286) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575599) (lf 891802896575283236) (lf 12953575599) (lf 12953575599)) (lf 827427) (lf 3350935))) (node (node (node (lf 11074084997) (lf 1376323) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 8264952079822667284510) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 828739301008605196) (lf 128107668906181) (lf 128107668906181)) (lf 13429720636300764741676)) (node (node (lf 1155085) (lf 7526956208386795044880) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 9371954894725486215220) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 12349079608) (lf 134705007206597) (lf 134705007206597)) (lf 17114783927)) (node (node (lf 46732801155093) (lf 7526983234382605828120) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973658265) (lf 10403086356) (lf 101716973658265) (lf 101716973658265)) (lf 1810635) (lf 3195157)) (node (node (lf 253979) (lf 112161729380396) (lf 253979) (lf 253979)) (node (lf 106115624304824) (lf 108862053597232) (lf 106115624304824) (lf 106115624304824)) (lf 1990891) (lf 3359055))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 783720904437121068) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 675621316556144660) (lf 59928551661581) (lf 59928551661581)) (lf 15906480301)) (node (node (lf 918828891648401540) (lf 6420178585559972954128) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973625493) (lf 9371864833728054919240) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 135255903092846) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16443449529)) (node (node (lf 30238650327059) (lf 6715398552731947221016) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 747682760361295894) (lf 1548467) (lf 1548467)) (lf 1810637) (lf 3227941)) (node (node (lf 999903581552459918) (lf 109963242962996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55531042086981) (lf 107762542444612) (lf 55531042086981) (lf 55531042086981)) (lf 15906676933) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 116561655005256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 891787497708060680) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911047)) (node (node (lf 84122371432583) (lf 95668787241006) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026184060967) (lf 963886879764824148) (lf 61026184060967) (lf 61026184060967)) (node (lf 794697) (lf 828744798566744086) (lf 794697) (lf 794697)) (lf 16577880275)) (node (node (lf 783713206178758790) (lf 7895990169053459496976) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 10403020812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 828753594659766310) (lf 53332287332425) (lf 53332287332425)) (lf 140204243271870)) (node (node (lf 1253401) (lf 9371909843336049639448) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 15570526312) (lf 1564735) (lf 1564735)) (lf 8657838175) (lf 3424565))) (node (node (node (lf 1409359877) (lf 783705503086960656) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 7084324430306089467934) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 91268860657676) (lf 48933166948361) (lf 48933166948361)) (lf 1908937)) (node (node (lf 7379382255801213173892) (lf 1144013272338382900) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959233624260750) (lf 8265006131814288850990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 11141120038) (lf 64327403610181) (lf 64327403610181)) (lf 16443547829)) (node (node (lf 79724123619464) (lf 11275534360) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558553) (lf 738675560569667598) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272277) (lf 8781623064364780814404) (lf 15101272277) (lf 15101272277)) (lf 3227913)) (node (node (lf 101715094462601) (lf 12215189558) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292319) (lf 1098968479434702884) (lf 12819292319) (lf 12819292319)) (lf 942187) (lf 3506497))) (node (node (node (lf 13221601413) (lf 13087637548) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 7527136360068471586846) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874296258756) (lf 1107962482066325516) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 15906726093)) (node (node (lf 81000834017446539126980612) (lf 95667175669776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 9371810780636921724982) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 135253084520516) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204310421719)) (node (node (lf 99516071190661) (lf 774711505085366296) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526441) (lf 81367081902100) (lf 12953526441) (lf 12953526441)) (lf 1826971) (lf 3277079)) (node (node (lf 1269907) (lf 139649520484396) (lf 1269907) (lf 1269907)) (node (lf 12953567416) (lf 134150821412912) (lf 12953567416) (lf 12953567416)) (lf 7047258181) (lf 3359063))) (node (node (node (lf 10134560903) (lf 14228414548) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 864786797241565230) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 101165002326036) (lf 130305886822541) (lf 130305886822541)) (lf 16040943791)) (node (node (lf 3154255887) (lf 774711504548495376) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460757) (lf 698139315229851656) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415255) (lf 7305658340891777351716) (lf 135804250415255) (lf 135804250415255)) (lf 135256306548920)) (node (node (lf 100615582834835) (lf 7084360455804573614104) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564843) (lf 972862741730230294) (lf 1564843) (lf 1564843)) (lf 8523620447) (lf 3162407)) (node (node (lf 352291) (lf 123157382692916) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 1098987171132375110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15369543845) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 116561923440716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 8560117987306438590472) (lf 57729259987013) (lf 57729259987013)) (lf 15503777959)) (node (node (lf 110511187370119) (lf 123158389915744) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957943850287122169894) (lf 8264925065921484406828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510157841) (lf 8560181045397803286550) (lf 6510157841) (lf 6510157841)) (lf 1675403390463279156)) (node (node (lf 1140973581) (lf 8264952072126085890064) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669479) (lf 828747552983023628) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 891820483057057840) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 70927023611969)) (node (node (lf 31337759301641) (lf 98966650126366) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523358271) (lf 16510050422) (lf 8523358271) (lf 8523358271)) (lf 123709958095064) (lf 3424567))) (node (node (node (lf 2483134469) (lf 918813493921341456) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8264916051025648255006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028745) (lf 108861046964236) (lf 7047028745) (lf 7047028745)) (lf 7449976939)) (node (node (lf 7379454317793767399556) (lf 1144019869408149568) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416605713) (lf 9371954891426951331886) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762089264516544363790356) (lf 1048624) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443416757)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 101717107974297) (lf 882790748645785614) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272265) (lf 972886379753832518) (lf 15101272265) (lf 15101272265)) (lf 3457291)) (node (node (lf 119309428007061) (lf 14228455508) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114325151) (lf 882796796832153638) (lf 17114325151) (lf 17114325151)) (lf 1925349) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 12080144436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 7822320294045380313118) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874296258696) (lf 91268994875406) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1941733)) (node (node (lf 95117487743109) (lf 109960827043856) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864357) (lf 8265105215404137693238) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 135253218738246) (lf 1761367) (lf 1761367)) (lf 9372058511608756486326)) (node (node (lf 954862087250813074) (lf 963862689435271192) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 499739) (lf 891794094777655316) (lf 499739) (lf 499739)) (lf 1810525) (lf 3359007)) (node (node (lf 10551960982613777399830) (lf 109962840309806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 972878684984377400) (lf 614467) (lf 614467)) (lf 7315693605) (lf 3539287))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 864791195288076342) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 9933160468) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140203773485231)) (node (node (lf 81604190059559036492267526) (lf 918826692624613392) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759956) (lf 85221278351368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 972867685371478052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1040507)) (node (node (lf 118208171548823) (lf 7084369463003828371480) (lf 118208171548823) (lf 118208171548823)) (node (lf 1400987) (lf 11007123492) (lf 1400987) (lf 1400987)) (lf 6376054815) (lf 3309863)) (node (node (lf 1400995) (lf 112162400469046) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 1071984265065775208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047274567) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 117661971955796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528713) (lf 7969885227341442498568) (lf 4899528713) (lf 4899528713)) (lf 1621353597059760200)) (node (node (lf 110510650499205) (lf 810743601377476654) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218744414351) (lf 8265006130714777223212) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 101166076067876) (lf 16309199059) (lf 16309199059)) (lf 2007283)) (node (node (lf 26939175837705) (lf 8264961079325340647440) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651925158) (lf 1044920335097200652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210304249880) (lf 7305793459875714990136) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3219847)) (node (node (lf 48929945329673) (lf 112160789856286) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228243487) (lf 747687708499165220) (lf 4228243487) (lf 4228243487)) (lf 843877) (lf 3277113))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 7895990176750040891422) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 134149814779916) (lf 110514274869385) (lf 110514274869385)) (lf 16040943787)) (node (node (lf 9597722763) (lf 756688309945827344) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 7896107282434980642868) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 127555697705016) (lf 117112149942421) (lf 117112149942421)) (lf 16577880279)) (node (node (lf 12013723795) (lf 117657945423896) (lf 12013723795) (lf 12013723795)) (node (lf 12416639145) (lf 1071941932995690510) (lf 12416639145) (lf 12416639145)) (lf 679963) (lf 3244303)) (node (node (lf 972878684850667668) (lf 98967589650476) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11806208975238779568176) (lf 1071947981182058534) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1925351) (lf 3211591))) (node (node (node (lf 2617319431) (lf 12885450816) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 9371864810638310735902) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 135249460641806) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1941677)) (node (node (lf 918813498284261508) (lf 123154966773776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 7896125303430559924288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 135255500439656) (lf 48934106488855) (lf 48934106488855)) (lf 16577798361)) (node (node (lf 1237015) (lf 6715389545532692463640) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 1071941933398343700) (lf 417835) (lf 417835)) (lf 15101305037) (lf 3490079)) (node (node (lf 122606218043535) (lf 123156980039726) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663171) (lf 1044942876092203076) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3391835))) (node (node (node (lf 13356032135) (lf 17046683715) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674276) (lf 900825489865244736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 909383) (lf 7969876226739257507860) (lf 909383) (lf 909383)) (lf 15973843176)) (node (node (lf 96217938927759) (lf 7379472327789397770256) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 972862740790706184) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 8781478931584518651940) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16376365244)) (node (node (lf 100615985488007) (lf 7527136356769936703512) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 1007664) (lf 4362575917) (lf 4362575917)) (lf 15101321431) (lf 3506479)) (node (node (lf 10773132750418740527108) (lf 139650191573046) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 76974940848136) (lf 1630279) (lf 1630279)) (lf 7986798663) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 99517145063557) (lf 123158187999296) (lf 99517145063557) (lf 99517145063557)) (node (lf 963880284776317062) (lf 135249057988616) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638257863)) (node (node (lf 9740205143286557491204) (lf 1144003926154002462) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 963880282695057480) (lf 1433647) (lf 1433647)) (node (lf 630857) (lf 10067378198) (lf 630857) (lf 630857)) (lf 1933544)) (node (node (lf 783705509597364358) (lf 7379481334988652527632) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633159703) (lf 698136016963354636) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 8560262117887677497380) (lf 53332287348809) (lf 53332287348809)) (lf 115457138711704186097745982)) (node (node (lf 7896026202252887867526) (lf 9371864807339775852568) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 13288824902) (lf 12685058221) (lf 12685058221)) (lf 17114587295) (lf 3326257))) (node (node (node (lf 7158066364012550996100) (lf 3342721) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 139653010145376) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047028805) (lf 81373255860236) (lf 7047028805) (lf 7047028805)) (lf 15638257833)) (node (node (lf 110512261177481) (lf 918841538044854318) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071952929991475342) (lf 8264952088618760306734) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972369477) (lf 11006902308) (lf 48933972369477) (lf 48933972369477)) (lf 2007269)) (node (node (lf 79724190736521) (lf 9371900831738748370960) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 698139315632504846) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 9002902928456405270596) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 84122774184073) (lf 11544100908) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 972867689868099620) (lf 12953575583) (lf 12953575583)) (lf 876647) (lf 3375425))) (node (node (node (lf 13221568645) (lf 1597608) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 7379517371482252951582) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 882782497342357516) (lf 119310502109321) (lf 119310502109321)) (lf 1639370194860736556)) (node (node (lf 42334217707533) (lf 86871082516496) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 7379562420672666271798) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 108864805060676) (lf 121510330671253) (lf 121510330671253)) (lf 16577781975)) (node (node (lf 83418980840614172431630340) (lf 7822131139562495524888) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 9933119508) (lf 12416622761) (lf 12416622761)) (lf 1810587) (lf 3277077)) (node (node (lf 221203) (lf 116559775957036) (lf 221203) (lf 221203)) (node (lf 106115624304824) (lf 118757658394672) (lf 106115624304824) (lf 106115624304824)) (lf 8929278100447367282850) (lf 3375445))) (node (node (node (lf 4764917767) (lf 13691543628) (lf 4764917767) (lf 4764917767)) (node (lf 26941055131685) (lf 864785697729937452) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 90169885884436) (lf 130305886871749) (lf 130305886871749)) (lf 1957999)) (node (node (lf 1171471) (lf 7084261372214724771856) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 9371909876321398472788) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 135256305746036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 15638143161)) (node (node (lf 47832447049751) (lf 7084333434206809341976) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 85222217875478) (lf 1548459) (lf 1548459)) (lf 1826911) (lf 3260709)) (node (node (lf 8191210140077751713934) (lf 112162266251316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943860034904130) (lf 972886381565771846) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15906676901) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 117661166649416) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1044909887320358920) (lf 1646665) (lf 1646665)) (lf 16040911015)) (node (node (lf 92918464454791) (lf 107214062026798) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026184060943) (lf 1008922876038611028) (lf 61026184060943) (lf 61026184060943)) (node (lf 794641) (lf 1107967979624464406) (lf 794641) (lf 794641)) (lf 16577880243)) (node (node (lf 1187857) (lf 8264925050528321617936) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 738675560435449868) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 1107976775717486630) (lf 53332287332377) (lf 53332287332377)) (lf 140204243140798)) (node (node (lf 13745439023113) (lf 11275583518) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 15838961772) (lf 4362592311) (lf 4362592311)) (lf 8657838169) (lf 3506485))) (node (node (node (lf 2483101701) (lf 783715955024183312) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 7379472335485979164702) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 9395634188) (lf 57729259970569) (lf 57729259970569)) (lf 1908905)) (node (node (lf 7379454313395251101828) (lf 864791194952532022) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622125) (lf 9371810776238875213870) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 13153894448) (lf 48933972254741) (lf 48933972254741)) (lf 16443416757)) (node (node (lf 9731948684) (lf 94568200896536) (lf 9731948684) (lf 9731948684)) (node (lf 35737953542169) (lf 747682759824424974) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368585) (lf 9076843027138708570180) (lf 14564368585) (lf 14564368585)) (lf 3260681)) (node (node (lf 119307280507017) (lf 12886278208) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325175) (lf 1107975678689460260) (lf 17114325175) (lf 17114325175)) (lf 876611) (lf 3522881))) (node (node (node (lf 11074183301) (lf 11678277678) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 8265006123018195828766) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 972888033719779464) (lf 81373390077966) (lf 972888033719779464) (lf 972888033719779464)) (lf 15906726061)) (node (node (lf 9887797121270329483268) (lf 98965710602256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339638579237) (lf 7527172402059630149686) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 13154385988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 135805995245751)) (node (node (lf 117110136316053) (lf 864783497632940056) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526425) (lf 81372115238932) (lf 12953526425) (lf 12953526425)) (lf 1728667) (lf 3375385)) (node (node (lf 1269899) (lf 98967723868206) (lf 1269899) (lf 1269899)) (node (lf 12953551032) (lf 135250333057072) (lf 12953551032) (lf 12953551032)) (lf 7047258149) (lf 3408215))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 900815594260594734) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 107762072190996) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17114718439)) (node (node (lf 2080497675) (lf 783718703803252752) (lf 2080497675) (lf 2080497675)) (node (lf 134702322458773) (lf 10402988040) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 8781397866791225835556) (lf 118211661586583) (lf 118211661586583)) (lf 1108019664322756792)) (node (node (lf 118207768879251) (lf 7527082313574408159256) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564827) (lf 1044920335768289302) (lf 1564827) (lf 1564827)) (lf 6510338079) (lf 3211559)) (node (node (lf 417827) (lf 139650057355316) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 1107994370387132486) (lf 117111747322053) (lf 117111747322053)) (lf 1892455) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 117661435084876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 7305793433487435923464) (lf 40136939708425) (lf 40136939708425)) (lf 1908841)) (node (node (lf 110512261111943) (lf 783720904101576748) (lf 110512261111943) (lf 110512261111943)) (node (lf 91277957943850287122169870) (lf 8264952087519248678956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 972859991474765846) (lf 5839167571) (lf 5839167571)) (lf 1675403390463148084)) (node (node (lf 26939175854089) (lf 7379517363785671557136) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617327796375) (lf 882790748511567884) (lf 100617327796375) (lf 100617327796375)) (node (lf 103971162662587912732344344) (lf 1044942872669356080) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 211114890362944)) (node (node (lf 48929945346057) (lf 100066161770526) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309039) (lf 16509788278) (lf 4228309039) (lf 4228309039)) (lf 15101313244) (lf 3522871))) (node (node (node (lf 4630618117) (lf 918841536031588368) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 9371720695450234617886) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745161) (lf 118756651761676) (lf 57730333745161) (lf 57730333745161)) (lf 16040960235)) (node (node (lf 1138699) (lf 918844288233209928) (lf 1138699) (lf 1138699)) (node (lf 1369121227842879504) (lf 8264961099116549947444) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726248130400632852) (lf 107764488110136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023543)) (node (node (lf 1543675923) (lf 105563317338136) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 891797947900542990) (lf 12416639157) (lf 12416639157)) (node (lf 15101272217) (lf 9003056051943247773766) (lf 15101272217) (lf 15101272217)) (lf 3195149)) (node (node (lf 119309428007049) (lf 15033761888) (lf 119309428007049) (lf 119309428007049)) (node (lf 9371810785588483047582) (lf 891803996086911014) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1990885) (lf 3293509))) (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 7896107270340352737310) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296242312) (lf 101164599672846) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15906676941)) (node (node (lf 112709673787525) (lf 112159850332176) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864341) (lf 9371954895824997842998) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 13288603718) (lf 48934106587207) (lf 48934106587207)) (lf 16577896681)) (node (node (lf 7822230218758660702340) (lf 1008898685709058072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1007677) (lf 891797948303196180) (lf 1007677) (lf 1007677)) (lf 6510321749) (lf 3408159)) (node (node (lf 10551960982613777399822) (lf 112161863598126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 891820483057057819) (lf 680003) (lf 680003)) (lf 7852564549) (lf 3211609))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 918834390816620598) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097415308) (lf 738671705970737172) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 140203773452463)) (node (node (lf 87420906365067) (lf 963862688898400272) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002839869819446395028) (lf 828747552714588168) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 1098968476816900132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16443613373)) (node (node (lf 100615582834823) (lf 7822239225953552613400) (lf 100615582834823) (lf 100615582834823)) (node (lf 855787295240175770) (lf 11141341222) (lf 855787295240175770) (lf 855787295240175770)) (lf 1040479) (lf 3391789)) (node (node (lf 1466531) (lf 116560447045686) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 1099005862830047336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274535) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109418018) (lf 123159530176596) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745223) (lf 8560181037701221892104) (lf 57730333745223) (lf 57730333745223)) (lf 1621353597059760200)) (node (node (lf 92919001325701) (lf 819750800632234030) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384971407) (lf 7527172396562072010796) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 108862657576996) (lf 14295916691) (lf 14295916691)) (lf 16443662549)) (node (node (lf 1140957193) (lf 7527136352371890192400) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 1071941932861472780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764553) (lf 8560172056890246201400) (lf 119311441764553) (lf 119311441764553)) (lf 3285391)) (node (node (lf 48932092846101) (lf 116558836432926) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341871) (lf 90170355744804) (lf 8523341871) (lf 8523341871)) (lf 876645) (lf 3359035))) (node (node (node (lf 78582687194285503361908741) (lf 10940039198) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 128105521160359) (lf 8264925058224903012382) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 135249326424076) (lf 128107668906183) (lf 128107668906183)) (lf 1071986469458493610)) (node (node (lf 13624254603) (lf 6420151563962208682000) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 7822338320538517733428) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771141) (lf 129754720993336) (lf 134704738771141) (lf 134704738771141)) (lf 16577880247)) (node (node (lf 14161207443) (lf 123155503644696) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 1098963530759962638) (lf 12416639129) (lf 12416639129)) (lf 104576584825608356753915930) (lf 3375377)) (node (node (lf 7969822186296669536392) (lf 100067101294636) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 96718788228421268288241712) (lf 1098969578946330662) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1990887) (lf 3260743))) (node (node (node (lf 4764803079) (lf 13087801408) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 8265105202209998159902) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 9530507278) (lf 1679437) (lf 1679437)) (lf 15906480301)) (node (node (lf 7527046280383705464964) (lf 139647641436176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 9371864829330008408128) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 15570305128) (lf 65426915254295) (lf 65426915254295)) (lf 16577798329)) (node (node (lf 30238650343447) (lf 7895981166252251250712) (lf 30238650343447) (lf 30238650343447)) (node (lf 352283) (lf 10066550806) (lf 352283) (lf 352283)) (lf 1843421) (lf 3522847)) (node (node (lf 855771350710796430) (lf 139649654702126) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1728707) (lf 1071964473856475204) (lf 1728707) (lf 1728707)) (lf 15638241477) (lf 3440987))) (node (node (node (lf 1122313) (lf 774708756708950046) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 918839888374759488) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 581647) (lf 8560172037099036901396) (lf 581647) (lf 581647)) (lf 15973843176)) (node (node (lf 96217938911371) (lf 7527046280379342618640) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772796967) (lf 1044920334828765192) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 7305793448880598712356) (lf 1777753) (lf 1777753)) (lf 15839494332)) (node (node (lf 118209782210711) (lf 9371810764144247308312) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 12349300792) (lf 4094074925) (lf 4094074925)) (lf 17114603743) (lf 3178801)) (node (node (lf 10773348927599370608674) (lf 109964048269376) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5839069255) (lf 9076428662987640897544) (lf 5839069255) (lf 5839069255)) (lf 7986798631) (lf 3342697))))) (node (node (node (node (node (lf 155655) (lf 3195253) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 139650862661696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035937878814244998) (lf 9127854088) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15638257831)) (node (node (lf 9740205143287027277830) (lf 94569275613228) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941189349415) (lf 1144024267790205000) (lf 26941189349415) (lf 26941189349415)) (node (lf 794701) (lf 738672805482364950) (lf 794701) (lf 794701)) (lf 16577896691)) (node (node (lf 783713206245908618) (lf 7527055287578597376016) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93694038668630720082395158) (lf 698139315498287116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348761) (lf 8781695104366632828964) (lf 53332287348761) (lf 53332287348761)) (lf 115457101795695841518534718)) (node (node (lf 7896026205551489900678) (lf 9371900836136794882072) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548469) (lf 14496235547) (lf 1548469) (lf 1548469)) (lf 1144037465621446814) (lf 3375413))) (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 900812295054622750) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899512329) (lf 82472767504396) (lf 4899512329) (lf 4899512329)) (lf 1908965)) (node (node (lf 110512261243017) (lf 1144009973803499566) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176664260750) (lf 7084369475098456277038) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369429) (lf 101166210285606) (lf 48933972369429) (lf 48933972369429)) (lf 2007253)) (node (node (lf 79724123619464) (lf 9371954874934276915216) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558581) (lf 698140415144149006) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441666201) (lf 9076689904751377694788) (lf 119311441666201) (lf 119311441666201)) (lf 3178761)) (node (node (lf 101715094462613) (lf 11678318638) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114341567) (lf 1044925283906158628) (lf 17114341567) (lf 17114341567)) (lf 942183) (lf 3408193))) (node (node (node (lf 10000375941) (lf 11544059948) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 7527091324072197799966) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 891789696731316236) (lf 128106595131529) (lf 128106595131529)) (lf 1639370194458083372)) (node (node (lf 9887652990688889487364) (lf 11275468816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308953267) (lf 7527136373262611120182) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 118760409858116) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943)) (node (node (lf 99516071190675) (lf 8264852997332330070040) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 738675560972320788) (lf 12416622745) (lf 12416622745)) (lf 1827027) (lf 3162391)) (node (node (lf 221195) (lf 117659287601196) (lf 221195) (lf 221195)) (node (lf 106115624304824) (lf 127553751547952) (lf 106115624304824) (lf 106115624304824)) (lf 7315726437) (lf 3391829))) (node (node (node (lf 4765048839) (lf 13690830915) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 900814494748966956) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 91269397528596) (lf 112713566560397) (lf 112713566560397)) (lf 8523735087)) (node (node (lf 25840603766799) (lf 7379409277394614468624) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025301) (lf 698134917183275016) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 16375611508) (lf 135804250415303) (lf 135804250415303)) (lf 135256306680024)) (node (node (lf 84023517546404981246148614) (lf 7527055291976643887128) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548443) (lf 882790749182656534) (lf 1548443) (lf 1548443)) (lf 6510338135) (lf 3309861)) (node (node (lf 303139) (lf 116560312827956) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1044943975603830854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 123158724870216) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528773) (lf 7231952413996934955016) (lf 4899528773) (lf 4899528773)) (lf 16577781959)) (node (node (lf 110510650499207) (lf 105564391891008) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049777679) (lf 1008923975550238806) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510190665) (lf 7305793441184017317910) (lf 6510190665) (lf 6510190665)) (lf 1108019665060905138)) (node (node (lf 9346855575561) (lf 9371729694952907980816) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015777091751) (lf 747682759690207244) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 972868787567788070) (lf 48933972287513) (lf 48933972287513)) (lf 140203706269886)) (node (node (lf 31337759301653) (lf 94568603549726) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592303) (lf 15973179502) (lf 4362592303) (lf 4362592303)) (lf 12987084341976450695256) (lf 3359031))) (node (node (node (lf 4630585349) (lf 783705504496336912) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 7527046288075924013086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 101164465455116) (lf 7047159881) (lf 7047159881)) (lf 15638012073)) (node (node (lf 7379454317793297612932) (lf 1144014371850010678) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189365777) (lf 7527172397661583638574) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 15838576688) (lf 64327135043605) (lf 64327135043605)) (lf 16443547861)) (node (node (lf 9731948680) (lf 95667712540696) (lf 9731948680) (lf 9731948680)) (node (lf 1405154423445291032) (lf 85221681004558) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 119311307448473) (lf 8560262136579375169606) (lf 119311307448473) (lf 119311307448473)) (lf 3293449)) (node (node (lf 101715094446217) (lf 13423149128) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 90170356400164) (lf 12819226783) (lf 12819226783)) (lf 942147) (lf 3547567))) (node (node (node (lf 13221666949) (lf 11677491246) (lf 13221666949) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 9371810767442782191646) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044945627757707400) (lf 82472901722126) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906726093)) (node (node (lf 95117487743115) (lf 100065222246416) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579221) (lf 7896107283534492270646) (lf 31339638579221) (lf 31339638579221)) (node (lf 9002984002601856041108) (lf 118760544075846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204310323415)) (node (node (lf 810731505810817156) (lf 900812294651969560) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416524441) (lf 828747553519894548) (lf 12416524441) (lf 12416524441)) (lf 1663131) (lf 3408153)) (node (node (lf 1302559) (lf 100067235512366) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 882806692436803640) (lf 565315) (lf 565315)) (lf 7852630117) (lf 3424599))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 918829992770109486) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990904631520952460) (lf 108861583835156) (lf 990904631520952460) (lf 990904631520952460)) (lf 16040911023)) (node (node (lf 3154239499) (lf 864783497096069136) (lf 3154239499) (lf 3154239499)) (node (lf 6936804533563976614036) (lf 738675560167014408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 882795691481890852) (lf 122609976533143) (lf 122609976533143)) (lf 135255501242552)) (node (node (lf 87421443301511) (lf 8264952076524132401176) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 1071941933532561430) (lf 1466539) (lf 1466539)) (lf 778327) (lf 3227943)) (node (node (lf 1351843) (lf 105565330604086) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1044953871208480856) (lf 112713432342661) (lf 112713432342661)) (lf 7449944167) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 123158993305676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 7969876220142187741192) (lf 5973286983) (lf 5973286983)) (lf 1621353597059760200)) (node (node (lf 84122371432581) (lf 810742501865848876) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957943850287122137102) (lf 8264961094718503436332) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933395) (lf 91270471270436) (lf 5704933395) (lf 5704933395)) (lf 13724904574675183108148)) (node (node (lf 1140973577) (lf 7527091316375616405520) (lf 1140973577) (lf 1140973577)) (node (lf 135801968320663) (lf 891797947766325260) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691760790363645214744) (lf 107760730013744) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162371)) (node (node (lf 48932092846103) (lf 105563719991326) (lf 48932092846103) (lf 48932092846103)) (node (lf 4228309023) (lf 1048603) (lf 4228309023) (lf 4228309023)) (lf 15101313240) (lf 3178809))) (node (node (node (lf 2483200005) (lf 1144003925214478352) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 7084333437505344225310) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 127552744914956) (lf 119310502125765) (lf 119310502125765)) (lf 15906726091)) (node (node (lf 1006739467) (lf 1144026463994478659) (lf 1006739467) (lf 1006739467)) (node (lf 1369129474381430800) (lf 8265006135112823734324) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 119311307530437) (lf 108863999754296) (lf 119311307530437) (lf 119311307530437)) (lf 69826975031351)) (node (node (lf 82814444134824463330082835) (lf 109961363914776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526455) (lf 972862741193359374) (lf 12953526455) (lf 12953526455)) (node (lf 14564270233) (lf 9076843028238220197958) (lf 14564270233) (lf 14564270233)) (lf 3244301)) (node (node (lf 828746454143238280) (lf 17047027838) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 972868789379727398) (lf 1581121) (lf 1581121)) (lf 1876163) (lf 3342661))) (node (node (node (lf 1006706695) (lf 12214362166) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 7822338308443889827870) (lf 11745468587) (lf 11745468587)) (node (lf 630859) (lf 127552879132686) (lf 630859) (lf 630859)) (lf 15906676909)) (node (node (lf 112711552868493) (lf 116557896908816) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987297813) (lf 7527172407557188288576) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232775721031) (lf 127557845188696) (lf 52232775721031) (lf 52232775721031)) (lf 16577896665)) (node (node (lf 954862087049461892) (lf 6420241640352802766872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516123) (lf 972862741596012564) (lf 516123) (lf 516123)) (lf 6510321741) (lf 3440927)) (node (node (lf 86441664369572064459407374) (lf 116559910174766) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 891820488761327684) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3277145))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 963870387090407478) (lf 130303739076749) (lf 130303739076749)) (node (lf 614471) (lf 7231952420594004721684) (lf 614471) (lf 614471)) (lf 1144045712696983726)) (node (node (lf 96216999387275) (lf 1008898685172187152) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 882790748243132424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 1107975676205858852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16376496348)) (node (node (lf 118207768879239) (lf 8264961083723387158552) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548349) (lf 393243) (lf 1548349) (lf 1548349)) (lf 778271) (lf 3359023)) (node (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1108013062084804712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449927751) (lf 3228009)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 139652204838996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 8560262102494514708488) (lf 48933166964745) (lf 48933166964745)) (lf 197919140266056)) (node (node (lf 110512261111941) (lf 864786796906020910) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384938639) (lf 8265060173910305767468) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 127554355527716) (lf 16309215443) (lf 16309215443)) (lf 16443662517)) (node (node (lf 3288473613) (lf 8265006115321614434320) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 1098963530625744908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 8560181064089500958776) (lf 14564384981) (lf 14564384981)) (lf 3350935)) (node (node (lf 48932092846089) (lf 117658348077086) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523341855) (lf 828752501791981604) (lf 8523341855) (lf 8523341855)) (lf 942181) (lf 3391803))) (node (node (node (lf 9463472261) (lf 10603749406) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 9371729702649489375262) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 9396289548) (lf 119310502125705) (lf 119310502125705)) (lf 1941613)) (node (node (lf 11476787339) (lf 6641512492847125954576) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 8265060178308352278580) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 134152767569976) (lf 119311307415701) (lf 119311307415701)) (lf 17114783975)) (node (node (lf 7748434236364146507923) (lf 139648178307096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 1107970730014720014) (lf 106115288703129) (lf 106115288703129)) (lf 1827037) (lf 3457297)) (node (node (lf 972878684850667656) (lf 105564659515436) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11806492703664705601592) (lf 1107976778201088038) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1892547) (lf 3293511))) (node (node (node (lf 1543626759) (lf 13423108168) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 9371909846634584522782) (lf 15772016811) (lf 15772016811)) (node (lf 7315497029) (lf 82473304375316) (lf 7315497029) (lf 7315497029)) (lf 15906676941)) (node (node (lf 918828891648401546) (lf 756691608480759824) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573477) (lf 8265096213702441074752) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 135255768875116) (lf 65426780905495) (lf 65426780905495)) (lf 16443580633)) (node (node (lf 47830836387863) (lf 9371720692151699734552) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178124558540946620442) (lf 10067337238) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 14832804045) (lf 3178789)) (node (node (lf 999886538786652302) (lf 100067638165556) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 1098986071620747332) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3473755))) (node (node (node (lf 9739988966106397196292) (lf 783715955963707422) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062952877763674252) (lf 1008911880922333248) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 909327) (lf 8560181044298291658772) (lf 909327) (lf 909327)) (lf 15973843176)) (node (node (lf 96217938911367) (lf 8264916043329066860560) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772698647) (lf 1071941932593037320) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 8560172045895129923620) (lf 53332287348821) (lf 53332287348821)) (lf 134156258083004)) (node (node (lf 6715326495144419672198) (lf 7527172385566955733016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559221) (lf 13153894427) (lf 12953559221) (lf 12953559221)) (lf 15101321375) (lf 3211569)) (node (node (lf 10773348923200854310916) (lf 112163071557696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 9127198728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 6912794663) (lf 3195245))))) (node (node (node (node (node (lf 155659) (lf 3228021) (lf 155659) (lf 155659)) (node (lf 125905424130181) (lf 112163608428616) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466154191170060422) (lf 882780298319101960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577847527)) (node (node (lf 9740205143287027277828) (lf 107213927809068) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 26941189316623) (lf 963882481718313036) (lf 26941189316623) (lf 26941189316623)) (node (lf 630801) (lf 747680004737122326) (lf 630801) (lf 630801)) (lf 16443662515)) (node (node (lf 783713206245908614) (lf 7822203192758487072784) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104730989123407855654) (lf 698140415009931276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106505241) (lf 9076870031144286797860) (lf 48934106505241) (lf 48934106505241)) (lf 140204243271902)) (node (node (lf 7896026205551422750854) (lf 8265105198911463276568) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548461) (lf 14496784472) (lf 1548461) (lf 1548461)) (lf 1843297) (lf 3391797))) (node (node (node (lf 872488965) (lf 774708755769425936) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 6420241643651337650206) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 90169349013516) (lf 57730333745221) (lf 57730333745221)) (lf 15638241449)) (node (node (lf 6198790635083801870468) (lf 864790095440904244) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176664227982) (lf 8264961095818015064110) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 135251071254566) (lf 64327135158341) (lf 64327135158341)) (lf 2007221)) (node (node (lf 79724123619464) (lf 86871619387416) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772813337) (lf 10403037198) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384921) (lf 8560262135479863541828) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 119307280507029) (lf 12080971828) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292335) (lf 1071946881670430756) (lf 12819292335) (lf 12819292335)) (lf 843843) (lf 3440961))) (node (node (node (lf 11074117765) (lf 11543273516) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 8264961087021922041886) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906121) (lf 1044912086343614476) (lf 128107668906121) (lf 128107668906121)) (lf 1941739)) (node (node (lf 9887797105876965343236) (lf 94567664025616) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929043885775664726162) (lf 8265006136212335362102) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406084) (lf 127556503011396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577650871)) (node (node (lf 117110136283283) (lf 9371657641756916432920) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288604825) (lf 747682760227078164) (lf 106115288604825) (lf 106115288604825)) (lf 1827019) (lf 3211543)) (node (node (lf 1302683) (lf 123156845821996) (lf 1302683) (lf 1302683)) (node (lf 12953567420) (lf 130852286480432) (lf 12953567420) (lf 12953567420)) (lf 7852597349) (lf 3490133))) (node (node (node (lf 9597689991) (lf 13691805772) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 1008900885806055468) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 9932505108) (lf 130306960629957) (lf 130306960629957)) (lf 17114718443)) (node (node (lf 2080514063) (lf 7526983229984559317008) (lf 2080514063) (lf 2080514063)) (node (lf 103915996881045) (lf 698136016694919176) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 16509829238) (lf 119311441649815) (lf 119311441649815)) (lf 135256306679992)) (node (node (lf 87421443301523) (lf 8264925054926368129048) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564851) (lf 891797948437413910) (lf 1564851) (lf 1564851)) (lf 794719) (lf 3326245)) (node (node (lf 319523) (lf 117659824472116) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1071965573368102982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 139651399532616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166964805) (lf 7305739390291907379208) (lf 48933166964805) (lf 48933166964805)) (lf 16577781927)) (node (node (lf 92919001325703) (lf 112163273637964) (lf 92919001325703) (lf 92919001325703)) (node (lf 91276186993368266130636814) (lf 1144037461929738336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510190609) (lf 8560172038198548529174) (lf 6510190609) (lf 6510190609)) (lf 2007157)) (node (node (lf 26939175854093) (lf 7527082309176361648144) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107859607) (lf 85221546786828) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 1107986671322202160) (lf 53332287234073) (lf 53332287234073)) (lf 1148553160883421374)) (node (node (lf 48929945346069) (lf 95668115193886) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592287) (lf 16509747227) (lf 4362592287) (lf 4362592287)) (lf 123709958095064) (lf 3408183))) (node (node (node (lf 1409392645) (lf 864780748316999696) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 7822194193255813709854) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286921) (lf 107761535320076) (lf 5973286921) (lf 5973286921)) (lf 15638012073)) (node (node (lf 7379454317793767399558) (lf 1008913531800387648) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416622097) (lf 9371864819434403758126) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632900) (lf 16509747248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443547829)) (node (node (lf 9731932296) (lf 98966247473176) (lf 9731932296) (lf 9731932296)) (node (lf 1405158271937314840) (lf 828747553117241358) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14564368537) (lf 8707836089169320017990) (lf 14564368537) (lf 14564368537)) (lf 3326217)) (node (node (lf 119307280490633) (lf 13691584588) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325167) (lf 91269867372582) (lf 17114325167) (lf 17114325167)) (lf 1892581) (lf 3178821))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468488) (lf 7527172388865490616350) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262138234951729288) (lf 90169483231246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726061)) (node (node (lf 112709673787531) (lf 105562780467216) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638464533) (lf 7896125297933001785398) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 127556637229126) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204310192311)) (node (node (lf 954846693886673028) (lf 954855490180513816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7084382990303170461848) (lf 882790749048438804) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 999920077649821850) (lf 3424537)) (node (node (lf 10551816850382935736334) (lf 105564793733166) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 581699) (lf 891813891691561016) (lf 581699) (lf 581699)) (lf 7315693637) (lf 3490135))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 1008905283852566580) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 135249863294996) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17114718383)) (node (node (lf 3154370575) (lf 900812294115098640) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759972) (lf 747682759421771784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 891802890870849572) (lf 135804116066455) (lf 135804116066455)) (lf 134155989614776)) (node (node (lf 100615985504407) (lf 9371756720948718764056) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466523) (lf 1098963531296833558) (lf 1466523) (lf 1466523)) (lf 8523604055) (lf 3260711)) (node (node (lf 1368227) (lf 109963377180726) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 1071975468972752984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7986815079) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 139651667968076) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 8560172030501967134728) (lf 7047028807) (lf 7047028807)) (lf 197919140266084)) (node (node (lf 92918464454789) (lf 900814494413422636) (lf 92918464454789) (lf 92918464454789)) (node (lf 91277957943849737030778894) (lf 7896071249239915102252) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150867) (lf 11006246948) (lf 14430150867) (lf 14430150867)) (lf 1675403389523623988)) (node (node (lf 3288473615) (lf 7822239221555506102288) (lf 3288473615) (lf 3288473615)) (node (lf 7010591510958326464662) (lf 972862741059141644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438467608) (lf 1044943972181000240) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195139)) (node (node (lf 31337759285257) (lf 109961766567966) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341879) (lf 1269888) (lf 8523341879) (lf 8523341879)) (lf 15101296856) (lf 3211577))) (node (node (node (lf 4630683653) (lf 10939990040) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 7527055295275178770462) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 130851279847436) (lf 128106595147973) (lf 128106595147973)) (lf 16040943819)) (node (node (lf 80396297311661228071944203) (lf 83572547584016) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1369129474381414416) (lf 7527172400960118521908) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 134704470319301) (lf 118759604551736) (lf 134704470319301) (lf 134704470319301)) (lf 17114783987)) (node (node (lf 10134659219) (lf 112160387203096) (lf 10134659219) (lf 10134659219)) (node (lf 101717107875993) (lf 1044920335231418382) (lf 101717107875993) (lf 101717107875993)) (lf 8265118743802991411352) (lf 3162383)) (node (node (lf 972861642219094152) (lf 95669054717996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 70922862534705) (lf 1044926383417786406) (lf 70922862534705) (lf 70922862534705)) (lf 1876131) (lf 3162439))) (node (node (node (lf 1543577607) (lf 12886237248) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 7896125284738862252062) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 129751902421006) (lf 15772262603) (lf 15772262603)) (lf 1941709)) (node (node (lf 774698310208405636) (lf 117657408552976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93089501971846011145191444) (lf 7822338327135587500096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 135254426697816) (lf 65426915254343) (lf 65426915254343)) (lf 16577896633)) (node (node (lf 954862087250813060) (lf 6641602569237720039448) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1007679) (lf 1044920335634071572) (lf 1007679) (lf 1007679)) (lf 6241820749) (lf 3473695)) (node (node (lf 105014031999119) (lf 117659421818926) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 972885282054144068) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3359067))) (node (node (node (lf 13355901063) (lf 17046986878) (lf 13355901063) (lf 13355901063)) (node (lf 846771849111306380) (lf 1008906383364194358) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 614415) (lf 7305793440084505690132) (lf 614415) (lf 614415)) (lf 16040960233)) (node (node (lf 87420906365063) (lf 6420241635954756255760) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424645268) (lf 891797947497889800) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 90168543805476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16376496316)) (node (node (lf 118209782161559) (lf 9371765728147973521432) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575925) (lf 1269808) (lf 4362575925) (lf 4362575925)) (lf 8523603999) (lf 3457327)) (node (node (lf 29140078338053) (lf 123157516910646) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670172895966150788) (lf 1108016360619688046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449927719) (lf 3260777)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 123159664394326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 8707836055084459556872) (lf 57729259986953) (lf 57729259986953)) (lf 197919140249672)) (node (node (lf 92919001391241) (lf 878307492130979886) (lf 92919001391241) (lf 92919001391241)) (node (lf 855780147877691534) (lf 7084360467899201519662) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 129753378816036) (lf 14430134419) (lf 14430134419)) (lf 16443662549)) (node (node (lf 3288473609) (lf 7527172381168909221904) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 1107970729880502284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764505) (lf 7969885260326791331908) (lf 119311441764505) (lf 119311441764505)) (lf 3391749)) (node (node (lf 10330428896601853558792) (lf 123155906297886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575607) (lf 882795697320525860) (lf 12953575607) (lf 12953575607)) (lf 827459) (lf 3506491))) (node (node (node (lf 10000343173) (lf 1376419) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 7527082316872943042590) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 747674507178983436) (lf 128106595147913) (lf 128106595147913)) (lf 1639370194860933196)) (node (node (lf 13624270987) (lf 7379382255796850196496) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 9371864822732938641460) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 135252279214136) (lf 134704738771093) (lf 134704738771093)) (lf 17114783959)) (node (node (lf 1220629) (lf 6346391613663047041048) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 698140415546802196) (lf 12953526453) (lf 12953526453)) (lf 1810643) (lf 3522835)) (node (node (lf 972878684850651272) (lf 109962706092076) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11806492703664705601584) (lf 107762541953072) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1892515) (lf 3342663))) (node (node (node (lf 2617368583) (lf 13422362691) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 9371954882630858309662) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167947789) (lf 675621311187435540) (lf 5167947789) (lf 5167947789)) (lf 15906676909)) (node (node (lf 918828891447050372) (lf 6346391609265000529936) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447589) (lf 7822338331533634011208) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 15838740588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16443580601)) (node (node (lf 47832447000599) (lf 6641611576436974796824) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 738675561106538518) (lf 1564861) (lf 1564861)) (lf 1810645) (lf 3195173)) (node (node (lf 999903581552459926) (lf 105565196386356) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 1107993270875504708) (lf 46734412161093) (lf 46734412161093)) (lf 16443613413) (lf 3490139))) (node (node (node (lf 79791760533807327459983364) (lf 810737553727979550) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 918844286421270600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449665551) (lf 108861718052886) (lf 7449665551) (lf 7449665551)) (lf 1949932)) (node (node (lf 6420178585566483398790) (lf 6641611572038928285712) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 1098963530357309448) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 8781532974780047196196) (lf 48934106603593) (lf 48934106603593)) (lf 70927023792239)) (node (node (lf 7895918115861830975622) (lf 7822338305145354944536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559213) (lf 13154607172) (lf 12953559213) (lf 12953559213)) (lf 17114587351) (lf 3244337)) (node (node (lf 10773348927598900822020) (lf 116561118134336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118210990497927) (lf 101164197019656) (lf 118210990497927) (lf 118210990497927)) (lf 16040927463) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p23164 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dee3bd82b29d13042414182b29d0f00740844e7783ce39da0d7c1af1d0b00fc0564e5d8bb63972741c57b0b25397625e8e5c8f37205c3cd835c9d030e941e34e5b83ce396a728c4d9079e17f47288e7f85fa397a73ec3d70c0610fc2024e7b83de35d273cc6c70639133e0d180ac899b133429f84ce87eb0f541fa4e519ca20ff273bc21d056a1dee3bd87689ceb00dc255813307ce05943d78745901e1d122d0c5a10b3239ce17e821e9cd70f540248e6a810f079c0434e7185ca054271bc60307ae10ec71b45bd8b7a16fc0114e6f8506040a2fcc3cf060617e472f8e519ca21ef2736c3d70bb2012421b8e6b88d20fca734c6b70b8508be0f7822e9bff007406f40878bf637fa042c0850002021a733c311045d39961e6802d07cd36960d28da49cbb0f5472e4df184ba0dca3d8cdf10f61398e0168de49cc3180c1eb843b080939760268e5c9cbf079c2fe821e9b6318146d84e5d88820fd26fcc1e703220bf46fc80849cb70a1c10e4e598506042272bc045029d39563f886189ca70ec42c181de90030bf41698dd1100139463f187709c9f151c23545c18b8219d2726cde30fe1392e144821c9bcb0f342e984a907cd13e61eb84391bc913de27b854509f1362603c8d889c93125c27a4e478d0a17942e14e4589560f9a721c5e50976379a6a6c3d51a99390618188008bf317e426e83fc9c7f389402d87f91c7b020c71dc7e30e590c7e0d5806901590c7618e8367063d38e601e81231c2137560f28dd49003079c400480b83ce0bfc10f8ded0c391ce640587389c6f139c2034e35801e002c0be4e33801605fa400c5f300c2087a200c3d708011dbe0f38133031a0bf410f81650ede1d2640087489c63091422380ae85ef01cc20242f385ee0d841794d7580f235d2717c1710b0213d2716c53d030b0eac3854181830a005c0c04dad8d8236b2715c38f0ad6370a714c1370299389e29885949c4b17c430d4e2384a60a4a710c5e90429387e25c854e9c3b02e406b423187520eb41184e1b874e0c5a70cc13702fd352e14986f11a95385e0618a148ff71e843fd41fd83ca00c413581fc9c2b0d0c1774e13817203fa708c0b901b535860e38d610a9d383e0f78e0d8c1e08c22cbc349016116562cb853d0b29382e184881b0f2320343c843c186920f02704c1cb01b1381e24c868c9c0b1fcc402c8111009380e05c81009c0307c412b80229bff0bfc10f4dfd879e01941fe4809900220226fdc1ef0c16170a6fcc21f1bef041c3924df580ce04aa5fdc11d023e2fea25ac4b51bcd37ce040875f8ebe37c640887268feb1fd43bfc80b0efd37be30c821d1bdb041c3f8477b901e1dea6f5c0811bd31edc40787249bcf0f542218de580860fd2344c5c30d12153a1ddc38d07750f961e683e49bc7203c3db4de18a8615342364ddf800603226eec1e503f9376e03480a89bb30f342e4842307c9375e39a87609bab0b3c2e5803503fd374e2e484270c3537461968769101e1e526e7c255017a03fa6e6c6b10df1053e09b814e81c3160c1d8870c81bb037400680e09a9f0ea46a74dc39b861632367c57f0d9e1c2a6e5c1c1072a056c0e84dc983820e6407781d29b8f18a43414dc5874a1adc38546ad8d5a1a7c2e14dc3877e37063f587ed0f51077e0e381de9b7f157c35286fc9b7b0e943864dbb89c636e639087548797158437d41578df21bec34285df0b8505460a8800f02ad0f260f680410bce0b8c11f821281630f2c1af83c8815f02c400580ae9b6f01341f847198e4e1c5e00487190e2d18de31b8458881301dc2044db58d6e1c2c2a2868c9b6720543f2474f901a1d3a204c3d709de18342044db183de0c3c11d822e9b5f172c0fe4dad87561c22260c4b70982153a6d5c5ed0c3936a635586ea9b4f36543cb47d5901e1fc238dc71b0faa14526d2c13703051e6640087989b470f540f6804f004536466c885149b43178423383ee9b3f10dc6c94d9d9b32186a3a0c8110e81366e59c854e9b3336543f94d978bd2013c1f947b38fc61eca6cac8110ebd364e3018d8c8ecf012c17581528e3b1c743b34d918fee363e40087d488070f5c2014d8d87ae10126c4c3d71b11360e6b48b2c8ea3360c3a84d8b8cc60a92387c2310c16183c3874d898c2210126c3c1ef0461361609b817c9b07205c3f24d8187ae10226bfc3d70c2210226bec1ef0c2208c239ac80b0e6935ee1c083c69af314d469b47c1902e1f023a1c8010e851ffe40587fe9aef20443d84d758c2208ba3e4c8170f911dce40987728f9f1fb43e747218e421f326b9c7b30fc61d926b8c62f08a535be3d888110fa535b630d8d6b8f6220443f94d69838e072c0804d3d867a34f26b3c1f103e60dca6b2c25504f9358e1c386610df935561c58d549ac304ec0ef4d5f85b21e943c3c8130f0d0f6e1ec83db0a9d357624984e29ab70f5c30480770809356615e825507060dca6abc0ef11c90d6614983590611355615d83089aa70cdc0de4d51829606fa6a7c1c702de077a6a6c5e507e9041e4078768820b041400a81068f5720841dd87238e461eaa6a5c81d0e053526149881d903a1dde40187768eeb205c3ba4d47826e008a0f0c1c703c1351624b84ca9a871e8c6a0c8170ea134fe40f87598fda1d6240ac817102934f61be83c09a770efc40a88170f4534e60e0856b071e074269bc0a5037d) (q (ReplayFast.packedGroup 6 0x179c1094d999b321872774cd030fe53b9e15e83a706351fd615987f50c393b9629e84f49dc703542374d45829635120b5c16b02793b8603481a901593b7e121804100d637ba76ec5dd04213b6e3088eb49db300e42eb8ea9059e3b2e3da871d03fd3aa625583e69c8f109c7234e9f8be633e2739c4d9082a0ff2723c5d71bba35cc1f34def8c0a17746acc22f045a084c6ac82109ba717a410948e5924222fc0ae88e48f7717a4108471b993a136438d87ba9a0f01a40d480a69a0b172c6ce4d039b2a07fa680c06d087e02aa67fcd950fe6185a3a1c7430ec533ee0218445015529d6191831d05fa29d267cc0390b9618643f98d771b2a0f946ee845b04c238e23dbc5cb0c3518de01c83e703fe12843db44738be618da237c46f0a8211ca67bc10719ea397c00e8eca99eb17f403281071cde0872679c65b0cf933c614e860b1b0d33be09b8ea91c3133b614e8dee99d733ec5664ce98fe635dc2438dd8993b018c74f4087810e313a64dc58d0e3e1f9a639c25d0b85021e23d80868a2313141fb40879936021c0358d7e810f313c23d808719d201b467540879c8e33bc7238087081633c421e8cec810f021c723840b19da01b421c84fb193a144463940879c8e102c676806d0872021a678ccf10c3e340a677c43f193533b6677861f1a01321622e8dd88fab156c37a430b8616060a28cc0611ce5021e02f847d1a0a360430686091a0e33fc0438cf88a2301742f9861f19e233b42e48dd30faa087c3fb8cf51b1e1b5c67984a919ee162c28c815f0a2118de31b8e9c98e7187c6788c7319d9187e30f8e9c98e717cc02f85c91ba60a0410f87f105f2041c74e8c851b4a31ca76bcd771dab1fcc30e4ed387623b462c181e099d711f46c0860919d53b3e3fc861c8c3f041c30f4d0588fa36043048d049d9b35dc3f98dd29d970be40c14e75828e04f2566c0331ce9294e2e983e69487290c529815b1599290e0af815d14853b2625e83f49d8f2534541815d14493b1602185db07e53b0e726861c9d8308f403580aa9d7f14bc1fa40878b92021a723ce47189d187e3f8861d8c3e166430e4e479d7a391a6a6c4c51a993af60368402902701b44094ded8b06078a6b5cba10a9d33f622f83e499f735ac74546379bda3a2a232ccfd1a02108c67d40bb8176119431b4e9d80be3a7274bc5f304393a2e2e486189cff18242034e7588be3762728c6ef0d0a1bb2723c47b193533f620b840d19f90ba617484c69c8b17841f94e3f8afa07826f7c60b045936be2e48e249aab171430b48178c22101a409c603080d20460c78e74901f019c6c6480d883e38fa401c5f31bdd1fb62e28618810f17cc04347eb88823a2a3f1c0651ca11c3e0f7870e8fc3106c74b47df80aa3a723eec0591cb5168603085a08fb70f5472345f980ca17e23ecc0651cfd07960f28dae839f07040e741d38382074a0fdc1e503f507e60f281f883ff07940ff43e3879a0f8a1f4c3cd07d11f5e1928d5483ab07040ea41d18382074210cc1e704310ff61e783fc843b079c10e421b83ce086a382c6f10e091c0637887008e071bc438147ad884e391209ac7ad02691e4e3d687928eb71eb43ad47318fda1cc23e3c7ed0fd51e863f687c68f071e843c1472f8f421cba3dec7e30f7902de40180b68e7b200c39e4789901a1e2238fc8130e3d1c5640987148077204c01d473f902e1cfa3c6c8170f191cce40887328013203c004453b8fc214ea3cfc7db0a751e763ee853a8e7f1f5c29d47318fbe14ea38fc7d90a750d763cf835c8e2b1e741ae41358e7e04d205bc731016d00ee38f803a80131c540044ebb8c121002718c1b31c61397e0328e5e85ef0f5c17b423183de08c2710c1ed1c4107f62e881fc8c6f0f6431b4dc98aea37226dbc3d51b6d36861ea8da0827b072409e425f83e2097a116c1ef045911661ec8458842b07b410a421383da084a107c1ed041d08460f6821087e30f541f843f787aa0fda203c3d7080d0b1e0f982c683bb071c0ee41e3838e078a0edc1c703b50fce1ea83f287df0f541f74e8f8c1a3a3a6d8c0751b611b3e1d586ce9afb01e46be4d9787aa365a6b1c5611ac53ae61b6836906313ade0b380229d5303cc0114281884e3aa210fc5f303ce3a9c10f427b84f60d8c1404eb5887236326b7cde51ade1462722c0371c893ace3048d8c8fab17bc7538e408ed317c43b487d51c4939ae2f08e6a9ab30e9c6ac47b78592054a3b4c1e7079e1da43db821f07fa0be426881829bdf079c1448dee9d63010c221831e9d5f060c756c01d02053aae2e386149d5300dc6e98d6b1c89021e0438ea79bda186a115c1ef0622183c1154e6783de399a3e2c8130f893a9616481429c8b0f342e48e449d3f0f3c74f480b8be6202a70fc0771afd130e2618e1e87cf0f341f34ea383ce087a739c1e70be639ca086c10d0101383603a81ef062a38326bac1ef1ae93a86014819901053a7e26c83fc9c97079c72547cd8a761f3440687da9aeb0c3c6ba4e9d8be6396a74dc5c91d3317b430c4e978b8e3892733c60f1ccd1fee39787fb0c313a563fd872e9d0b1ec404141ad835a3a12749cdf700f91cb639682b30fc61e02748c6030816363271bc0771c6d3a3e1eb807709de101a3b7c0610edd3a362ae84ca880b180c1eb806d08091ff640887fc9d17010c2ed8de70a5e02b239bc80f0e6d) (ReplayFast.packedGroup 6 0x72c0f78ae904662bbc5a9805120592bbe0e38aee85cb2c1458e82e502a206240d2808300ae2c1a574c1c702323d4404081890326016c5748aef8f4205441728b6e95d32d4c6ba8b3e86233b545728af315d217ac2f685ef0be62bf45808aef0622399c6c38f5504660a0c5738aed021e09943fa4ae9806617240e4861b05021fcc5748d771b2a0f9c6f28f6709422bfc57682e50096055276ac5c903923b5430d82810fe61fe46bb8d951c7640ac5728ae900663d9c1f38de515da128457f804b05d6055276aced50be617c40e481cb1aee36543d6861d0ff238ec8158ae515ee2bbc5748f6703de2bb4025902d87ae008a815c02d033a3d447f250298c6637ea813c1c9038e139c0bf50258b92172c5df804f1735408e2118ceaa043016c80fc19d010516f60e481cb0b79406e80d8bc0a03b11e45e0501b88f62cb280cc11d08be23ea80bc057031601f280ac0b5021e0322809c05b0396071c084829d161a17f477f4f4d80b6171420f8f4ca0232f645d880590be63bfa807c419085e2f8a806c3e520171ec404050098396071c803c29d021140166ca877ca0070c3c71a50018392071c0c4819703162e745af8fff861e05f27fec56b1f913fee145810f05653fe60848d9a9fef18141164ff59fea0a2c1438bb89feb15342a485430a962cac1448d9a9fe7072c0e381089fe32ec41438b308b6b07240e585b49fdf0d942a186fa9dff072c0e381091ad20a0c0858efe9fdb37dc04045b5842207b42da80229fd70e3c1de48498392072c422884900453fa62d186169fcf172478d4fe58396071c0428f61021604045814dcd8abe0e146e64fe38c2201e479a4fe184420cdc1274fdf82960d040dd4fdd8cda36327edc34d0c5606ec02582508ca7192432985c29fb317842ef84c69faf1e443d34fd583e207bc14f4fd385d63f0a7e8c25b05491abe32886470b851a8635086af0b853f2e12980e91f953f3e1d4816f03b507762c0817103b93f362c0817103bd3f2e156839b0cca352a0bcc3a902f2076a7e4c1d30ea31d442c64a4d8ad215ac5264fc78a5216527e2c09f025d3f0e2f382149f830ebc153c6bf0afe1c2a151c2a706d20a8a7dfc65708d53ef6249873e9f77088418e4fb78cde3eda7dcc2211d720a827dbc3af0e193ed640d87009a9319946a48704878b0d2c1e24fb387021bea0eac577073a1ad40ea4d8b873a15dc3814d85874a0f1216bc3a11a79098e13182d68f430c3c03a8d8483ab058c3828d3f03a91e160718d8a85271e14149479b867e0f12107c5e3041d1e2e360870a8f0b1d643bc45398cae0f2a259c2d90f0a1e2c3cd87a10a7212ca740c3811d013ec62af83811ef93ebe3378dac9f5b027c1a6862b04a13eae1138e1a8c97195432585c29f530e4438040cd81a203327cdc3871f353e9e2998594819b03340114fa58a8e11c27d1c5e107e93e8606a812e9f3f052c2654f9d8f221d527cdc55b1f153e6603882a49f2f20543814f95893604f27c9c55b0af13e460a582f09f1f01c40114f8d869602c27c5c6590df53e2632d80d504f90cd61cf833507893e1e1c08f7a9c7f0eb471f4f85873a1c0469f81d29f0719943814f81867e02c27bfc6a70df11cc6398881e8af315e429085909efb1a9437c4f7b87420f1a7bcc57307f61ad427f849309bd3dde35a87009c7f03e471f4347868e02c27bac0f905491f3e3e7881e9ee71acc3804f718996131c0268e449edf0cd40584f6d82b21acc18d4f6b84420a7a7b4c07708051cf639e87569bd3016420e85fd010637a41fe4f678bae3bc270cc1a31c313d962ee804104213d8e409843f02ee02b2409c43f1025369e78182d11b4d3d8602a811300f93d7e0cb8eef0ebe02126a3c06f1a8d3d7608f80849eb717f410e4f599de204646f94f579c7602127aac07119e112fe25f87669d0f01bc74381869ea700ac08c8df31e553d4608d80849e9f17cc3db4f4d810238ec3fc8e249e970edc0588a789e9301cc7594e859d0a379275fc12f11e1294e2ee804f1d7d12b62568a529d7f110475f4f479c761fe477b4ced80e233b27a2c5f30c353d0e0788f4182c21c5a79fc02908523aa279ec04704213cee218861c9e3b17a478e4f398baa0b5403e8f0f8ebe07fa343c04b1e1d18de2eb8636858f1a1c163432f876e0cba79bc04502a93cd62f4804f1ab13cce03a830f045d3cc602585e705d6084a797c7cb09bd0fc602483f09d9310d47644f2d89da3602795c5cb1de13ca62f4804f07ed3c9e76780849e4b3b3c0404f238be2107c0158f218b963c6a31cc63904bd3b3e71d8ece9b3b172c2f68d9d1de13a662e58e98821b009c02a810c9e3f08cc6ba481789ce10d440b4f1d809e0fd278dc7fb01011d0e3a181fe9e3306740424f178bae3aa2708c5d707ca377422d82611c213c560278dee9a9b01346a64def846e37ba789c5db1df5392e2fb8e4a9e2309940644f0f84821774786c2e104253c2e03c8d9e9e070b447814f0980ee364a783c45b1e0b175c1f24f038baa07fa67ec5d719f9115e22b863a9e030af418d4da79b4e0cb23a1c74302850a362fb8059022a0a3477fc0811bee087277ec0751bdd3bee21b83f29df318441164ef7882e18626edc1ab1bb53bd622f8a7e9adb35b41f24ef380ce048c05c8cf49de300c41328ddc9ddf00dc16781fe9ddb018417e8ea29dd7))) (q (ReplayFast.packedGroup 6 0x2ba40658b7700a22d5457d8fef0906000c2da845f162a37ac57b400381960fb4574848316ee047c0288b5515f63fbc2a681c90a92150c2a581cb1b4619dc57b872d1ad62f9c1328b170efa1e043998e3b0102000c062472d8a9a15242a1854b0396071c02d847908f62e9c6cd826502120204141872c95ef3a2458a4ae98392072c5738da315e9032e06583ed96aa2bdc5748b771fde01445aa867715f5032e7f78b7700a22d5457d854d039215242a1854b0396047c1f68419084a2c545ea8da31ad609940658b170cee2f9a58bc1cb038e3fec1598e591665032e01380cb0ef90fb65bb805116aa2bec1f68b1716293a2623c8b1a9bd711ec8098b02962f3fbc23c8dea87db2ddc0288b5515f63fbc0138e89162e0fb42dacbd50cee3afa1f6c5b51d120d941b881f504ee27041ea836506e207d413b8b77023e07240e583ed004604bc41343ed86ca0dc40fa827707da26fa744cb7700a22d5457d8fef0a9a15242a1854b1d1235ac23c8fe69d1316d40138b77023e3fbc0288b5515f615340e485430396368c2368e89135e08dc5d9805901021c9c3928733020e40547258fd29fcb2f6c7f28b309d13016c0e581c91b4616d40138b77023e01445aa8afb1fde020423c87270e521ccc3bf90151d123f4e11b8fd29d1315342a1846d16ee072c0e388f11d1204a27f2cced17613f4e33b854d06e215241b585430a96072c0e382a11ff13afe23c8bda8b6b16d439281070e4e2ddc1328fef00a22d5457d8ebf1fca11e47e98fe78cee2e9a7e9c4791aee009c2a681c90a92150c2a581cb1b4611b433b8bdb07ca166423d8d9b1dfe3f4c5dc4fe584ca15340e4854303962e846d1846d0cee2f9c7258bb31fa708dc4d74ebf96ee047c0288b5515f615340e485430396016c02c8bb31742368c11b846d1d7d16d65bb826504c2047c0288b5515f63f4c02d805900ae2ecc5d08b67046e16d46d8804b179e2d4c0cb80849fa72ddc7acc02717e3047c0404afb8a9a07242a181cb16322bec5f2811f08323f4c5f882651eb12fc658c8afb17ca047c7e984190a9a07242a181cb17e23d665d28da308da11345034bf19fa6016c20c80270396071c23c80811eb22fc439385990e66405459b8eff02120a745db4fd380b6106401381c90396071c22f8bd91b462e9413280810e521dfc23d8e89166d032e39980ca96ab01445aa8b889e471a6437c4b17884a2c5a76ac6990d193a4e0f78e289ce310bc2128bd696ab18a46c94b4d96aa06745a64e298bb20dbc2a586330b861b7c36d868c9bd719dc58d4dd78cee3fba6cec4251761366602c8e931c9533c62128bda95fb009c57e8bb117322c5e7b38d7319f92bf6013805901021c9c3928d95020e392c5d38f6717b506c60e4804b05c206c40a64af985423fca57ac027005a2c4a576cdd701912b9e015802716152b960258fd280a33fbc57e863300a2102c5bb837103920d941b7854b03962bd41ea85e11b4609dc58b8ae515da09940188f2b082e10b408e876115ee2be439a86091e9239fc573812909ca4054413845b0b860fbc34f868c962f10c40284afd80a207240e58afd1b462bd6218842315e92bf60288b770396071c2188ae515fa2bb41328f2b023a1d843bf8ffb05662b9c141812f01fd2c0608387de85cb37ac1724311a04e2d92028cb7715d601447f781cb038e047c580802706222c5c67885f100b62bfc23c847b174e2ca477f8109053a2e62678c6130a9a15242a1854b1ad63d4c6ce805900aa015c5f38bb316662d9c6768cf116df0c3c1284b5f97aa2bfc5cf4b17804e184c2a681c90a86072c0e38da308da11345af8bd508f211ec5ed8b31200e4042188caeb1fde2ddc0288b010c2615340e4854303960c4458b8ba31b462f5c236845316bf117c5034b179ea6367402c805517de2ed48048b3486233fbc5bb805115d62c0408f8b1716e23fbc5bb8aeb00a22c045b7811f162e0f5c0e481cb03da368c011804b06222f6c5a78dab004e1fcc3fc8d771c763d4480b8189204e2d7a188c3110fe635dc56643119d363a2c2f585ef06222fda5b7c11f1d9e2dba5afc1c903962d7c6d18acd16c92dbe0138f51021a02040c4805900ae409c5b0900916492c5e1328f2b1ea61d843b2805500ae1dfc71d82b31ea20a0c0c490271fe62c92580c11f162e2c045b78b0b00563b3c7f280810312015c6cc4b6f96020f5c0e481cb03da178c6d18023162600940258b0516de3f9480b81891b33409c5834b6f8e4e38ec6bb87f9095a3a6c7458b1d163617bc2f98633163e2c343428dfa960307240e58b15160217c402d8da3162600b47f34b0196162c5457fc05b1e452bce040805b17052bbe57b8ae988f22bf2188c4e51b0101465bb81c9039601445748ae515ea368c1888aec95d32ddc5748b130c3a046401387f30ff2365471d8f2b1ea202045cf819d0326016c02c8bcd16ca2f5478f8bb095d32ddc0e481cb1b462ba458585cb005618743f987f91b2a38ec0ff8fe5059206240c98199160e2c140268e2895d30c4408c81cb0392368c76780270392071c7a88081031206740c98059173a2d7c7ff8b9886233664795405180a22dda172c05b07f9014676783111daa3b5c01685c907ba1eb41f38de509422dec17281191ea202040c4805100b22eec7388b4680a30b9408c808100b63d440c981890392) (q (ReplayFast.packedGroup 6 0x1f6c59b80270b692cde001841f00a602747924b0f8b920f92580c5fd0fb91f6e23d8b36851b10642188be48013000c03d807900e600241258dd683632edc5dc8e9b1761002603d800300f237ac127836b00e60dc414f807700a60274094828d0fb600242188b36801310c458c8b6b176e22bc01380b5085e00245f687250362405c5ab47db80e601dc03c80530fb62c645b58b37176e22bc5c347db80f201dc03981c7161e3fd4470890307fe24243ed8b2b164a2ce4581815d004e36623edc7db08fa1c945808bb8961f00645c586330bc6006c30485c300e601dc03c8053161e2cac5928b030be6009c04087251c76041c3fc8e410c322cf42e3868516752c3e03c87db0e4a041c74e8b728fb70434584428d800601cc03c807700322e2c5d78b2d178a2c3c5b185f3004e10c4146810d178e1c9c3928e3b0c6618246bb81070ff22b347208bbf17961f6c7558bc89bd701ec00180731baf04a444b4da3808e368a115c37106d608ac7cc8e66824f01140934daf8346029a6d1c5e304ea0842682cd6919d7048c0014bf38396000c704865b01ad2f66005803d00052e9603388d191a22cb25cbc00300ce01b480d47438baa0b543a14b87804e043405a80090e490866143819105fa3d846fb82188e6f07240e581ef00f2008a0b0c5d7007203c66f98ddc8013079c39b8107043a086407885a702c200225bdc4310be63c825b4c5bd1b192d5623d8b82962f0a1c4824b138aee074a585c0731fe52bee005810895f304bc0824a2594d603bc51248b391a222ca57bc0791df12ba63d283b894db11f458d48d188fa11ec5f348b38a9a15242a1854b1b3611e459948a3965611f45dc45078a0e05745b44897813a0d941b58543112e23d45bb8b97078e162c4768b8701961b8437c48978a92150c2c9488f838e23742a683710a920dac2a1854b054a23ac0778b2d1b363fd423c80791665221e795900505651fb674a87ec8ef70a243bd8e4a8f0310743f140c5832613646f4409d80062ddc584810f02322c9c0338aea812f00e42eb88971ecd01462088dae800715342a1800300a207bc443846d16ee0dc40e4836503962c2408e80c5047a08d413b888f07ae008c04b809d11a2228c2118781118d228e5ec8ba504ca4062447c88f17b22e945f2845f006609942eb8ddd081a225e6b983e4911f15342a485430a9620cc4478acd19d61ed42f8871d1e5635aa447cbd5173e17c4415cd051e550316001805103de221c415888f018a20ce20b842317a903164478051018a198c00181ef110e085c4198bd508f63f92419c1cb039201440f7889700462ddc0628ced161204742a685430006221c236845f025620ca44bc88f16ee20ac028800303de221c0628ced161204741b88365008209dc44b8acd0f6a1c747958b2908f62e82447cb771056014400181ef110e0314305822d161204741b881c906ca072c1eb8023008209dc4478897159a1ed438e8f2b16e1225e0208781112e2992447c40b1fb920ae7f780510a9a150c00181ef110e11b4062867719da2ddc584837103920d940e58bd908be20ac1eb8023008209dc5d28265138120ae59b847b17c903160628680904f3afc5ea47818f022c4a062c37106d601443028003047a08b415280c5101f2e0c3d9c4791719032e5cb83b716f5031621f880e80a3014442480510196000c0628b8307db10e47a440c596ee000c1f6836506e209dc0658dd70a9a150c23680c516122dfc5c48423111d02662a685490a86152c58a82651ad50146065836506e20fb413b800316ee3fbc41580991fea19dc451803104ca22bc79587610eca1cd43d98051159a3fc2028c11d0bc2010c443882700a2028c1f9845b202a2ccc02185bd1d6922be59b8287176d228e5cc8287165102661b58371053e212c5bb882b023a0dac1b8829f0196000c0e481cb018a026401148878392072c1ea8043004520ae1b58371053e032c0018b77162a2c345818117050e0f5c0e481cb013216f40118d8d1112028c41540998a9a150c021846d013224144758483013a240a04cc099012e29ac2418a6c8197032c3bec47b164d032e065836506e20fb413b800316ee3fbc2a685430efa21246eb888708da223c20b840d17b1223e08e888f112e234404b8ef516fd225e04e80991189223e08e81c90396223c0114887823a07240e580430046221c447c88f16e2099402880a3104d223e44b826516e1221e1b2836f0816105c20a8fa3174a2fb425d84bd04ca2fcc5ab82f505aa2252424c37106d62be23bec3f9161a2c2c3be8b190cee2bda3bec5fd00ca072c0e384171e9e1fc40838e590439032e1b283ed16ee3fbc2a4836b0a860f540658b13161a2c2c20680650bfa00e423c8b1b0cee2c6474587f30fe235dc6ca81071bb2079410e82ab090a0f1c2c988ae81971df41b2837107da09dc2a6854307aa11b4009800316ee072c0e381011092032c3c0c265173d032e22f840d01951df61b88fef0a9a150c1ea846d16ee0dac14f85b50efa3fd433b8781176e2ec42f8841719d51e062fe8287166210346758b368efb228c22f872d88f62cc22dac47b16050fb60e581c91b4615342a1846d03da000c0208023018a2ddc58481cb039207b402080231b462dfc08e845f081a20cc065c8b30146223a062c3d7170501460e481cb110a221c011400387da) (ReplayFast.packedGroup 6 0x1640128b8b17e21c9c3928d77020e392c1888f3f0cee2fba188c0471716175c7f3422b9c9608742fd8bf6821b39c402c8b8b169e2e7c5eb810d023e3a846cc8f390e4a2f6c5ee81070c66170c3428bdf0bf61f7477f8b308363047c004800b0006011c0d88b730622012401283150456187c0cc80850e4e1cac6bb8d950f3213245e68f1717391326005800300920114023854b0a86132438e8b9f09560d942a4836b0a860f0c2c78bad076e162c56e471d859e17bc1978be08c3f2f5c5d18bd10bf3175c7af45ef8bae3bba2dac8cb028222da115c54b0016180c0098b8b0a9208ec6d88e93045613d46bf43158016000c0228b408623002c730428d8dc6091a086c199021a2f5a0d8c00b1d2200260048431171104360c4818b062100260048b8881a3044c040400981a20024086828d001601240228047036216d418a90090bde172430e800b038e1fcc3fc8d771b2a38ec1f38081010a015c0c485f9167e400c8138b4c8bf31c7480045ef838e2e7c5a785cb17b617b430c87f30ff2365471d8dd5010a405c5e6818920062d9218ac00b009216d4023804507ae2e2c18a8b9f169e2cc42e5805501021c9c71d8d950ff207fc30c82d50bde17b45ee8bdf0bf22f6a18ac00b0b6a011c02283d700f62e2c18a8dd908b604b406e82610fb61c9c71d8d950ff2079474d8e8b168a17bc256861e8fb7020402a8b26862b071c3da8d770e5e1fcc04080851d16015402b81890bde2c9459e83151c691c760a081fe8c3f2e9c5d58ba90bf318cc34285df1bf516d60e3810b023e04547018b2c83630a3400581b10216047c08a8d828363002414680450016043406881b10102021402c805703122d1c5b0902703322ed20d8c009051a011c0228049002204340688e3b0ff216d40d8805916f506c671d87f90e4e35dc1eb8b8b176206c45a386330c1212b47458bbb0bde177c5de86850b8516d65cf8b990b923d12146c10d01a20f5c0048b8b0392072c39b828d08b611a42fc85b50c3e020439387251aee041c38e8dd9173e2ec40f687df004601cc3ed461f8392072c0298059004607b45cc45b58012043414685f901a20f5c39b861f0b6917e65c581cb0216047c06b85f91ae61c7230fcb8b08d2116c3938e3b1aee1fe46ec8f4f17610a3606883d70e6e043400481cb01be3824130810b051a07943b28e3b0b6b02041fec05916e50a36704810b1716072c06f827507ae1cdc5cd8b9900b217cc04087251c76041c3fc87df1d2e3a2c146410d81a20f5c004807b1716072c012802d005600a42da8737023e043423480df04c209d45cc861f0fea0a363ed8283161504365cf8b4f0bc6368c13a821505c2093a068c00900f62e2c086828d01a20094016802b00520ff42348b7e87fb072c06f8275173e2d142f08e6b07ee12f422840d181a2047c1fe872715e50ff608f8b8b0a9a15242a1854b039635dc6ca83fd16fe376422d80df04c209d40f288271ad50ff608f807b171615342a485430a96072c2f084691cd60fdc06f84510976098413a81e51ad62ea402d85f10b8e3d1c04040d180160124022804701a22be422d80d307fa35dc5878bd5173e1ee608f8afe81a3011c022800b04c203441fe8d9503ca2dc21fecb190392071c39387b90102020c0898189170617c41fe84d11ad205fc591818b16492c660e581c700b6016402a8bb316660a7407f4af9808e011402481c701ba042c57c87270102021402d805900ae06245ea8b5317422ecc5b385c91ebe400c5e74af996be35dc2e4882716a62e847af84ad0f5a2f3c5f486e117c5209e02d80811c761fe4028428d9716072c5e0805b051a16d404087271c7635dc6ca87f90bf21c7406f90251c491c7622d84691bb22efa2fccb8b04c209d40f28b9a8b6b072c2da428d9716072c085828d004a00b406c8469177d0a360858b8b03960a3406c80d708b611a41308275177e37645cd87b50e3a0792146c049177e17c46748e8a821b043408f85f8821b00240e481c7021a07bc57c882717ce17b41468e9b0b921fcc3fc8d771c760f9c04080850942014c02b818916ce05f41878bcf032e395c5a9428d971607240e58bd507aa0124011828d00a63c82413cb8b0396016c04087271c7636543fc8479163201445ed882708d2079458ec26101bd2c662f8804917b6172477b4af997160094016802b104e11e4146c54d0a92150c2a581cb1ad60a345ea482783962f6c1468ba68fb7072c598828d165116d601285b4821b04342fcd01d178d16d6016802b177e2e6c146c46904ea037a086c10d00122e3402c8b8b0396392c401877b0ee217241308e3b0102009406f8469104d04365d9847917710026086800900060dc41b5807105421f6a004cb8b0c66000c086806f00e20024029809d0bf20a342da8af90506106404e800300a60024086807100de16d459b8b19161a2c7c2f88e970d0a041c58e87f11d552cde0018053013a009c0408725020e000c086807100a62e2474b8b72851b000c08680710012006400d807b1716170c2f085e3089a0a3412589ac8bf3181c2fc8be5162a2ecc5b38beb004e10c47f68e408bf32c7c0138b3708322edc5b585f917e92cde20f8f24963f2c645838b0d163e107c2fc4af9821a1f6e03d81c715f116d65f28b15004e10c4792410d801216d45f28b33162a10c4767810c8b6b)))) (q (q (ReplayFast.packedGroup 6 0x2265ec81c90396028c044802307ae0582044c36b03de3f544448b73164e0a1c5bb408786e215241b5854b038e01b4046806b00d2022c044829f09e629ac763809880a72e2c5ec8bf300a6102c5ec8025171615242a5806d00d6024c048806700d213cc06c809d1c120c542348277010d03661b58371053e071c47588b911ba23cc0ae809986de2d8a029c0250a92152c0298003013a01b403484f3013203645e28bc116c62f0c14684d9124103660128053000602741b5806b06e2019c14f80d9013201b42a4854b00d213cc0e388af051a0dbc477808f11c90dbe5b0828716490a3620b842d17c5036603685490a9601a427981c7120623ac48488e1011e141c45d409980a6000c03685490a96009403484f306d601ac1b88067053e02745c5867701b23fd404c824311d503660368ba48133000c036806706d601ac1b8829f013a3fd406c890312120fec04c42778396035c1308e0908b60a34115c5d704ed014e5c58bd900a504362eb803904550096086802500da10f45ec8b68836302a405581b3049100960048aeb004a2e0c23d8d05164d00965ec802503622e2c1b8836506d60dbc0e3806b00ce0a7c1fe84c917662ccc74e8287022e1db4236877f10660acc2f08e431bce39ac1308099097a084410a823f05e113260338b27036200941fe836b00d60dc4033829f038e105c08b846d944a022c6ab890287fb019c80d4025804a2e2218ac1cb04ea035a146c72d17a909de01c84c8845712b416a8eca8363002457581b1081600945c5844304ee00f4115805317ca2f045d98bd5024611cc599427780060234049889684572e2c01e805302461df20d8cb8b021a01ac001803d00a633ac0b0c77d170504360048aea804b18a401240d9813a0dc41b288f711d6090c13b40cb8072175c6ee40258c422e2c33b8009004a000c06580d900a600f457740cb90922344424837106d60a8400181c906ca072c5778ff5007a0f1c08682450196227444f8022821b07240e588891116008a06ccaef00060dc41b58123047a0a941164025971619dc004800b004a014c30f80d9174a2bc206cc37106d60a8457780671fea0d941b5808b078e1b8c0658a6880a7072c06b865b01b100965c5867706d6153400483710a860274575806700d60a7c0128b9708da3fd46fa890309062412012c0190016006c1b7854b1c863914115865280132e2c1b7854b001200940b0840b0362403c02981ef0c0a04341ea8e451f46194c25d822b8db21a32029cb8b001219dc0b081b1201e2e2c0b081b104560dc41b582a108162ddc004807b021a39ac72e8003013a014c146812900de0ff43b88e3b062a009c0148b0487fb392c20c8bb2862b10645a9901716cd0a360e38105116508ae20c8be6836305842058b77004a002403d8b8b06e215241b5854b07ae180c39b81b100060274029807700e60a7c33b8ff50252223c20088a3045613d4146842f17dd0a3603d812906d60dc414f809d06de1b6c18b890108fa2c9417e8b2e84573fd44518829105a071c470836b06de1394190890104561dac3b687710e7238ec18a828d04822b9c03e847d02b62c9218ac54d0a92150c2a58b1b1b362db4013858e851b17dc0658e76836305842058b8b1cd60f5c012873700122ddc03d837103920dac0e581b100e63d246ce8e7119e2008c150828903da0a3444441b19716002433b816108162e2c7358cf1084a11f4598416183622e0c38e8b77004a00245c583d70e6e39b43ed83151ad2042c1fe8b7f07ae1cdc0e581c9004607b40b0802d01021c9c3948d770efe3bfc585859905060f9422d80df04c20aca0b0c16117610c561eb80250e6e0c5402c805516550c561eb80250e6e2ddc0e581c90fb6008c0f6871d00122e2c73686770ef505860e58b990f660c540b047db8e3a00245c58e6d07ae009439b8b770396014c03b8073023e19dc7fa877b1b4609d412080df08b61f6c01680810e4e1c946bb810707ca166410e88a28fb72d945d88bdb179a17dc6fc477b823e1dec0e58ba717b600ac0b0808104c21c9c06f8d771e0d1dee0e5877b04c2037c22d87b31c961dc471d808108fa00b459847b397322ec4015900b1e091dee3bd8b9902c22ec238ecb77004a2e2c00485d90006027400d87b30e3a1cdc0398efb0fb619dc57e8a6d16051f6e0128b77000602743d9805300362e2c00485d900f60dc41b586030e6e01dc0398efb053e04a457a80810e4e1fd43ed8b0d160e2c0c10c8b108fb70dbc1b58317038e1f6c5d88b6116560f3422f80b51062239c7a089148fb71f7c3ed8b650fba2c923fac0030032006c04e8b8b048238a444747df979a2cbc3eec45f162d1f6e1b5836f06460bf410c83171662117c48a47b38006006c04e8b77004a2e2c004807b06e20dac3d9871d0e6e01cc14f8129120619dc7fa471d8006014c04e81b116ee002438e8b8a8f6737840018053013a06c45bb8009171610dc38ecb15004e020439281070cee014c5f38e4b1766187e03888b2836306c43d945fb846e368a2c7c0b51e8513261f28d731bb90c5622d8b1c804b00945bb43118bde065c71e8764804b009440781b1801219dc5c5410d884a10645ea40258016000c00481b11cc201643018047008a012401280110016004c5c585d91ce20434188811f01021c940838e4b0cee2d62188c0491ce2) (q (ReplayFast.packedGroup 6 0x2bde36381771cf22bdc5a24ba98d661bb25d2cba50fad2e9e02081ba974b3f5c1dc4ba387160ef23c2c39d0f0922ee1ca88ba974314bc3744b9f8c021b425cbc04f1ba52da60b1857106123e740e847898f121d525b2c27d04f2011c77546398d4e2e7c1c28b2716ca18e46158b9f164e1a9c1c28b650c7230f45b48b97068630b41db8a02973f042c5cf4b6996d21a5e1d08693870a1e6a2cec6970b3a1a4a5cfcb270c860372339c37904d919c633886728dfb0e14358855f0df918de1ce863696270e745894b9d8a6a114a5cdc3bd1a862bd25ccc47d0e052e5e5338a7c94b7057c0ad8a5a971b198c07182a291cb23943814b8b83e207bc1504b8982023f52594c53516512e1e35a87048a37125c28d84c78aba0fac2634b8396fe01d414f4b7f854a0a7c305822e96f70e147bf464d8762248231cce17138d181e05e8638879715841e5864d0c0d2dde3e784de96e70de41df428f9a821dd40e7828f02b2085c18b4b718eaa1d3c0d04b2f87522cba5b3cb671e7a0bb258ac577073a350440a8b148f170eac3c54b6785da179c17848dd857a23721aec35d14492a465488b6715510d763ac835c96db15cc6a44b6b849209440358d868e7b1cf40904b69964e1a9c1c2810b13b2271c15686f90ac2037450a80c318552d962b08b6496cf0abc1568a9896cb195c37e42038292080a0bec06f02f92d8e2c081e296c314d431486ee96bf1174416417b8b0205ec0f147198e32020a5acc62b0d052d5e1d18d3c96732ce418d4b558cd61c225a9c4930b7b15c42de4b4f82e63eaa303c53b01c2160c30383da96331acc0ac8b18969b196433d4b47893a1ae434e8af8968b149c27b4b41857a0c5a59fc1df00de078259ec28919c12cee6e78e1304f92ce6307807104592c5e2b8839d0e5a058c58b481d85b60dca14ac39b0cca15cc14a881d0e092cde035822e966b0944124806b1c1d1d2e3c6874a96671b0429d4b318a023572148c7750f1a0a4437f8306852b199414a4b2f8d8e05ec18d4b2d82b60c2257ac5771b950a5607482948e1f160c1d8870e86b3160c070853b03be078433186b302b2038c1ac46458ca22bd2321c3850a71166e322859b0c851926324845696571aac0a582f2965318a42284b278cb211b2592c6a9040a0bca591c65b04f50c56070866706290f6e1ed81568407080c1794b1f81c60a3a58ec5731f052396472882091e71e8c6a088f296370e3c4794b198efa2c5e69f81d0962b1df47b681d0962318ac33d4b0382960afc5814b0f83e62bc23c2cd8b0f0a2c4a586c53d1f4928962bb8a2495e718a45794b0b82da3ada583c6a905e52c0e0b38f9495d703f4581492183c202e4490427f87061954104827e930f160c6a7470f8e1e01c476848f78a761b0447b437186da0d8c1b88aea928b261c0b18944960b0db41b182ee960703ec0114afd83be35840c14ad192ea2b440ae8a4695f30b04346480d8052065c4064af585de0bc4025821095e714d43754af1857e008a577c6a90dcd0a4e6e4839905252b763378adc94cf0ac45334aeb9ace31cc1b94ae7871e0e2c5234a91855e0ac45484add8c521a02536c11b1855289607281d29243077c0f0806f020524266a183b8920701241fb48f78b060ec429d81df03c21afc0378eae91e7039c2ba81d28ce719cc2e148e58e460ef246ec3a906e523463ad85109177058c2b881d0899b052c26648b38b861b1411483188d8b1aec36285c28cdb19ec334c6690cda170a457c0351e71086602c82189147016480f48a1883a408244fc0391c8d225e2f88ef6911f08dc77e4473884611ca445c0591bf1152e2b2854a82c301e40b040538baa014a1e2c381078922262b98fca909300a480b48338aee3e12418c0631ce50c2e0188cfc838b00dc754413982720c2a0e1c05f1cb504d60e18134816f071405b4801831a20023bec5770ef91cb61cb872c8a0f14bc283446d870a11b2416c0391e0920a60328f5a904f0e046c248178852398a256c0370959203e3048f2c8f4306943d047f580d238623f5c04d1d911f7e03b881684ef178c13b40918bca024239bc3d70e6d1eee02787ba8fbb090c7b247db888a3b123d9c04f1c411df61ce87008ef7052c35882f08e73088470d472d8ade3dda0c2c57b03091c761bc82b1077118de2bb8d41102a074418087008c3f1c442b4858c8bbf19bc07045bd9b7607422c7c57102ba07422a6c58d1b661c022a5c4fd1ab915261d38f6a8a77160c1d8870a8a2311542ab853a8a0f14f42a284e58d563e7a264c16f07520c5a236c6a70ded119e1c083a30789118e15082a501723e3a1fec66107950dbe1d7866f0e110dae35e8e68862b0ec42c180e10e1619ac734428d876237b213bc04704ea08520e5c46308ce153a0e4c5df205105863088d810b0208c40ef40d98056172c406409d808a37fc79b409980b23a5a049cd771b2a18da048c04d0a2102262228404810f01ac11e87ea80a70b540ff40259d4e0872004c2fd043d000e0048aeb00a6000c0338cea80072e2c0128087000601b40448be308f62cd2044cb8b004a021c001806d171610542168b3317ca19dc23e8be68007102c5ec80030b7a39ac6c6808917c610845ea4089881a10545eb408780a62f6401281c90396021c0448b270122008c1eb8b5481232ddc593836b03de3f54450828716e5) (ReplayFast.packedGroup 6 0x3bc1494dfd8cb23eca6fcc66f054933361be8ccc91a315d40e0849311a233f26fac3b11f993616353838505e13036606841f0856346266ac2211f761b64126433d867a02c2666c3a30f35330e2b48d8487b30f641ea8fbe9957090c1094411882210841eb8cab082a1042655c3d51985224665983b719551046448862b082133161d68fcc88230f546628ccd08223352666c3d7199922462ca84891121127e24f841d086610a46904df3881e106c60b4ccf884e306a663c3ad03c131fe23c8ce08ffb0f5c1ea87fd1986105c66347fd881a108c66741eb87ae0f54665840d19a507a60f481eb0e291a561d886928bc717442f145ef806e175c2f783e88b53171c13486170fe61ff440286410b521a520d6c06b0359301e02a8115086202025dbc057176d03c602d802b01e12ede01581910105136e5db8c0689b31ac46a4409788be025a230c5cf08c1135e26b8c7f09b6334226bc4d909ae32026f6c47b18b136762e88d9c911717f420c811f11151cde02787371fc51676702859c9bd737647464d6f8be6047c6b741b3836602b26d7c0691b5d378614480988e373b346f24461806611820cac1950e35377e02d8029032e020a6ecc04b1e19375e3fe863e9bab0bac13b4d6f8c323a546b7468987ae1a226e9c027023602026e8c5f31d55118623083e49b9f139c7b44dbb8d8613c22e6c5cd095211741f14db387021be26cec2671bb9366e00a84589b33017c14380249b0b1c447d445ff8bfe182c12540258be60092093c03f024d35861c2855b1efd34f61d88d3c8fa70e94385479782b6372c1938b708f2b00b42e783e68bc7099c2f145a58e3613642d285150d2a20143e944cf80d200fc267432d85fa0cb43ca8797020e16823cbc7970f2a20140838d609b07169434a4d7f9ba2397a03ecddf00f935ce01580809adf01640404d6b8bfa37f26b4c6db1981358634a85a51dd935762548d6e9aaf056c1ca875097930aec5e44d49857a0cc47c84bf98aa623545fc8d1d8cae296a688c3810a71302e1d78708976f302c215841f1a21228601588a08cbf0e1c32f4341866e2eda101c34104052c761cd8b1c80a700d4029480f80ee203a3b4c0650ed133de0378cf6971700e470844639716118a53ac15914e933be0378cee90230f344084d1b81363f6a68bca1309fa2842552c397154933ae2b48ceb0b19303e2738c0e9a2714d4293840696570d14595416b828a05aa52ec5690ad6159452e4d058bca0fda5d2c0e5174933f61c7858e981f01dc203490388d2240a606cc0d0822303a605cd130826345a604cd1b082634725a5c49f182a2d2c60e4c079816301c2088c0899e316bc2034ceb9f2e1f92639c36706be0bba13cc1ed04f12ff629a8450817b02f41b942bf89360afa5fcc55511a523760e388dc97cf01241fa449f893e349c2098d2c84f307c413c4b4b8822306224fc41f0856347a0b5c49f02d52bc657889bd055e26da578c2b1055a273a248c491169623ba536cd9707de36dc2f282f291d323a448d4a699a862dca513c5550aa628422a6c5690a99047608e8a2688d715842354a6183da2982069c0d300450afe15f8e7482d70afc0b54a638f8a12ba530c1ef048d28d62f083ee9207178448148f180da010405547518ad61d440e848e381862662004c06100111246248848d11e1237e46f88e2823b047408f8bf8944f29b45fe48e9920a0aac47d48e191c223a2476cd6715e20dca471ca29146a0ab447148e994d223b453148e194c223a246fc8e1144e0abc46f48e185560ac44704ba587323ff25a5c48f14fd23b615688ec91d715ac1c78fc891d323a44754a6185620abc5304955855e0ac44aa44df8aca137a474c2ab11d12c9600b800b02a90f2e1d883ca95a3027c0964a5b8abe2d2a113c2bb17c905ce0b98227063925164a28ad08ebf0e545f345ef9ae617ba188c02d0621178e041875f1bb9152619c82211d7215220bec5e30429007600e817c928b296c4a2432186862c9207fc38b1749007600e801701fd05fe0f98021003205fc1904bf7803e040232fc65f17eb1a8c37b43cb838e359c1e54bf385762da61ca8b6897e30d340de4bef8382267a5dbc169176d1eae3d5872c970f0e5c5c34a25873628925f6c3a70f090b661bb82d897d70ddc1bc8a9297d31ae436186528d1318343444be78eaa1e445964be584a60dec38a4b2d85760c9c5964be38b5e178c5b545c18b76170258cc3a704420e742bb873916320c621fec38707f92f861c38f2292130c944844b89803e00645c44ba5864a2e925efc34d0c56093a5eec01f003203fa5e3c6bf178d2f6e193830897b319645b286f697370e745cd4bd7858a0c62472c39111c92f561cb8b870d6a057c7054b878ade2e1a13ec0bd04f92f460a08a1a979f07b40f78248979b149c36386ec9797157c7be4bc982be2eb25e3c51d1c912f161d18bc386fe0f1a5e0c6570de92efe19c83188cbb158432e4bb384922ecc1274ba18d4a2e8232ec65d177b1a8c37a4bbb86c20c6a5dac6a517692d2e35286f496932d245a5871482f70ea40bd4bb98a920db439c4bb785861ce25dac52f0ddd181e1c5871c85370a6c3034bb380823f0a5d8c4fb03412ebe0fa8b350dcd2eb61cb86b51c161cb259ccfcf02de2ce42644bab8bba084a58ac2c50d371a6c70347859a82205458a836d0f09))) (q (ReplayFast.packedGroup 6 0x4040bb807b01b61a3c154811d03da0e7c1d583a9074e31cc45388a910fe0d7444c889505621cf45124101855209a416581770552042c0f78011003207cc00f80a90992040415481f303de036c0bb810b0022006405484c9043607c40f783a7053d086e0f6810b17ba086c07480e710f9086e62982d1189d05de1548a6104d1036e154826903de07b406d862b0499036e436811d05521c1439c810b06be16fc0f780110032007c054887b02ee0c740dc8e790da63534203821b0a72036a10dcc29185a30cc6188c25186a30bc21387e282ef21b40858011003202a40c482f9023a0aa439c83a9074e0d7c2df81f303da068c0bb82ed080e218c10d8c2d184630c461382cf1afd218e0858bdd03de07b46528c9518a2218c632487b83de004436a8ddb063921b615482cb04d1218e167835c8e731c140f782a903e60c6413486d3179d1c1608e810b0022007c06b8c3886bb21fc072889885530ce4134c885023a07c40f9826916120aa4446839f07020dca154c11d04d209ae1588c2a84d3042c10dc011003e035a08ec11d018607b4154826883fb19bc150411d910a0ce408e810b03fa224c10d83a910f62f740728c52843707bc08e8ca503da326444281f305f20c6418b821b0eba365408387f31cbe32d4747840b0c5a3d3c65c421b806237740f285d519721b4c65e41fd83da047464c81ef194a22140f982f905060e9c39c831904361dac6ca81fd04d632ea10dce5f043632d42f9811b1d1e32e421f8bfe84d707bc0f88bcf0cee0a8208ec11d108909a61348c9f04ca32b2134c26b04d2325a154c65710c5047615480c1023a042c00880190152029c19182cb8c5a2f3a154c0c3064607bc43182a905962d04166c35f0a710b2e41f81f303da0e1417681a314c10aa619181ef03e6132441d810b03da213c733835d02b2068c0bb886d0ae239a418c86b305960aa43608876855320ec0e081ef03e21bc41ce81d10ea61d6440f87050cc62f944258bf705510b2e16682cb18c539a61ae815906f620ec0e0810b07120eac1d381d110ee2f7442587530de203941298715059a312a1aec37b10760c8c08581ef03e607b418b8e1b07562f74425887701ca094c62782cb06b9399e41f832314c12fde00c8bf697b70aec5ed4e638d7a1adc3578a5a97e70c945f945418c8e1504386853d0a8e1bec1b1863a8a830d7c1b486fb0a8218ea6a2c6b11a8939861528cef053d239e24288e6982737cc6094e5b899a365c595464984ba192272cc3ad01f2076a72bc2ab07753926282858c8d9b15946c646c98d9a1b242764e478e221e12685c7111a1539161fd84e08ffb1ff43d14e418afe1c1a6b3c63d1f652dc61c78b7103a1342e1c8854c84e71094185427184e209cc1b942e58056047c20c82e48d17180434584ec990f0c0417e8d0a85ff322c17f8c868d8f1be429e85430e16359c1b544b58d8e05dc5a241cb8886178472284b5039538f6016842500b240325f0c0b9008a004a2ddc4291e3116e62dc8333057a16ec2d788b28c9f0e1c5f0865f0df6193c27641858d82061202fc05f1c951a7e34f81c881a301540684e35831634fa201c0730805380674e8df71ec137ee319860909d936d662c811518051c265e58a5b06c20d7c6da87090cd61aba6c6c5530b19351e20c8f5c8027004c6a34b0f80262c3a476c01311d92c2e0098b0a97d3004c5f44671802619c2575c01315d50dc60098370862b004c18a44638026118a1b5c01306d533be00990288393004c0e4464b8026192a459c013116519a600986688cdb004c33646c580261b12357c0130d5d194e00986528d43004c35040cd802603325afc01319dd1fee0098e008d5b004c6fd45c380261ab20abc01302ad13b600985c28047004c01144eb884a2d7a260c5f300b2172c01584c11d4613ac04183271dd23d12275c5cb0ff513062f985cb1d4d11666c684030b7213b427581cb07e628d40068459098138ce2bf86bf0e0d374e0368eb49b07171c6c18eaa9b7f012c6f74d73823e3c9a655c041195534fe015805701052e8e09b81a3007e024a5cdc32517452a361948b9a8f6301ac11e81ae86170c2c3d88dd2951701646b94a8997ca1e920d9c2390365254e2f887b681e310640784887821e034e1328886819f004c06780d2824f049c0a6494f929e254c54585051511254e28585011519253e4a7895309fa254200dc00f1c65004e009801a98032c7469f8dc890eb0cc4773486185622dca42dc0f91f9d004e7d3801290870e1c32c8dbe8ffb205458e478586ee0cac1de44118cca33aa1ecc3ad1ee90f5e39183a71fd60c8c3c243d591d638ac1458cea83d71604663401b87b221d2009c84310b62184208840b03d61ff437183d70036004c1ea862b015a2244212840d1801384e2bd870690c3384c4304e298b0636f2421c597108504e609c837286bb0704378839d06b938861d287089c33105c2188c129c2f1f345984e1387b2389c43a4e11874635ea433c09f17bd0f661ec88668457099c1154cc781f2331a705c0f91da5382619c8fba9bf30ebc6fc4dc19b820ef2702c0a10259380e1d882a69777350445d479b82821e5a19acbbb06690df61be83a50f35219e2428866899b1aac29784cc9a2b0f7c68a4c11870e196437b4c0d870e3e2a1ecc56107b130266068c09182137fe155829384a6) (q (ReplayFast.packedGroup 6 0x2a60038cae80c310e428f8402800f001c668859b180602a4664808919b2045c62c83ed19c20a24030810b0246034c61d4061815233242cd8c03000e334408b8c5907da33840448cd9008610e403681f5042e06c4030842d19ad045e2cd8c03000e33440548cc90112336421c82871d3a221c08b876d18761dfc73582b30c07099c66e40a98c0631642cd8c03000e33440548ce11e92102c21f809719b23a7c61d40a98c0631642cd8c03000e33442fb8743012e30ec01e812319f2336421f80a88e87001c668859b180601b420584231b263362301c59b1806001c668806d08e639f466c459b8b363324212860319b2166c66485d7023e224c71e81a999c211740d446038b3633242eb802b085635ba2cdc02b00b2001c668859b19b2172c2f986031c963a746708c591e92102c6b7460380561dac0838d9511363cac6ce840b0bfb30ec7358cdc8b3700ac02c800719a210dc2cd85fd18b20a1c06887270e4a36540838d9d043a33742cc8e6b1de230ea2fec00719a23d244498ce08b37001c66884370bb6180c02c859b18b23d24670811f085e392c66b87710fd6303c71d8c6f109232022cdc59b085e335a2cdc00719a210dc301802b181e320410c82458dc632fa0e1c6e319ad001e2cd80070832300a003c59b000e103466440c98dba338a003c59b0816227c2fe806500861f6c2ed83f508b61284452810b082a335c7218e5d19c631bc01a80530eba1d8408387350efe070c7518c590246019c61d82650192001c3a18189015a091465f8329056d229644f85db0b36102c02183f50942105466b8ddb1c62390c72e8c81197e338c6378035026606343a1459b914a166c60148a799ba19dc67048a58056227c23c811f19c22a2c3938d950809227e66c85cb113e2294601802b1add22962cd889f882e336244dc5cb1ca922560838ef31d3a31622cdc5fd08f631642cd8cd90b96225c41587f11de630ea2cdc47b18b2019c2cd8c3b007a3bcc091875d0f5e2e2c66484451cd633ec66e82450ba236741338cbf006a07ec63782d11a9a338a2cdc47919c2025c1328cc90fb6116c44a87610ffe19dc2cd8cdc912b00c4202cd9d035319dc66e40a9880a22540348ddb015602a466b8245034606a465f489599a222541228e3119ae226627b84d7150522566408217197e0c743ec82fd0ed6244c6bb8487105906a676c8c6e80c301b40fa8217011210e466c80ab0152172c4018249035201846404893823e2a2c6fb868a911b17b40f7811f086211e478d861919a2015c3fc8c811c762f840428c6f0332387c2738cd680bf08d413a8caf194e38e402f8c5886233274640430b86160c4461d8be118dd22160cc819318de2f8464048838abe1a9452d86510c8e1be437283610c42381c27642e385c63baa002c02d026200140498727010521fe25e8902885300b42148e84801f003c005818290fb0f2411f8dea88df2e5c23747099cc61a94384487b874e0db41628e6090db147c6a245cd883a37ca210c4210b9921a602c8f5890c70c9c5e4485d8bda3552264c6c109911a2e02c8e4a83e707cc345483b807e36ba3d8c4470f6113661c284d8835b08e40d6437186d20dc22eec5dd19550d661c9835885230e5c1484837967e2bf23bdc3a711651cf610b8a7481ff0ddc07f45d98bb22f8a39dc39b16d9139629784e48e730d143bd4705872a2cb2369c33b17991b262bf86c90e1518b63168555135d18b62a98d1d136117be1c788608b7f2fb44d245b7874a0a9a2bdcb2b0f7613322a1cdc10b19035e0f981ef01ad07c61c381f087d3035459143af82fe22c200fc01f1fd50e86589828b1b1500661a18018863300c45768ddc85b30de442242cb871e242445d4279864a0aec16c41f18cb209e20bfc1ef03e205fa134c391071a229210dc8ab072622720fec33b15ed05fe1d781fc81af05fc19d8318804315ec7db401f8f46350440a83a080230b2c008801f0042035c0f68ca31962086c61e402183de004401081ed003e042c2a1814d194632a46588c71108a09a401a826504ce128461e8cdf01be11a422d8ccb0bae38f42f783e9180a33043d782450246041c66d8e9d18b5150e1a18176899307bc0f983ab177d109e132889e880f0aac1dc43a196262e346c543898ac22f0214fc1ef03e20eb414f435d8ad21c0a18bc50b1b1909a641b826910d10bb67c082ec85ff0c5c1ae82ff19110d761818c871a110c5e6878c871915075633280ef03a90bb617683a1073e0e941d18389108a21dc427883b10a6212c15d81c10de22f943a98f8d15ea20da176c1f103e60e041b985431ace000a14fc0f9053d0b2e1a68176855b1ad45b442a987160e3444d428f8d6a2f6a10fc38f0722220a00cc5950a6620dc2ca85330a521484298821f10ba16dc00883f50042054c00c82698282213a00cc0190b7e101c635840d18d909362b8815d16e1087e2ca852910d1086e132884482ef18ac5e741218e2a2ba208ec57f178d040665b858b1981036e08581ef002200640f981ed003e0be408e82690552036c34781770202086c18b812105e6035c0d18c27185202a420585d50c5a30d430e821f0fe60004681412184d20aa4080821b03e607bc08e817700f6225409084c90216004400c82cb01510486090810b1711048643f81f311320d741298399055a0484147873a8437) (ReplayFast.packedGroup 6 0x171c0298cd10be2186401a8ca10bd200a40308de70942110c02a8c5900ce013c63787f30fe21d0403e8213015a02ac75882c90312048c6408c3b026600bc0a1407d820e012466c802900c2390c67185c7006a32842218d9708b617a46f384a100a633442f8804f00aa31646378b91047e08d465f8ca705a6002444a8e5f190230ec17c81ab0b52060466e81d9039501860298cd1005200d465085e9009e015462c804919b2335c20d806100fa3ca405d823f046a32fc65387e30c3a320404387f0817733646688cd7083617c463780bb1902135c418818f0f7a1fe47558ce3079206e44a840bb842608440338b910176341c1c181ed0dd61a7416e8cf30cb619a459d80bd8206075c05e40bb99ae02842ca894e80fb012466c802900c2014c6688cd7083617c402a8c59006a32842f4804f094201f411f83c90426338c16485c70b3a185203ec4a119b2335c20d85f1197e065430e8c810fe201f4043c0a3046a029467b8ca680c300d46508f1d1b2e157403086a5099501f66d4821280c300d46508f1d0942014c668804919b2335c20d805518b200a403385e9009e12dc67185c70dd608fc7708213015a320416481890b49014e0148035194217a402a8c590092336463783ed087213e46708d9700a6335c2168ebd19ae1284268849710fa32fc0cd8d911b55014e2f48dd30c22329c27c84390bd6019c0278061080602b426884e7047e32043b78cbe8053012466c8c6f180600a402984311806329c02c8cd9023e3c92029c0351942015462c804919b231bc0298ce119da08cc65f8197086235ca029c04919b2014c71d87f91e75014e0248cd9006a32846378431023e11e4424808519a232040cb8f1f197d00d602a8c59009233646378035000e172c653807d1806034c66e85e1010e1fcc6ca8f2b00a630ec67189030d3e223467040879806336405d808719a102ee0038ca719b207d430880bb021e184403881ef19da3d5414e863304a20c346c086c90ce9034e6018007194e336401a81f51b3a1d946ca8e3b0fe6021c668861101761edc71a85ed190233846768b6f1ea902ee20582f6810f107c4a9407d800e329c66c807d1b2a1fcc04380f119a1021e0388eda80fb3cac0f28d9d1876098466e84691c71015605d8055180610e403e40558176102c0438ca1000e329c0248cd918de00d402a811301a23d4c06987271c7630ec66e8d950ff2240c0298ce30d3e043e74c8ce08177021c6508007194e31bc01a80bb19ba36746ca87f30092336406280f18b96225a069c04919b2021c6508c6f006a36743b28e3b000e329c068884915fe10cc6408cd10fbe335a05dc0871942001c653804919b231bc01a80bb0516338430582830b9617847358c3b021e02d4795826506321d9422d8e3b07e6002c021822d1b0e300c1288849061e320205dc007194e221c61d80bb018b362466840bb8be2172c7358cdd19fe3672043c0e30092336463780bb0052300c06285e9009e2e4404340bb8bd2013c5c880bb1806034c043c23500d61cdc0438d5881a702ec60180e300923364062cca7050e3a7408387f100fa012466c8ca70be617a40278b9109f2374c03684390c12365c67082a3018a034c30b885d0b8e337422c8ce281a732fc653804919b231bc640831d031a0bf4400896119c6390c0dc40c580da08fc7708211042623c415f87fb05be3e2205dc04919b231bc05b8197031632fc64080bb194e3a743b88e3b180d02ee18782331e3e01d4117808799a2182c04340b7816e102c6b940b79c02329c6c4807c809331bc0248c59195e02dc66884370112300c01481131e16329c0038ca1009e367c78e8077094232040c581330432212465f872704821d047528baa816f01246f6408788fe338203ec47b19a10126637804900de019c03980711902300c6688ca7195e00a40628cd711160912024cc6f009232846cf8cd100fa335c2208f1d0976338c6578087048609046018cbf01a60b4c6a3872b0f320cbc67340878092328403e8cd7195e11040278a530dc6339c0568cbf0162300c06983b7129501f66cf8cd1195e0124650807d18062e4478a8ca718de0664014805909f62e3c5c980c51bd2107464084d109aa134c0418725020e1a2c670805901061c940838e5f05f220a41418e8703b2075c33b8285079e079c02780e308ea021c12081bf030633dc098812f0e32030405d80b7106e15443ce4087820e20a41418edd17560e0c0438cf5124209f2043c383025e03cc13788ec80fb13ec0278243088a02b42ee8f1d068a1aac374404998de02a46538caf006a176c07881b119ae11040438c03023e070c11d8cbf01a60b3c14484bb07de0fd422d8049187609940fc87610eca1cd471d807c851331bc65f82cf180607d467182f3115e22f402d81b51c6e33420e1c0871806181411786dd0dc60be46718cbf01a6369a0d8cc6f0152329c0788caf0362070c601823d008602aa0e1c4fb00f6047c217819911de22fc11d81be836331bc6578035038503c6657803501e2335c0d881c38816111421b8c0319a2066402d84790bc6229a0d8c0f119ae32bc0d88c03047a02246768c7f19a106c6085803500f610bc0cc812f010a39ac3938cdd1b2a3672078c10b195e11040438c03025e39ac7858cdd19a2174413380f0822f070c65f40d3833a065c66b8e5d18dd))))) (q (q (q (ReplayFast.packedGroup 6 0x8f41168b37194232fc05684cf10ea12d4168841509ae2ae2018ccaf004e00a40158cd91cba335c0048c03088a00c426784d709ee32040038ca10d0e1cf465f4031805633640048c0304860152015c02b1942002460180310886335c205802719a217c401480350fe2378c64e847b190231640548ca703de2f84657882b187500d60158ca10b9600c420580271c4a3342015c0310012300c014802b19c613141758f31014a0542015c0310816009c66885f10012300c2218cd70056320464e87bd0ff23aaa015c0091806009c6688b9100d200ac65382351e6a182c63f402b8012300c0188029026e068c0158ce30b8e01a420580270ed23342015c4c50ecd009e0048c03011210e40188cd88013002466c80351902009c66880771b3d009e014800919b200ac6508687197e2e4402680351902223c65381371cba335c0ce81ed083a014c62c806f17c2004c61d80b3017e009c7a88de90e4e1c942688733020e397c17c818703b2130c794845b0236031a029c02b1942002466c8b910052013401a8c81111e329c72e8cd7083a1a1c65f819d195e2c040898f570ee100d6014800919b2397466b802b19421a1c65f819d00f605640de803519a213dc26b8781194e08dc4a840358052002466c8e5d00563284343807b02b206f466b8cbf033a176c02684371b3e3c2c6a683f5002e329c67184a1065a0b240a6402b801233640158cd11e160122015c0290012336472e8cd7083a016c01580351902064c04187270e4a36546f18c9d0bea33842028cae806b02a465381ef0052002466c8e5d19ae00d422d802b00f6013409b8db100ea32fc01188a101661c9c3998ded03de2f846578c3b17f63c4201ac0490052002466c8e5d19ae01347898cd10122338c01a8cbf0bb60fcc1fb84a1081608ec6d88c8109ee135c0c98d3f150e1cac6c784850a2500d62ea802b11420b4478740098012329c01a8cd100c2328402980711bd901860048ca7006a33443dc8cae801300c403e83eb00c21c9408380990506002403d8029009a02dc65082e10f6632bc7d08e9d02aa2c947568c58816f018471d87f90be600c420587b680fb018471d87f90062102c01480911ba2338a030c055001200c4205802905c232bc4348c3b00c20fac0a881891eb901860f6802900120b8413b8cdd0b8a00c42058caf1b32316479484bd19ae22146b94009995e00c42058cbf0c2601ec0148009187601f4653824f0be613044348ca11c763cc4030407d804e00c4205803519a2016c7a98ca100a601c403a8c591902064405b40098062102c014800900fa00d603c80348013184c03d8cbf194e093c2608ca103da3cc467185c7001236646408be118b101f66688cbf01a6014c03a8c81032201f405d8cd681a7334423c8ce10c2601ec128808799da37b2029ccaf006a334402d85f10062102c01485e900a632fc0438c3b004e04647a6808119ba38ec3fc8eab19c6024432d8ae4810f334403d80310c26021c640819108a202ee2f88031081600a443f8cdd0fda351a043c029009a01f466b84bd034e053a03ec07b0062184c27d845080c31fe47558ce280a708cc6ec4035995e00c401a843519ae18442058d7303de00a4026819d032632fc64081370f420c3c01182311b0e2bac7e84035806210d466b8611081600a401a8cbf195e35cc0c98c810f420c3c40782311eaa078201ac031086a335c205819d1ae632ba018c029009a353467185c7006a014c0188c0300c232840158f031b2a1fcc03e8fa319ba217467084311c4a334403c8eb280fb01846508035005235346718031180600ac7818d950fe61d8c40482d1094212f46c1843319ad01860148d4d006a0c8c3098f1d097a1baa018c053005201340358031194217a478e82350426052c056403180c2335c02980350052353467185c700fa00a46a68ce305a23c0c0fd8031187639ac3018cae80fb36543f987e1018901860148d4d19c600d42e3804d097a36dc78e8fa3195e116c6508cdd04ce0b440fd87611b2a1ffc3f98fe90c81014e653802900a612f478e805581523282029c0350646184c0148d4d0dd500d60148d4d19c6171c65f8053194207b478e8035094212f411f823319ae32bc6018ca7086601647a288030fe21fdc3fc8ce1020e363c71d8e9d10d2316461d8f4917c2221426b851480a732fc0148d4d19c6171c026805300aa02a46538239195e300c0158061097a36dc7d1845b19ba367413387611b2a1ffc3f986410b461862030c0530472300c0158caf00aa00a466b80611902015c0c98f530bc617f2030c1370f42069403a830f0306160403084b91b1213c2030c04d029d015602980490472300c20f80c480a702a46538053180600a4026806100aa12f46db865d07e90156014804d19ae01546408d750f423ccc03a830f0b5e36941fa8581097236ea030c18901b20cec73d8cd080ab10cc0c9894c80a700a40d680498152329a01ac5e91bb100a60148cae805f362465340298092336402a8c59006a3284014805319a200bc268806119ae021c03e8ca7015733b463f407d883601f2043c41b046a329c03ecec31ad5018601784d100a6334402a8c590052019c01a8ca10bd2013c0248cd90886390c6f3851f19c602b42e38235194e105c44b8e4d1ad500be0298cd10092336420b804919b200a40308e4319c6) (q (ReplayFast.packedGroup 6 0x17c40048cc91132133c1408c6e8053001466c8009199200f401f8041187631bc65084ab084d009e0178013995e004c668800519b217cc0048cc90b92225c3f89023112a30ea009c0a9194232bc0028cd90be60024664802b18b2004c013802880570024664800508e63362009c0a91942004c66e8caf000a33642f98009199217247a48ce110063a6c00087f11ada041c22d805f0053408c61d40138152328402081ed000a33642f980091992172430c87f30fe235dc08384611876004c6688027047e32bc65f8e9d0a323164640812317c2376c63787ad19ad009e0028cd9001233244788123195e11cc62c4013801233240028cd90be6172430c87f31aee118461d87f1112a32ba002c005194e01540098c030bba2c9c3ee4013802632fc0048cc9000a329c013802918de066402c8429009900a60098cbf000a329c3438054804f045c009c005194e01640048cc9005a2e3c5c980291942009c009876b0ee235dc71d87bd1146020c66b8189032e06446378c81026e38dc25f8cd119c635ac2e9856d07ca399422a8557094e385a013c009084a3322009c005194e01640048cc9005a004c3d787b51bc61cbc45180830102335c0c48191021600d46408e3719a235ac2688cf6802700a46508005194e01640048cc9005a004c6688027190238dc66b881719c600c42cc85cf043a00ac66e4031801233241f281c508ba117c6378cdd1baa30ea013c005194e0024664802d1dda16842fb81a907c9004e0148ca1000a329c02c8009199200b45c887d91052397c640828305f2004c3df872f1146009c041808119ae31bc0c4810b009604dc25f8ce30ba63994250815305b60b9c018803598b2044c657403180de02f400e4013800a329c72f82fb10521f640148ca11ad6004c66e867719c21a2c65740138ada01640048cc9005a079c5c78b930b9e1e541f284930aae1154009879f0e4e1c8445184e2805700146538677167a32ba009c4550ada32040f6800919920f345c78b9309260f842ab879f0e42138c0e28c6f0056012c38b80b301da004c62c402b892a04d42884029809200160048cc9000a08f4601842500123324002823d180600b411d8cbf195e08dc65080290e4e1ca46bb8d950efe367466e867719ce33841db8005195e08dc650800919923d9c61d802b18de08f46018053006a0a2c15a4029805631bc0048cc9000a08f4601802d047632fc6578237194207bc0688bb718b232045f08028805700246648005047a300c11d8cbf046e328402984250bf1009e2098dde800b00c40138c03001233240028c6f172210940298045197e17e4650806100e233b46f78ce10056011c23c812f19a222e421d81be80c3009c0298045180600140048cc9084a00c409688ef117214d40df40539806047c6574045804e300c6d88c8100ae0024664842500620014637803700fe1c9c6bb84ad009900c60138c03000a31bc0cb818b197e36c4640402797223b7c6508027006232bc62c8c3b02220024664845f016a175c1328318806301ac6768ce108f2014a013c00919922e4476f8ca10bae01ac7fb8605166e0e9c17c800518de00f40138ced0532048c2318d011d82029c668840b088e05a466b8c8100c60112013cc59007a01ac018802700a739f46684027990201740048cc917223b7c65085d70c0a2cdc17c806b000a31bc1fc840d008a335c22381b3004e02b2022c4d71021009e5c88edf1942001463781b9004e0322018c03d001233245c88edf1942181459b806b000a31bc6d88cbf1ec633442068045035600c2022c03d00123324056844700633b6466b402780123324206810c800b18140f7800917220014268802718061ec40358b37007e204c66b8ff7074e135c09b81a310761fd4189802316be078412d85450a7a0dcc09382e9029d009e0048cc9172201ec0168425004e320402b803119421a1c6df8f31197e01c467181911b6a174c03f87271aee0f9422e845f19ba17ec61d4031804e32040228031197d01160048cc900ae10945db82730e4e30ec6bb8d9509d6337433b8ce108fa00d60048cc9005a175c6ee8261084a0f9422d804518b202e406f4027800a13443028075004e36046684027972201d46df8ca11b6232fc09b800919921094016807b03de0fe402d8273061630ec62c8db5008a009c040844b0e4e069c0494005800a00d460181ad087e33440558dec809b1b7c6714035800a1a1c65080318012332421280391b6232043718ce70dbe335c2c58ce303263572013c11501c60024664842500f600d2002c0091992009c6018005006236d42128035825a23ba018c005005733b46708479018900160138c03197e07bc0048cc91722102c0158cd1087601e473d8cd71b7e0be40ce8ca1006232bc04b811f187616ec5f080450e4a32040de874500ae00140b2403180123324601819d1b6a16ec3958d8f19ce162c28b402b804e300c02d8b911bda01c46768dbf195e338465085f505c9009e0f7806b007e3fdc01384cf026e20ec21f802301ea37b4668402780d63fdc3028b37074e2e4476f8ca1007e07bc0048cc906360b0c0118027081610fc668847b18b202e46578029812e30ea013c7b119ae002466480c507f2103c27b8a8280132e44014804d0012300c0138cd10056336472e844519ae35346718031194e181476f81ad00d6) (ReplayFast.packedGroup 6 0x70464d406780da21ac03380b2814f15941e983cf09be021c39083551f69019e033815d107a057c42a83a900da21ac053856509a2035a05dc3d307a2163405d87e506a60d4439f40d782b2394c0ed88790de21c4405e83cd07a60f3c1e88c9b16fa2e045c284350805034e1bb832b01770f4c1e8854306aa0d5c64d4067814e01b405d83cf07a6159427087210fd221ac7d8885900ce21e430f80bd8aaa34744324067907a019c29d40bb817621ac059cfb110b1029e054887280db02a443980a7090a01b425084d1017901b62a9856f0de2128426885ad079a0f4c2d3859f0b560f3c1e880d7010e02cc3e184b1095e05040c6818b19361bfc3488807100a1ffc3f9863f01a601b4205861501b210d421c84371839036606c8c190882306a06cc443088a34b2036c0a9079e14dc0368d2f1832010c7d1406d80da308460f8e7f00163e8a036c06d19e213e2069c0a9079a0f3c06985371a52347c60a806d1cfd034e1e685a70b3e0f3c205861501a6347c60a843f1a4d034e1e683cf01a634643718d2081a710f421d8c16817b02a41e683cf170a2e0405e8b7c81a31c441de40a790f202a44398553014e20f41e683d3079e14ec35984df0f961f14258814110a20e141e580cf890a219205ec4350a6d029e05483d307a207042b8815d014e1f44390875b03a20d5c3cf855310e502a606780d10aae02a405e40cf819e389c42f40cf817a156c74180cf0906344445a40cf8ab6033c37885930afa158c2ca84fb1f4e20f441c81c101a502f605e885881af0f4c1e886f10ade1cfa069c15d0165021e1e983cf010d03467e3886a819f3e4c43740cd8de215bc05940cb9b1611f458940b387a60f3c05940c982c622ec6dc84e0818f1a6402340c58ab2195c32e85930a8e2c345f3846a817f0d7c5e540bd817a165205ac6f107a60f4405a4087810e3cba05ec0bd005620f205ec4fb0a66148441c886f017715c40538db919f902e60af80fe816f0af459740b5963a15cc39840b3810e1f2c27040ab90ca131c43540a99a222192053c3d3079e0574270409d80ae078a04cc3910de2094c1bc8120803f0e9c11082a1003e0db41918b18812f350440a83a0812709540238b1116c902261008b34810f0f441e9871e81070e9c7dc40818c52114a03fc5c7101901f632c867e80f334341818c9280ef03e4151407593c224d40a08a0880230044441407180221c22037c0111bf501ae008864e80d300442dc40678022398a031c011019d0186008868880bf0044585405b80222fa202cc0110ce1015e0088aea80ab004418a405380220f6a028c01106d50136008864a809300443bd4047802219a2022c0110cd9010600886c4807f004435740398022194a01bc0110d4100d600880cc806700442e140318022055a017c01109d9008e0088022805b25c44ac82ab12c10096332829280330e6c6a54011907e165c016883f0032215c43881f105b22114008871110ee05dc012817f06460d0c429884b109e0aec155825316ea00ba008c1f1002100be5bc8120803300640bb402d907e07c4176802d005e00c41c5839102fe22b2018c2ed005e22ac1cb83ae805f0aa410d402d85da036c264802d0722087c134829f106900b641788b1073a0e6c440829f113900ae2be8028804b0eac01240298ab6164a013c6a50a35009636786c11666035a009c3770595002634086330d05001e3158005849e01041244001800a33640048cc9084632bc0038ca70002300c0048cc9005a00943fc8e3b01a231640388013000a1134229811f0c22020402b8d8109ce3202012c0050c3a3362003c00118060024664802d000a33642e48d6e8003000466e8caf004e329c0038ca10082001466c85f30012332481184731876316409182751c3900060028cd9004e329c2f98caf001233242e486191b321fcc62c8d7700ce118461d8123017232140008e6f0049009e6578013000a33640048cc9172201ac01385eb0be2334421e8cd7005200ac66e845d0456328411a8d590bce338c76b84208057001466c8013004e17c4668843d19ae17b46708009199218743f98d77159a30ec0158ca1007237946718699039100ae11a8da2804f009c00980091992001466c85c91ada116c22e902319ba30ec015843d19a211ec62c8cf91c7209d4650402b801233240028cd9004e172430c9023187635b43f98d7707ce12846ca845b19ae1c6c0e28ce318de00c465080cb03fe0984164809c804f00246648033007230ec65082351b46337422e80091992001466c85c9006630ec01c8ca1046a368c66e86190fe635dc01b8c6f1e62338c00983e30952375c66b8631087a33840438cd08027009c65787f91c761fc4083802b19a200246648013180600b40028cd901a231647a482f719c218446f08ca6805700246648013180600b40028cd900b601443fc8e3b19d20202013c0091992001466c85c91c4a186c668800519b217cc01740138056004c653806b006a06bc6378caf004e33440028cd90012332402887f31aee12b467186e1197e3d2c6734035995e009c6688013194e08d4650800519b2002466480510fe635dc6ca882d1e56032c22d8c3b04c238e46f6402b800a33640138cd10be2004c65380091992335c01582350472328465f8ed900a231bc3f987f11746378c188402b99ae001466c802719a2))) (q (ReplayFast.packedGroup 6 0x1c44244897d15c2380c08e86cf014e293c56f8acb0f362ada021c4850066078c244856712fa2ab40218a4f1b9230046a08ae10fca047418b8ade80872ab41c685670b02380c5708b1d020e207c4108a9b0f8e1c8c18b878515be2adc53f84970a3a02dc1a1862b011100ce0f180430e22121424580a3142e122c71980330cc606cc4748905052623ea051c4850462239c0198a588087121411881e30916148c314809b043e010c11580a3045e08644b240a3928228dc0c18a55045a2962021c5230c52087c04d81a9006718a4291857f0d7e1c1c37286ed0d9e019c33381ff00660d3c02180a307fe35c479481f0846312140f18e03046208ce3888a16846324dc701822b0a46026c314821f045f289c2b3822f06560ddc2a1850b142108be55d8aa1157e08b6285841084570e341c88aae844712142448ad4843f1a9c5a3846d0dca1b0c01f421d8e2224f210dc32b06ee239210ccc011305084e2aa855312fd08361c682ab16e5082e4e6818f139508261bc8e568403121448d41ff968e1aa401741fd97860da41bf859717b107ee3658bd683f314f47274089840202241248d7d09e107c612585ff1b0d07be04386e6809b1ae402641ed837e0244227404d8d861b5c02640438892010c22841e58dda0794377404380863412026c04d0ded079e78484f083cb179c04341e3890a27f20edc485142d070e033806b005d00ce01981c283b3157c43641d78d52189437741d187160e3448041cb84b200ba08ac34302290716306860108a1070e28e86bf0dca18a408e41b389160ff40d8c48511a50206242890e80a70204029411d8a3a125c2bf86bf023a39046ad84f0835f154c4ff417589ea13c40ba8eb2835b07f431586d28353054463885b511a906961c887e50fde18dc39180d0816f0ccc05b41a3890a23020cec53f1dc9066e1048b0504fd06661c88e46832f1acc39d419587220e6c5524193841609ea04ec3ad013906463598d0a831f0ddc5cd418d8652150a0c5c32b0a16150a0c1c5530aaa29520bfc4970aba13920bbc3690b2e2d920a1c9890a162b8a062c143018a05da0bcc221066e2f5a062cd1d1c4e03120bbc8d7090e284a0a1c143143d024e1c386591822197c34c809282d31c4451041578cde15047db853d06de1af435b814d007e2ef20aac65f00a1054e32b85610cba1bd434c80470c9200bc310867881c30e2429d80e10d0a19ac333865d005d05360288c0a8287122c46b413786ee279a09ac141034104ce1998ee68263155450941278446023c5ef41238d6603fa090c9091b91047e70686ec823718ac3734027804e1c5a08cc38f071a28e208bc2430d0504563158da882271af4709411180721a0a003c62b1ac2088419c82491766001c0be87d4821f0aac012410d8ebe372a083c39106f22c741558d3a8207011c15240d3871e0aac5348dc880e7183403940cf841a2c1a066c38707fa0fbc51a85e50ded032633186e90dda19fc34c80bd8c4200fa039cd81081201cc14640bb962a00ba05ac6c10f1615140558e2d1b5a19ac333803f177a00ba055c2c51da902a62938b4708da1a9c1a2803f0d861ba2053cb7b08da0e14353853f0a7a194432386c700a20d9c34687070cd600fa04dca5b0a3a00443288647010f1b0c35c802e810318d437d406b8cce1502013c0a9004e21ca02dc09b0682023c0114027890a2194244885f00d6122c41280a1004e13ec040886f10820d3431486ed00b6371a040c02709f613f443583eb010101b635987d280af015c0f0406b9072009c282886f0a16143c42f848510d6125c01384fb0d4a02aa033c66b1c65009e03380a910e621bc013806b10b21c4443c82a706be14e4067406b9a222194054848510e5009e0548873017a009c0358858804f02a443980270ad201b441e86f100ce21bc1e983d11a16326c05d8323010e20e4069832910a202dc42a40878b0205c46a78b5b06022152035c0a910e635ec1d1839f107a21546ab8f8d1071009e033886f10f2009c2db8858804f21e4035883d00ce21bc2bf8fb7109a02a4439806710de03bc47584850912154c432802710bd01ae033886f076202a44398567090a1224432885f1f9a20e40358317004f009c435406b80ce21bc1d880a910e6159c1e783d10fca1f0404386630902038c035828c810f15fc386406b8a7613a42778d3080cf019c0358859010e119c41e408780d6216408180a910e6159403381c1014e21e437880cd010e0d2c0ac81630d6621541cf8334814f01ac42c83a5078a019a035c103015221cc2b280a70192215403688791b5a1b04331866b0cde38b4426806b1bfe211a036c6f10e2201b2053c103015221cc41e80b510f2043405381070f51043641e80b510f202a443981030ef2041e3e3861e816b02a443980670762160c05a88251ca63b4c59f816701b60254242886501e3018c09740b58152122c43940a7907a040c054887300ce21e437887110722029c07886b310aa05bc19d83a9063a3c0410b885106ee02d441283bf055e2104704884c816b20f442a816f1f9e3964071884d0cca02d41ad8296820702a443980bd8aa602f443540f18ade0f4c1e786b516ee1cb206dc0f701b503b67e780b301b703cc01140c987a60f3c06440d985620e3c4798b7281af0eb402b81da80cf019c41c40b381ee05e2036c3d307a2) (q (ReplayFast.packedGroup 6 0x1c195828103ce026c511899f050e287a0f3c2bb06562fbc0a88bd103ce2d0c5118263050b1d4c57a899e84c70dec3c382630e290a060f689f684ff191c328803f010e08ba0b9cbef02e609fc5f7809b128a06045ae89f70502276213fc1e7055627620b9c17312ce0aac5bc427b82a22f44634425195ea1e2413c4247874e296c5e586470ca221ec1b180410d3639820f6c1c91365079e0a88bd118cd067619f83810d261a9c0f34197813e354a0b9c97512ce0a044b6410f8656357c12a40b993d2287c05c89f68147008432c8dc709062832010c0070146043c0b9815713ee288c4f486f1068a1a9c2368b7b015237345b085511b42287c50d8a0d0ade124c1ef802108aa0fec7bc8bd30f9905ce08780a302e60c944fb4173800e0b244d98127013e3eb4315834d17be1ecc11281730dde39442f3803f008905ce29a8d1302e500c6035836f1f6e14f4018417b9446177c4cf410f8146001c4d980f5813e18ac7f040a393b2001c08780a3138e0aac4f48385068a1a9c5e58b61141a29b44d9809f0c562f7c6be84da8147271c08780070146094c1558a2302f6065c4fb82bb064a03d4148819c832f094c1558377071a27dc4cf832501ea082402c87a3143e1dd458f81dc82f7288c0e0809913ed0586079809f028a06d2087c0070146043c4e382ab04a6058451189e9133e0af4198816f1f9e0ea418d80e3032d058616480a30556094c511899f016605bc7e780e30e761acc19d831d090605840e48a0d1fee0284579853503d9043e05189c7021e288a0bcc33b14b605ec5d0417398122832051c9d9138e02d405180a713d103d610b88671365028e4fb8325055603d412580a3133d03d613f89f6810709446e440199a9e3f3c2b1801880b30e443d5402386761b040b9809f0a9208841a0824702f2020c07a8059004509a604f8124828b05140a48022830b0cdc5dc413f924e058c498413d8776028e3d187750f1a028a089c56d1f79009609f813c800f001c2cb8928800f24ec7cd893b004a24dc499892b000e044c15888b68227044c003c007126500861348400800f008471f855b0af2249c6b08e3f12720a140c283b7000e09ea0c2c9391ac224bc0c2828785760ab2142cb17030b24c4003c00712510086010893c822703741328c2a805b19ac0894025927600ac49d8185124e24b46b0802512de25a40878956804b24cc2ad85791ac200940e4827b055600b44ae895b0d6a2fca012c02505562522012c949004a24f20c2cd610ab606142bc892d126609ec155892a85030e3419282bb1512092a04cc2ab064a0aec04c427f9b920c94128427d8556004a13dc92f1262249c009893884d3100c134426f9696127c60942698c1236241514265916e030c495419d8f46092a091c18d026212140198a1313fa1594053815700e2055405a89e313a606744e089f113320aac0af81230a7508f63128343040a2cd20c6ce81026104e61378139070a0634098848504d215945bd8bcb0a761544359823d0fca1f244f88265142104e60c68131090a00cc13781390a761acc50989e313e227f40af818f1fae1f5a137c18d006606042428a13190608ce0af815d1489063605a8131890a00cc13782330262289c50b8dcd0e22278c43189f1031a1224503423384de1214119826f090a00cc5098a170a0a08f41c88d0b0fde1ad439189f10f0a278c13bcb27023509d64e9820d138109be13784851c2227f2139c25b004509be242826f04e63e04524427384de09a4282848502ba2c9c6e6811b1f022b5c562849315b60e5435a85bc84df12144cc803314ba12144fe8fb11ede0672134c03304cf1214509426582be2cc212ac32b06ee0ee2128cd4304970de41c6840682732f1409c424582be1ad4598424384a612ca0e4c62b06721a0434180090ca20104373869903922eca08dc3850d4e11b419982bd0ca2191c32280410235063652d852b0319079e0f3846c826b1d2c09a424186d22f6211fc663010508f62b28e4882ab01ac6068c110a7a197c0aa86990e0e19ac01742078bbe23da02cc20700b104e62c183b1167e394c76981c7070238a4413829b027108ee4f38141143108e6519820d147908de3968b1d1399086640a8f7300210636008817b8ca2191c0204033890a24dc01984850916234a06fc7a31a822c6a019c485006605ec7e08233090a037c4fe417b8066121406f82191f82024c04d823701f205ec4fe8235142e28444f885690722142c0c64237813600cc0498fc1090a037c4fe82351332285c508856b151a0c5c4f887e507ae1fba11ac37913810676508850b033908c627784e70dc904d61938134845f127476a422d8e22233a115c39110c1089e1bc898c81bf3e1c019403d825604b401e80de806700cc2428597135d06764f1879b13e105de246848f11f101361c08c110cb22c9c6e3817718221a646fe853d0a7e197c593838107820f0c5ec804d0dc20964278819d0c1200ba10fc39b0de2089a10cc09b144d0806061898c83ff09dc33e41e786ce19120cecdfd169a14fc29e81e7033907c62458200809b0e1c02640d1872203420c1c2e7103905e61d38178823b0d346bc40b789fa1b32021c3970085024e593809281571aec0554069874e01a2051c3b106b1022619c8cd48087057c147401981c60062019c4850066078c02185890b16) (ReplayFast.packedGroup 6 0xde1d681c71be200dc17841ed8b6616bc368413f89fa25fa066c1ed128502e67c080b903de03340f780b903ae04ac03581f51b9a029c1c68b27023604fc0f641f5825607bc05c81d700d607d46e6894283eb02dc3f78723041a2c9c49f41ef817224ca09fc55309fa04fc3a841ed92e62c5c4c241d7890a190c0eb8a1283bb048c4c041d78c8602a401941d19802285a0ddc6290a6a02845fe86ed081206ea0dbca2f0a1228aa0d5cb1d047106761138dc2831b154c4cd412b939601ce0398f8d025505fe2cb819c82c33ec44ea41478a5e052c1a2817f1a6e396a09ac9d1014218a45fe8d7d10ce269208acb2b0a5e13343dd811510ce027c7068fde82572c9c039806b131e04ac05389cf0e22276a095c0a90236029c4eb811193b62c5c4e640e18aa62752067cd11031901ce4e58f8100e602e44b180cd8e2204aa039c1b7125901ae066806b00e6033c7c68a9e819f33344e7407380d6033c2c180e10d2a02c44af812300e614ea070c0cf00d603340708962819f01ac0678ccd12be344409840cf80d6033454f81d112c501ce6de866b1b8a1b6c088406b819a01ac70889de800b0924002817c80d701ac0b080cf00d6058409a806b02c234f4066806b02c237d41a280550c4a1aa40eb8aef16c201cc72981a703560c8417988e10f76051a0b0c06b019a0df40708055166614ec11e894a81c30384091414789b629e2035c0cd03ba07b45ab816113da01ac5008a05068a19945c3881b0e42051c35389ff16c23de44fd41ed83ba03346668345119e1a9c3218dcd16c227f44ff8b2713f629b44de80dd15e20f7c0618c4283cf298c3e541dd999a033449981d18c8604c20dbc6430271036e28284fd1309033606d80cd1395036e06680db00a20682078ce531da603cc02f809502ce0ec42c18b3f01e1036e06d80cd034312144f140db819a036c06689eb020e0ff44dc40cd819a190c0cdc48513a5057e091892c819f0ec42c180ce828f05dc1c1815e82770afc0a3813b1d1905861d482bd1f9e0cc40b78b3901660582066c0a70199033e7698e53167e03cc0a2805f00aa0d1406740cd819a2c9c0cd838503421c446e68539142e2874353834516c229b450783df112106860cd81a10c86272450b82ab0d4e0d140bb8b61143a29b468a8a0e8343190c0cfc1070211066e0cd8711070a14e4091812a8337066c32181391279066e08d86430d4e04e4019846d125624c449c863d06f20aac129872d00b2206449483230ee618ac5d7826c82ef0d142668b2b0a5e354404f87ba80d7149c0354109890a2702035c06b029201ac0b88095036d03360d980cd0916042447f811b014e02a45fc81d1120224346e680c50d6a1c4448384fd0a99042624580cd11960d143538bf9118e046c053864301522d841bc88db1b9a0314388838d076a0424155817711d105ee2a88b7a82e7272439689ba82bf0d1429786ab0e72352437486ef05822e7a09ac583068a0154354864d033504262b283bf1b861e8c27e881512461cb448b40cd819a0424388812b040e25ba095c0a71279042645b892f164e255465840db8e2227aa066c48b0246190c68e80cd0e2206a2066c12300a227aa05cc6430245028e3fe8208811b035432d846f07d1022e5ff8cb9196610ac793404d801a2bea010c02107fa0132027c38701aa19846b28d6307d23e241b6836904ae3b8c027808b05c62e5c051812f02563c74046810881170e1c7c4825701aa19846b2812f0256022c084407780ee1f3c5c340a3870e1ac437e82ef0c7a000c138404d80422c9c05c8f87004202e41da80a303123ec47b78151178a05540268181128a03345e8823b15462acc52081d515810336130810b18be318438988230f060ada05cca0313d2028c0c48021070e0cac32c88430dee371c0a88bd1019a285450d8a0d0a1a0f7c63c86e118e9028e01083fd00420e1c00380a3067a0d1c12083c68147280c0518a1480d707740b580da804301ac32189c700d63e0401040778ade0912010c077004202e409a806b16f614f423686510c8e18f41c28bcb0d4e280c50d8cc702be287c5a38087007e188437383431365057e4ec82ab04a60ca41cb856f0d6a057c59887cb0fa21dcc3c98673061207d44d982b91c2904d650a8077004201ac378846d0ca2191c1c28bcb0d4e280c4cf8a1b11a226cc50f83430c5607ba05cc06b023627da010c06b000e0cf40108a0280ef01ac0538a22806300c430782a280d701dc32b8b59136501462b086570dea1a6429c835f0cba01ac0288b55005d01de03b8f8d140601dc0c480218042285203dc3a7013e0cdc1108fe1003e07ec313804680ef271c4f480771c220a047408d11000e288c03d83811ef6276203dcbef043e0a1203bc9c713d2280c0b981ed12760cac03b809b00e22f2c1b189f70576287c51186b517aa02e433182ab07b2276203bc1ed02e624ec4fb82bb07162f440a8832b039a0dec50d81e713b203e41d6817b0de2092c1a7862b026a287c5b1815904f601dc3c3826304f22c84347823108f62d4203bc74d0f1e06840cf8309060a13ec286807b0d66085c50686e500ee371c22886a30d3201ba13dc2bb07160cac1dc810f01fe1e9c34786b30e9e2ec437241358086057c280813484970cac13d41e786f6094c155824b16921e920b9ca0303da2b9c0b9815702a6)))) (q (q (ReplayFast.packedGroup 6 0x9202ccfb113d9012600c852f076a0de40248025139a0aac35280110d66330c410872300d20eec1918b6080a700dc00c852f00da0a0c01289f8806f006401b805900a601cc7d8807f152d01ce2b48073072e0064297818f04321e8a029c0370032014c7d88a0100ff02fc7e64053806e01640398019064a0124051852f038e014c4eb4073801e01ac0f589e680b3006401b852f038e2884029c5811f9a05c424b84f31c5e157c1af80530a9d00de00c8073050601ac03f80890e5a206c3c886b505760e4c7d889bd06ee016419280370071022603f872d10321bc4039828300d60aec1c98b9517c901fe00c8073050601ac2978fb1140a0c940088d69176a01e61a689b480e701b402480730032003c396881b0f221ad429784a102c2273c3eb815914b6269468d817d1f5901ce024806a804b0cec012406d8092276a034c489020e2b0a029c60d00a5018e68e8018806f0c1c10b88668033018c00c8e03006d006624580370762160c00c88d7016e1f943e48069119e077c0ac806c80d3006446b80b70fde1c8c03485df006f00dc031c0190916235201bc063006e00640398467014a2812039c467119d01a6463820d1191018e01b80190916012e46d88c7020e232201bc019198a03142a98cc50ace00641d6808f0b1a1fbc39187e5102a00dc025846700b7122c467404b8032012c24588c68097003c00c807f06ee05bc2b3858d0fde1c8c02583911a16034443086b306463eec462404b9f9e03ec0b789b50682016c19b80d7036a06f40258088806f003c0b98037078a281439689ec806f01fc0c788cd045627e200cc0191c1603c404a4025875201ca00cc019006e275450e89c3020e009201bc019001e331472c885b02b2279450e89f314320aec5d68325004b27fc1a389b080333e34012804900320094024806b013a076c03c8509026a067c0f14025809200940348a0113ae288408389c4804b01242a984fd092602dc3f287e70fde20543e28723006e353c059816f0cae151c29e854503f211c41ee806309620b0c012403789a200dc11b8a05041a276a024c0f9009204b2052c9bd1112273a04ac987012a121423389fc812b1214035837713a627044f882ab064a04f202cc32500b100660ed81090336094c332848500320aac4fe407980f212144f840798212065404a85670f462054380835d0cca1acc4eb8171168a149c6be8078813b003c0d081db046e20843918109012b12141bd89d313fa27c415583250775023e27e80c480ff122c465407382de065c0de8b39012a0b0c076406d80da152a034c2cd1f9900e615589a2806f05cc4e2400f82f600e4164800f068a00dc0eb806b0d4e01a428184fd1b9a2d845284069859201a403f8039006e075c2b2806b00e61634045c7ef0e4608344ca407f814e01fc01c82c9006e075c0358073001e01a4514808b022a28ba045c0b70fca1fbc40a8723035501fe164803700e600e4035806914520e3446f800f068a075c2b286a701162d840db819c80d33e34007403982f605fc164803700e60e64007834503ae13446e680a700d2046c359814f09fa2d4c04e816313d900de007807f0af62cac102852f0d560d140a58037028e049c08e81b91cb604ec7468187093200e2045c1d909b2157c0a583450a5e13942bd849b1aa206e4047818680ff00dc007807f031a266c04584fd01522672045c037001e0b5c4ca8345014e01a40c889a080ff0e14007808b068a1a9c054811b0c86029c03486f7144e1acc0f6864700fe02762b5858d1a161f945108bbb13f1022e00782d70152046c0538a0103c227b203fc4fb0dde18ac0f98644806319bc0188c0a80d30e1435386f90a7e1bdc3738af90179015e2b483910339011e10088e3145900de00781c7075a00dc72c816d00920d140bb804700ae06fc0a2825b03063eb202bc00f075a39640b68fcd068a01241048d8102ce03e413480630216062429a81a707e218ac103808b180a31c46698cdb00fe3392023c00f006e01241a28e5902da059c42d83ad01f2011c0df814903e9011e007803700920d1472c885b075a03e40d38b8306c6011a024ce5902da059c42d80f9075a025404f81f4808f2e0c0f78124806f177c0078385008e0af40b78331169e237470d825b0452051401b4047801e0d1435380470c8601a410180570092122c2428489123d01a6353800f068a2d842484057875a2c0c2838056809314d4052862f1ae21bac0f683f6808f0d142c081710a4e05ac04e8149174e0bca007cb27059202e40ab800f0c86048c16480b90d2e0874499400f9b9a0b2405c81570c86048c1098033001e0b2405c8697008e251c4bd898901b60e3c3a88163023625da023c00f0c86048c1098047023600cc0668938808f190c019800f14ba16343f2881502460b2405c80fd124e2c5c1ce87510efa05643598133126100e602382bd066601a4024803906e2115a06dc0db0285033627e80cc83f727e47e089f483c32c5c502414f943a2c5c4f940fd806624e2007c2c90172024c6e6864300660b2405c81e101fa03ec1d683850d4e046c37c846d0a7a19440ef800f029e2c3c6c281fb05e9088616486970171078616480b9075a078429e8b7a84232d2c137849f0b9a333a104c2250c46093a103c6a90d3a0dc402383d883f70d0c10841f584e62dfa0f7c36d16cd) (q (ReplayFast.packedGroup 6 0x1acc1ee81e709bd01660a089fe80330064028802700d10066053815702aa014405a8059003212140cd89e313e209f44e04019844600641a6808480b3014402c805580aa19443128682810b121453d407f890a009c4bc407d8cae2d644d5407b80a201b2039c0d50cb60fa40468117025d01b602e803100d3121449b406387fa0042030c387164e196403e8c110cbe2d6434185c116ca18840e5401996c2028400c80910375017e0ca8aab07262b2201ac0551da6394c07b80f30caa059c02f803503250176008865916b2004432c83870dee1a6432f8b27003e096401786210d05016e01981dc80af062406740538426001a025c6b9045d01260958aa2808f0b2405c403b831204c2018c1890271009e0c48122803f0e1c5ec40119f1a004200cc6291739004600f81e3003e00440288a048023006400f89950022038c5898759103e2c740a989ce8047027c5f8401f8022038c00c800f0062008c013856b071e074c6a087590f46207c00f88c7091e2702013c0dd004e230a011c0310022038c00780470ad60e3c0e98d410f46008c13a848d00760122011c56b01c60e3c0e98d410f46012c242800f13c6063c4d7802313e1012e2b5838f03a61d6440f8d410f46003c242823513c6285c7f5818f1066362c19189af13e21acc11f4047803200c402c401f86f217bc462820d1fd6232c4648325119a007c7d788da8063004401880510ad6038c1c781d31a821e8c0a9803b139230044db403b801e083402e401f9b16198c00f403780da3f12013c98d008e09aa008c0190022009c01280370361009e028801100b600640088027118e263401bc0e718b5009e008802701b2004402585610cae14e432e86f506be0d8c34c8102804f0064012c48b11850046008803b03c500460128071003200ec0128587004e02842af852d0022296c04d8b29038a2f2c32886470b0a36041b28d9b00c1009e029803b004a026c0bc8267004e044424281d0804f0064013803680a700940298df904ba19bc2978fb70a8a14f40a686251fb219ea029ce05004a00ec2af852f0022296c3528247013607b45e5835f06c6398424c8f70806f00640078991006e015a01dcd1d004900de4cb850301362672013c5551331009601289ff004e1424012800f13f618a40508b9d0f663eb44d54027804a078c01280270ad606bc2c687e51a82054c044402780322652012c02500fe003c0138a27006e270c01d8509009326fc0508629173a1ecc7d689a28077003c4dc8377071e15ac3a885431c5616340ac83250fca1fbc4dd89a31a821c8c0c2806300a626da01bc027006e1214508403781a600dc007803b1a821e8c3f2818f016e01740138379009207ec07a8faf136900ee01b8379004e003c01d87a30fca063c03181db0092017610581c913490126513856b0b1a121468b89af00f627c201dc027033615ac1c781d3006e009c513803b0b1a01240ed84851f82345a024c815173100ee40a8d3902b20de41c7856b001e1fbc3918feb16e6063c1918063009206144fc87010c562ea201bc027001e0682013c00f004e26e401b87a3031e26ec0e489a2806f35040a98dc9136d009e0138553006e1e8c106815313a900de6a081530075009e0458027006e1e8c106818f13aa26c407a89f2806f0e3c2b58d41102a074c01b803b9b92275201bc48908fa28246c58add1439009e1bc838f0ad6003c0138d410eb21e8c3f2881f1fd6163402883230a1201cc38180370e01009e0458379071e15ac0e0810b0312003c69c81d31b92017407580690b1a02dc284847d08ee023c3d1818f00a201cc3788703103207a438f8495094a128c0b287470e92009c39581f7010a00ec0608129013e02844d6408f902a362c0a9805113b501ce507808f136901a60458379071e15ac00787e50fde014440a87231fd62dcc0c783230092027c034812900e61c0a045c56b001e279404a8d41011502562a9800f0fca163428489a713c2023e04f8fad0f6635c2045cdc902a604aa03fc0310032016624289988063014401840378d660322018c019131a26840838153131d00960128059144e13ec00c89950ad616343f28d410112009402c89fd144e00644ca8031140a13ec2b5858d0fca1bc40e089ff08aa044c2938a00804b016451384fb001e00942b5858d0fca1fbc6a08723006e018e0188dc9016a082a01bc037144e13ec03f403789f6289c2b5858d0fde1c8c01b800f13720834047403789f600da012c0590032009404a899b1332022c05b848d00c5022e4c6808b0062263a04aca2709f6015a047c12b006337e41b18030811337244e7405980a20162031c99d0a4a265a02cc4fb003201640d78a4d0b1a1f946a08815140a032c4ca405989f60164031807f0aa628744e180890f46063c10689f30c5a03d407040899a822054065407f871e15ac1bb800f1c5616342a187e506460c94024809f025201a467580738cc601b67d6862b03fd01a60e489f880c700640c6805786ee00644c689a10ad20e4402b854305560c944c5898f01ea264a02cc4fb0032009401bc38f0ad6003c4f289b913d6154c6c68379034a0f542a180370fc9014e04b89c8809326d401c85bf135100de095832317da2772012c00f13210066245801900c606c200cc02500e20062012c03700a6006429780251376012402c402590b6) (ReplayFast.packedGroup 6 0x4343cb86b309f61b94025868f01ca094404b4039872a03142c787550f22015c021805c806b00e407280348093056c0c481cd00e2029c0ab8037020a05440c08c4d18ba002c024408f811e0734050800f01220cac05180df04aa1c7415780270126025205ec0bf090602f205fc0bf0846105c64640bd817a08cc5674075830201d45218c5c818701540618058819f033c20b840d1a55033e69284231a69033669984231a45032e06180268193373c18f80b88183006c18f40b98172108c70c40bf9922103464740bd8466056c52b40b9817210942068c1a8173305c20c8d20808f028c02383990109018628080b8804f0184013802b1319009e03080271f4e24aa05cc32b02820932013c0610b2a02e401389c481733e4c0304027816e26f4030815d19fa1d5439085291c4e270c01389be816f165c4d14049810e03bc024400b80162f42059c00b151d001e00580068153002c4a240a580162fba051c00b15cd02860058918813f002c485409d801628ea04bc00b123902560058aa68123002c559408f80162b1a046c00b15a5022e005899e8113002c523408780162902042c00b1495020e0058a928103002c55e407f8016244203ec00b156901ee005893a80f3002c47e407380162a52036c00b146101ae0058a9c80d3002c54c4067801629ba031c00b14ed018600589c680bf002c501405d8016288a02dc00b141901660058a1480af002c4f4405580162362029c00b1365013e00588f48097002c4ec404780162aa201dc00b14bd00e60058924806b002c5584033801600c435a8a228063002c4fb40278ada124c27f8e448043002c01040258016299a008c0110047002c548401f80162faa009c00b14f90046005891d11fa0aac485400f8c72002e007800b02a601b2007c00f00ae008a007c01f0046003c0358011004a066400585690f521f1c18b801313a9009600f89ce8047008c496801f804a015c01280110ad2003c035800b004e007c03e803a804b003c70880250046004400f800b020e018449540259266008e005805c802300940088189001e01ac1648151003e008c0a08a1c804b0044009c01f1a3a00ea008c01f0022004c49e4023801631c2009c00b00c50046005806c801f003c4c7801100163474036401180460044007800b00ba011c0c6839b0ad226444cd8013004a2652013c6650435008e007800b00ba249a008c023001f009c008800f001601b468e80e1073a04ac2b589d50026015c4e74027801e002c02e892c80230044007c00b1802002c007805d008e01b400f893d13d63444502804f0656020c4e4401386ee004a012c057124d003e00780248047007c4d04011803e276a007c00b004600440078d1d0062037461e8265126d008e421800e8027002c0c5400f8916004c00583fd001e00440d44013801600c400988b702be123c011805a8027002c0094023801600c4029848f027e2e9200fc00b00f5004e0d980108017122c0058023003d002e24580a70026002c028808080473e047408d110076004c7c68023091e25aa011c01300160202009c48b0026007c00980230076002c7c681a28047004c688801f801608b446d40139d02004c005805103e1004e02a848b001600dc0ab8155016a0144062801f0026121447440138026239a00fc485122900666eb87f28017002c00c8f8d1a2200ca00cc01f001600647c68d11007624e200fc051003e002c2db8019004d007e7c6800b8016054c00f8711006a019c0198527004626d200fc00b0032054c00f800b0096149c4d5802390ce0d347d6862b044a39440f2803f0b62011200fc0330071002e00f871100ce002c019803500fd007e0058067003e00cc00c81d700e607244d5401f939e00640eb89df001600d402f801903ae019c0198073013614e432b838906ea2d6434789b50de229c415d81af126627fc4de8059064e142c121400b806a008c388801903ae019c0058073035a149c00f88671f5a18ac04f8d7d1652365c108848515c1007e00c81d700ce002c2938c110cb2303432f801f0d32371c29f853d00d1002e01a80230e22019c0d6801903ae149c00589b480d3096401780870c4205d433d400b90ce0d347d6862b0dda1bbc707800b1f85008e03385271356219c1a6862b023e008a033c019006a05a4025c019140100d60ab8019006a014401b8027804e24e201cc48515b100d600c81d7006a00dc4f340358032075c01a8155016a00dc5008137023226744eb89c513ea0aac090403780ce0a9c1b3835f009609fc5fa81c2806b00647018035166614ec729870f0d6605644338a0113ae27d401c80fe803300647c6822100323e346888e111ede009c01b8f8702aa24f4493893103aa24b201bc0191f0e00647c68f6f1a22009c49483490c562d6434080050c162dac00285d9042a002c6c34019806e1a9c321802700321c444fe8933068a2d8424189fa803300dc3538643004e006449e8a17068a2d842468a0e806f00dc388801900d23474013893d00d200dc00c81790a5e1c444fc871113d60c9403c810080d300dc388801900d224f403f802680d3006401b871100d201fe32b8b59136901a650e8553142e1234507807900d100de01b807d00fd00de00c80611356219c0e48ad11eaa00da030c09300c101a624984fd0c52028429a8b6117fa1bb45ce868f07f2))) (q (q (ReplayFast.packedGroup 5 0x191c02086590cae008419d86e70d32007402a80dd004a01bc6778011188a31246238c3f1882019420b880a800b000c0078f6f0cb2195c13b80210015000e2ca80030cee1b743ea40038a623e4c75d8019001214a4298800307121f5451a85331f2602e401580c1001214cc298852900060e243ea8a35005635847cd820f08ca191c3288151000e3e4c002823b017e057405e8041019e137406682d5090628fa002c00518fa103463d4005882e0012004cf930a623aec294800307121f5451a85331ac205440038f9b0056072403a8181017900162118c768007000c7c985310d321a8c37086d50a5214cc7cd8d6100121a0c3568657146a001400c802b00360c7417f848314e5000e7c985310d321a8c75d86e10daa007429485331f36358433180090d0600bc356863d0cae1bcc51a8005005a000c003801f017202bc015801b063a00340568015002e097c163837301620eca006c00d009a00f200dc01b0191007e5418a6b15022a145328077055627bc7b78a788017037402a8025000e054461180390016010a009c35f06c201545df80131855007635180c68033016c7e3801d132e3e9c49a805b0ab615e45058d6113c2282400c806113f50076015805a8033016c6b08151126a156c2bc8f6f1c2201d2007c01d00f6014c01a801f001e344429c835f1f9a0e241a6862b003201441fe86431766042c0628023042e00cc02e82950095003e00f800f0033195c315865d07121a64022400f803e0ff401a810b003e34440078657020a00c462b8047014a116c011834d0c5601446298c55004e15d40e987570eee012c00c8e2300d201cc192808280331714318801910b900c607380e90139009e044806d007602140438099013900960858036803f00d42438058803b008402a8027003a003c01280570062017c010801f0016347401c401f85760e2c007801f0042043c3478389007100960078057001e062442181510049009e00e802700be0abc049804a804f017c1588026808701f41588082804b002c6334013804a004a01cc0dd185600de06580c300d5007600e8e11011500d60108054803b007401080350aee07047c38f810062372c3a981fd006e01e404f821f00fd00de6888037090e020201bc1fd009615dc6e587530382087c05b4035839a062401a815b015200dc04640358b2e013c2cb80b301ce018c1ca800f039e1d543c88067074a1c143598e210e1619ac29e8fb31b661a6401f401d8042023c024801d01260154013805f0652181c3d18d4115ea017200ec01d001e015200ec0490072026c02b818902a2056c0e68327001631a462e834f003a18ac62580350aee) (ReplayFast.packedGroup 2 0x195c32c86510c8e010405a800301ba01540128001186e30f437f805c800b000c33d862b00a6000c33d86210c4a156c3ea86fb0d321b741b1802f0c76151c2c84003800600143158052800b1a0c001800f0042194432b86590c8e01047b78005179602ec02a80dd004a182c0094005800a000c0078f6f0ca2)) (q (ReplayFast.packedGroup 1 0x1b74340400580061a04000800f06c2188436e86d90faa00fc34685450051000600380010ab60014310803f015615142c9400780061a02000c021000a) (ReplayFast.packedGroup 0 0x2003c2ca8001001e156c00180050df2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23164 : (runProg 6 (evenMask 217) (s23164,get4 s23164 0) p23164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [12] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [12] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h40 h62 h78 h80 h88 h103 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have good : Claims4 f s23164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,(R (R Z5142 u14 14) u78 78),Z920,Z920⟩,⟨(R Z1812 u103 103),(R (R Z6784 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z164 u20 20),Z4210,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1147 u88 88),(R Z5375 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2003 39),(R (R Z7305 u16 16) u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩,⟨⟨(R Z348 u103 103),Z4814,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1370,Z6022,Z1370,Z1370⟩,⟨Z2246,Z7533,Z2246,Z2246⟩,Z3234⟩,⟨⟨Z561,Z5023,Z561,Z561⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z6313 u16 16) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u109 Z2421 109),Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,(R (R Z5182 u14 14) u78 78),Z967,Z967⟩,⟨(R u40 Z1829 40),Z6865,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u124 (R u120 Z2659 120) 124)⟩,⟨⟨Z185,Z4382,Z185,Z185⟩,⟨(R Z1196 u88 88),Z5512,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,(R (R Z7409 u16 16) u80 80),Z2136,Z2136⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z374 u16 16),Z4862,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1412,Z6101,Z1412,Z1412⟩,⟨(R u124 Z2274 124),Z7735,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3333⟩,⟨⟨(R Z588 u16 16),(R (R Z5072 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1581 93),Z6366,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2494 49),Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4127 u14 14) u20 20) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,Z5242,Z1030,Z1030⟩,⟨Z1858,(R Z6971 u88 88),Z1858,Z1858⟩,(R Z2757 u56 56)⟩,⟨⟨Z247,Z4742,Z247,Z247⟩,⟨(R u93 Z1287 93),Z5646,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2179,Z2179⟩,(R u124 Z3032 124)⟩,⟨⟨Z475,Z4928,Z475,Z475⟩,⟨Z1453,(R (R Z6174 u16 16) u80 80),Z1453,Z1453⟩,(R u109 Z2315 109),Z3413⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5093 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6458 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2515 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4152 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R Z5313 u20 20),Z1095,Z1095⟩,⟨Z1943,(R Z7187 u128 128),Z1943,Z1943⟩,(R u126 Z2780 126)⟩,⟨⟨(R Z299 u78 78),Z4770,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1347,Z5760,Z1347,Z1347⟩,⟨Z2211,(R (R Z7484 u16 16) u80 80),Z2211,Z2211⟩,(R u124 Z3094 124)⟩,⟨⟨Z524,Z4967,Z524,Z524⟩,⟨(R u93 Z1485 93),Z6242,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u126 (R u109 Z2363 109) 126),Z3491⟩,⟨⟨(R Z774 u80 80),(R (R Z5117 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1729,(R Z6566 u128 128),Z1729,Z1729⟩,(R u113 Z2554 113),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,(R (R Z5150 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1817 u103 103),(R Z6820 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2613 113)⟩,⟨⟨Z172,(R Z4258 u20 20),Z172,Z172⟩,⟨Z1155,(R Z5397 u20 20),Z1155,Z1155⟩,⟨(R u40 (R u39 Z2035 39) 40),(R Z7332 u88 88),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z352 u103 103),Z4820,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1383,(R (R Z6042 u16 16) u80 80),Z1383,Z1383⟩,⟨Z2253,(R Z7567 u88 88),Z2253,Z2253⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z565,Z5046,Z565,Z565⟩,⟨Z1553,(R (R Z6326 u16 16) u80 80),Z1553,Z1553⟩,(R u40 Z2443 40),Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3993,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z5211,Z980,Z980⟩,⟨Z1833,(R (R Z6933 u16 16) u80 80),Z1833,Z1833⟩,(R u124 (R u120 Z2671 120) 124)⟩,⟨⟨Z189,Z4466,Z189,Z189⟩,⟨Z1200,Z5537,Z1200,Z1200⟩,⟨Z2150,(R (R (R Z7422 u16 16) u80 80) u128 128),Z2150,Z2150⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4905 u14 14) u20 20) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1419,Z6114,Z1419,Z1419⟩,⟨(R u124 Z2280 124),Z7750,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3353⟩,⟨⟨Z599,(R (R (R Z5076 u14 14) u20 20) u78 78),Z599,Z599⟩,⟨(R u93 Z1591 93),Z6390,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2499 49),Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4132 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),Z5259,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1865 u104 104),(R Z6980 u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u120 Z2763 120)⟩,⟨⟨Z270,(R (R Z4754 u14 14) u78 78),Z270,Z270⟩,⟨Z1307,Z5662,Z1307,Z1307⟩,⟨Z2184,(R (R Z7451 u16 16) u80 80),Z2184,Z2184⟩,Z3037⟩,⟨⟨Z499,(R Z4937 u20 20),Z499,Z499⟩,⟨(R u124 Z1457 124),(R Z6185 u88 88),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u109 Z2321 109),Z3427⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5101 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6482 u88 88),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u49 Z2525 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4162 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,(R Z5329 u20 20),Z1111,Z1111⟩,⟨Z1969,(R (R Z7191 u16 16) u80 80),Z1969,Z1969⟩,(R u120 Z2817 120)⟩,⟨⟨(R u39 Z310 39),(R Z4784 u20 20),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1352,Z5962,Z1352,Z1352⟩,⟨Z2225,Z7492,Z2225,Z2225⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z541,Z4980,Z541,Z541⟩,⟨(R u93 Z1490 93),Z6266,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2385 45),Z3498⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5122 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z6590,Z1737,Z1737⟩,(R u113 Z2558 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R (R Z5158 u14 14) u78 78),Z932,Z932⟩,⟨Z1821,Z6833,Z1821,Z1821⟩,(R u113 Z2617 113)⟩,⟨⟨Z176,(R Z4296 u20 20),Z176,Z176⟩,⟨Z1170,Z5426,Z1170,Z1170⟩,⟨(R u40 Z2048 40),Z7364,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R u40 Z357 40),Z4833,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1395,Z6058,Z1395,Z1395⟩,⟨(R Z2263 u60 60),(R Z7643 u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3274⟩,⟨⟨Z573,(R (R Z5060 u14 14) u78 78),Z573,Z573⟩,⟨(R u29 Z1557 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2484 u80 80) u128 128),Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4013,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,Z5217,Z988,Z988⟩,⟨(R u40 Z1837 40),(R (R Z6937 u16 16) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u49 Z2682 49)⟩,⟨⟨Z193,Z4550,Z193,Z193⟩,⟨Z1215,Z5580,Z1215,Z1215⟩,⟨Z2158,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z2158,Z2158⟩,(R u126 Z2991 126)⟩,⟨⟨Z406,(R (R Z4909 u14 14) u78 78),Z406,Z406⟩,⟨Z1442,Z6130,Z1442,Z1442⟩,⟨(R u124 Z2285 124),(R Z7781 u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3366⟩,⟨⟨Z607,(R (R (R Z5081 u14 14) u20 20) u78 78),Z607,Z607⟩,⟨(R u93 Z1595 93),Z6410,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2507 113),Z3633⟩⟩,⟨⟨⟨Z87,(R (R Z4139 u14 14) u78 78),Z87,Z87⟩,⟨(R Z1041 u88 88),Z5270,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z7069 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u126 (R u120 Z2771 120) 126)⟩,⟨⟨Z285,(R (R Z4758 u14 14) u78 78),Z285,Z285⟩,⟨Z1322,Z5693,Z1322,Z1322⟩,⟨Z2189,(R (R Z7459 u16 16) u80 80),Z2189,Z2189⟩,Z3051⟩,⟨⟨(R Z508 u78 78),(R Z4946 u20 20),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1471 29),Z6197,(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2329,Z3460⟩,⟨⟨(R Z747 u16 16),(R (R Z5105 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6506,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2529 49),Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4170 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R Z5352 u20 20),Z1128,Z1128⟩,⟨(R Z1974 u104 104),(R (R (R Z7201 u16 16) u80 80) u128 128),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2828⟩,⟨⟨Z321,(R Z4790 u20 20),Z321,Z321⟩,⟨Z1356,(R Z5982 u88 88),Z1356,Z1356⟩,⟨Z2236,(R Z7505 u88 88),Z2236,Z2236⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z545,Z4991,Z545,Z545⟩,⟨(R u93 Z1496 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2395 45),Z3505⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5129 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,Z6658,Z1760,Z1760⟩,(R u49 Z2578 49),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z957 u20 20),(R (R Z5172 u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u40 Z1825 40),Z6849,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z180,Z4370,Z180,Z180⟩,⟨Z1186,Z5459,Z1186,Z1186⟩,⟨(R u109 Z2115 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z365,Z4844,Z365,Z365⟩,⟨Z1408,Z6078,Z1408,Z1408⟩,⟨(R Z2268 u60 60),Z7688,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3320⟩,⟨⟨Z580,(R (R Z5064 u14 14) u78 78),Z580,Z580⟩,⟨(R u29 Z1567 29),Z6350,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2490 49),Z3585⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4051 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z5229,Z1023,Z1023⟩,⟨Z1848,(R (R Z6943 u16 16) u80 80),Z1848,Z1848⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z221 65),(R Z4735 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z5611,Z1254,Z1254⟩,⟨Z2171,(R (R Z7438 u16 16) u80 80),Z2171,Z2171⟩,(R u124 Z3028 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z4915 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1448 124),Z6154,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u45 Z2308 45),Z3385⟩,⟨⟨(R Z614 u80 80),(R (R Z5089 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1627 u16 16),Z6434,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2511 113),Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4147 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z5284,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),(R (R Z7080 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u126 (R u120 Z2775 120) 126)⟩,⟨⟨(R Z295 u78 78),(R (R Z4763 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1330,Z5719,Z1330,Z1330⟩,⟨Z2198,(R (R Z7477 u16 16) u80 80),Z2198,Z2198⟩,(R u124 Z3086 124)⟩,⟨⟨Z512,Z4954,Z512,Z512⟩,⟨(R u29 Z1477 29),Z6218,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2357 109),Z3465⟩,⟨⟨Z768,(R (R Z5110 u14 14) u78 78),Z768,Z768⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6546,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2549 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4187 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),(R Z5363 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 (R u39 Z1983 39) 40),Z7250,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩,⟨⟨Z334,Z4803,Z334,Z334⟩,⟨Z1360,Z6002,Z1360,Z1360⟩,⟨Z2240,Z7518,Z2240,Z2240⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨Z555,Z5003,Z555,Z555⟩,⟨(R u29 Z1502 29),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2409 109),Z3542⟩,⟨⟨(R Z904 u20 20),(R (R Z5137 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1765,(R (R Z6716 u16 16) u80 80),Z1765,Z1765⟩,(R u49 Z2589 49),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z923,(R (R Z5143 u14 14) u78 78),Z923,Z923⟩,⟨(R Z1813 u103 103),(R (R Z6791 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z165 u20 20),Z4250,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1148,(R Z5376 u20 20),Z1148,Z1148⟩,⟨(R u40 (R u39 Z2031 39) 40),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩,⟨⟨(R Z349 u103 103),Z4816,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1380,Z6030,Z1380,Z1380⟩,⟨Z2247,Z7546,Z2247,Z2247⟩,Z3235⟩,⟨⟨Z562,Z5028,Z562,Z562⟩,⟨(R u93 Z1531 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2424 109),Z3551⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3892,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,(R (R Z5186 u14 14) u78 78),Z968,Z968⟩,⟨(R u40 Z1830 40),(R (R Z6902 u16 16) u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u124 Z2663 124)⟩,⟨⟨Z186,Z4388,Z186,Z186⟩,⟨(R Z1197 u88 88),Z5516,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2138,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2138,Z2138⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z380,Z4888,Z380,Z380⟩,⟨Z1413,Z6102,Z1413,Z1413⟩,⟨(R u124 Z2276 124),Z7738,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3339⟩,⟨⟨Z593,(R (R (R Z5073 u14 14) u20 20) u78 78),Z593,Z593⟩,⟨(R u93 Z1582 93),Z6374,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2495 49),Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4128 u14 14) u20 20) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z5248,Z1031,Z1031⟩,⟨Z1859,(R Z6972 u88 88),Z1859,Z1859⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨Z263,(R (R Z4751 u14 14) u78 78),Z263,Z263⟩,⟨(R u93 Z1292 93),Z5653,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,(R (R Z7444 u16 16) u80 80),Z2180,Z2180⟩,(R u124 Z3033 124)⟩,⟨⟨Z483,Z4930,Z483,Z483⟩,⟨(R u124 Z1454 124),(R (R Z6175 u16 16) u80 80),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u109 Z2317 109),Z3417⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5095 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6466 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u113 Z2521 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4154 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1096,(R Z5316 u20 20),Z1096,Z1096⟩,⟨Z1956,(R (R Z7188 u16 16) u80 80),Z1956,Z1956⟩,Z2787⟩,⟨⟨Z300,Z4773,Z300,Z300⟩,⟨Z1348,Z5842,Z1348,Z1348⟩,⟨Z2212,(R (R Z7486 u16 16) u80 80),Z2212,Z2212⟩,(R u124 Z3098 124)⟩,⟨⟨Z531,Z4968,Z531,Z531⟩,⟨(R u93 Z1486 93),(R Z6246 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2382,Z3493⟩,⟨⟨Z776,(R (R Z5118 u14 14) u78 78),Z776,Z776⟩,⟨Z1733,Z6574,Z1733,Z1733⟩,(R u113 Z2555 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z928,(R (R Z5151 u14 14) u78 78),Z928,Z928⟩,⟨Z1818,(R Z6823 u88 88),Z1818,Z1818⟩,(R u113 Z2614 113)⟩,⟨⟨Z173,(R Z4260 u20 20),Z173,Z173⟩,⟨Z1158,(R Z5398 u20 20),Z1158,Z1158⟩,⟨(R u40 (R u39 Z2039 39) 40),(R Z7341 u88 88),(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z353,Z4821,Z353,Z353⟩,⟨Z1389,Z6046,Z1389,Z1389⟩,⟨Z2255,(R Z7576 u88 88),Z2255,Z2255⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z567,(R (R (R Z5057 u14 14) u20 20) u78 78),Z567,Z567⟩,⟨(R u29 Z1554 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u40 Z2452 40),Z3569⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3994,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,Z5212,Z984,Z984⟩,⟨Z1834,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1834,Z1834⟩,(R u124 (R u120 Z2672 120) 124)⟩,⟨⟨Z190,Z4470,Z190,Z190⟩,⟨Z1203,Z5541,Z1203,Z1203⟩,⟨Z2151,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2151,Z2151⟩,(R u124 Z2988 124)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4906 u14 14) u78 78),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1425,Z6118,Z1425,Z1425⟩,⟨(R u124 Z2282 124),Z7757,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3355⟩,⟨⟨Z600,(R (R (R Z5077 u14 14) u20 20) u78 78),Z600,Z600⟩,⟨(R u93 Z1592 93),Z6394,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2500 49),Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4134 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),Z5263,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1866 u104 104),(R (R Z7038 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z273 u14 14),(R (R Z4755 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1309,Z5663,Z1309,Z1309⟩,⟨Z2185,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2185,Z2185⟩,Z3041⟩,⟨⟨Z501,(R Z4941 u20 20),Z501,Z501⟩,⟨(R u124 Z1458 124),(R Z6187 u88 88),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 Z2324 109),Z3432⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5102 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6486 u88 88),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u49 Z2526 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4163 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R Z5330 u20 20),Z1114,Z1114⟩,⟨(R Z1971 u104 104),(R (R Z7192 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u120 Z2818 120)⟩,⟨⟨(R u39 Z315 39),(R Z4785 u20 20),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1353,(R (R Z5970 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2230,Z7497,Z2230,Z2230⟩,(R u124 Z3102 124)⟩,⟨⟨Z542,Z4982,Z542,Z542⟩,⟨(R u93 Z1491 93),Z6270,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2386 45),Z3500⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5126 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,Z6594,Z1749,Z1749⟩,Z2575,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R (R Z5159 u14 14) u78 78),Z933,Z933⟩,⟨Z1822,Z6839,Z1822,Z1822⟩,Z2628⟩,⟨⟨Z177,Z4314,Z177,Z177⟩,⟨Z1172,Z5438,Z1172,Z1172⟩,⟨(R u45 Z2084 45),(R Z7382 u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z359,Z4839,Z359,Z359⟩,⟨Z1400,Z6062,Z1400,Z1400⟩,⟨Z2264,(R Z7646 u88 88),Z2264,Z2264⟩,(R (R (R Z3290 u56 56) u60 60) u62 62)⟩,⟨⟨Z574,(R (R Z5061 u14 14) u78 78),Z574,Z574⟩,⟨(R u29 Z1564 29),(R (R Z6343 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R (R Z2485 u80 80) u104 104) u128 128),Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4016,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1017,Z5221,Z1017,Z1017⟩,⟨Z1838,(R (R Z6939 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2708 113)⟩,⟨⟨Z194,Z4556,Z194,Z194⟩,⟨(R (R Z1224 u20 20) u56 56),Z5593,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2159,(R (R Z7434 u16 16) u80 80),Z2159,Z2159⟩,Z2999⟩,⟨⟨(R u1 Z408 1),(R (R Z4910 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1443 124),Z6134,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2287 124),Z7784,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3373⟩,⟨⟨Z611,(R (R (R Z5083 u14 14) u20 20) u78 78),Z611,Z611⟩,⟨Z1604,Z6414,Z1604,Z1604⟩,(R u113 Z2508 113),Z3639⟩⟩,⟨⟨⟨Z88,(R (R Z4142 u14 14) u78 78),Z88,Z88⟩,⟨(R u29 Z1044 29),Z5271,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u104 104),(R (R Z7071 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u120 Z2772 120)⟩,⟨⟨Z286,(R (R Z4759 u14 14) u78 78),Z286,Z286⟩,⟨Z1323,Z5701,Z1323,Z1323⟩,⟨Z2191,(R (R (R Z7460 u16 16) u80 80) u128 128),Z2191,Z2191⟩,(R u124 Z3080 124)⟩,⟨⟨Z509,(R Z4947 u20 20),Z509,Z509⟩,⟨(R u29 Z1472 29),Z6198,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2330 45),Z3462⟩,⟨⟨(R Z748 u16 16),(R (R Z5106 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6533,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2530 49),Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4171 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,(R Z5354 u20 20),Z1139,Z1139⟩,⟨(R Z1976 u104 104),(R Z7203 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2831⟩,⟨⟨Z328,(R Z4793 u20 20),Z328,Z328⟩,⟨Z1357,Z5986,Z1357,Z1357⟩,⟨Z2237,(R Z7509 u88 88),Z2237,Z2237⟩,(R u126 Z3202 126)⟩,⟨⟨Z546,Z4995,Z546,Z546⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6298 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u45 (R u39 Z2396 39) 45),Z3528⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5131 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,Z6662,Z1761,Z1761⟩,(R u49 Z2579 49),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z958 u20 20),(R (R Z5173 u14 14) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1826,Z6850,Z1826,Z1826⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z181,Z4374,Z181,Z181⟩,⟨Z1190,Z5464,Z1190,Z1190⟩,⟨(R u109 Z2116 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u40 Z366 40),Z4850,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1409,Z6086,Z1409,Z1409⟩,⟨Z2270,Z7691,Z2270,Z2270⟩,Z3324⟩,⟨⟨Z581,(R (R Z5066 u14 14) u78 78),Z581,Z581⟩,⟨(R u29 Z1568 29),(R Z6354 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2491 49),Z3589⟩⟩,⟨⟨⟨Z61,(R (R Z4122 u14 14) u78 78),Z61,Z61⟩,⟨Z1024,Z5230,Z1024,Z1024⟩,⟨Z1852,(R (R Z6944 u16 16) u80 80),Z1852,Z1852⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z227 65),Z4737,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),Z5618,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2176,(R (R Z7439 u16 16) u80 80),Z2176,Z2176⟩,(R u124 Z3029 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z4916 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1449 124),Z6158,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 Z2312 45),Z3392⟩,⟨⟨Z615,(R (R Z5090 u14 14) u78 78),Z615,Z615⟩,⟨Z1628,Z6438,Z1628,Z1628⟩,(R u113 Z2512 113),Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4148 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z5298,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R (R (R Z7081 u16 16) u80 80) u128 128),Z1924,Z1924⟩,(R u120 Z2776 120)⟩,⟨⟨Z296,(R (R Z4767 u14 14) u78 78),Z296,Z296⟩,⟨Z1341,Z5724,Z1341,Z1341⟩,⟨Z2199,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2199,Z2199⟩,(R u124 Z3087 124)⟩,⟨⟨Z518,Z4960,Z518,Z518⟩,⟨(R u29 Z1480 29),(R (R Z6233 u16 16) u80 80),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u126 (R u109 Z2358 109) 126),Z3467⟩,⟨⟨(R Z771 u80 80),(R (R Z5114 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2551 113),Z3737⟩⟩,⟨⟨⟨Z141,Z4194,Z141,Z141⟩,⟨(R Z1144 u88 88),(R Z5364 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 (R u39 Z1984 39) 40),Z7251,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨Z340,Z4804,Z340,Z340⟩,⟨Z1362,Z6006,Z1362,Z1362⟩,⟨Z2242,Z7522,Z2242,Z2242⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z557,Z5011,Z557,Z557⟩,⟨(R u29 Z1505 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2411 109),Z3545⟩,⟨⟨(R Z905 u20 20),(R (R Z5138 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u39 Z1770 39),Z6729,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2590 49),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3843,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,(R (R Z5147 u14 14) u78 78),Z924,Z924⟩,⟨(R Z1814 u103 103),(R (R (R Z6792 u16 16) u80 80) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z166 u20 20),(R Z4254 u20 20),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1149,(R Z5381 u20 20),Z1149,Z1149⟩,⟨(R u40 (R u39 Z2032 39) 40),(R Z7308 u88 88),(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z350 u103 103),Z4817,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1381,Z6034,Z1381,Z1381⟩,⟨Z2249,Z7553,Z2249,Z2249⟩,Z3237⟩,⟨⟨Z563,Z5041,Z563,Z563⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6321 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R Z2433 u103 103),Z3563⟩⟩,⟨⟨⟨Z35,(R (R Z3979 u14 14) u78 78),Z35,Z35⟩,⟨Z969,(R Z5198 u20 20),Z969,Z969⟩,⟨(R u40 Z1831 40),(R (R Z6917 u16 16) u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u124 (R u120 Z2665 120) 124)⟩,⟨⟨Z187,Z4418,Z187,Z187⟩,⟨(R Z1198 u88 88),Z5521,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2140,(R (R Z7412 u16 16) u80 80),Z2140,Z2140⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4897,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1414,Z6106,Z1414,Z1414⟩,⟨Z2277,Z7739,Z2277,Z2277⟩,Z3351⟩,⟨⟨Z594,(R (R (R Z5074 u14 14) u20 20) u78 78),Z594,Z594⟩,⟨(R u93 Z1583 93),Z6378,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2496 49),Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4130 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,Z5249,Z1035,Z1035⟩,⟨Z1860,(R Z6973 u88 88),Z1860,Z1860⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4752 u14 14) u20 20) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1293 93),Z5654,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,(R (R Z7446 u16 16) u80 80),Z2182,Z2182⟩,(R u124 Z3034 124)⟩,⟨⟨Z488,Z4932,Z488,Z488⟩,⟨(R u124 Z1455 124),Z6178,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 Z2318 109),Z3422⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5096 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6470 u88 88),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u49 Z2523 49),Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4155 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,(R Z5317 u20 20),Z1107,Z1107⟩,⟨Z1957,(R (R Z7189 u16 16) u80 80),Z1957,Z1957⟩,(R u39 Z2807 39)⟩,⟨⟨Z308,Z4774,Z308,Z308⟩,⟨Z1349,Z5954,Z1349,Z1349⟩,⟨Z2223,(R (R (R Z7487 u16 16) u80 80) u128 128),Z2223,Z2223⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z536,Z4970,Z536,Z536⟩,⟨(R u93 Z1487 93),Z6254,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2383 45),Z3495⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5120 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z6578,Z1735,Z1735⟩,(R u113 Z2556 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z929,(R (R Z5152 u14 14) u78 78),Z929,Z929⟩,⟨(R u40 Z1819 40),Z6829,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2615 113)⟩,⟨⟨Z174,(R Z4270 u20 20),Z174,Z174⟩,⟨Z1167,(R Z5403 u20 20),Z1167,Z1167⟩,⟨(R u40 Z2041 40),Z7353,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R Z2942 u125 125)⟩,⟨⟨Z354,Z4825,Z354,Z354⟩,⟨Z1391,Z6050,Z1391,Z1391⟩,⟨Z2257,(R Z7617 u128 128),Z2257,Z2257⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z568,(R (R Z5058 u14 14) u78 78),Z568,Z568⟩,⟨(R u29 Z1555 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2458 u16 16),Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z5213,Z985,Z985⟩,⟨(R u40 Z1835 40),(R (R Z6935 u16 16) u80 80),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u120 Z2673 120)⟩,⟨⟨Z191,Z4510,Z191,Z191⟩,⟨Z1204,Z5542,Z1204,Z1204⟩,⟨Z2156,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2156,Z2156⟩,(R u126 Z2989 126)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4907 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6122 u88 88),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2283,Z7776,Z2283,Z2283⟩,Z3357⟩,⟨⟨Z605,(R (R (R Z5078 u14 14) u20 20) u78 78),Z605,Z605⟩,⟨(R u93 Z1593 93),(R Z6398 u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2502 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4135 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1039,Z5267,Z1039,Z1039⟩,⟨(R Z1867 u104 104),(R (R Z7053 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u126 Z2768 126)⟩,⟨⟨Z276,(R (R Z4756 u14 14) u78 78),Z276,Z276⟩,⟨Z1310,Z5666,Z1310,Z1310⟩,⟨Z2186,(R (R Z7454 u16 16) u80 80),Z2186,Z2186⟩,Z3042⟩,⟨⟨(R Z506 u78 78),(R Z4942 u20 20),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u124 Z1459 124),Z6190,(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u109 Z2326 109),Z3433⟩,⟨⟨Z724,(R (R Z5103 u14 14) u78 78),Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6494,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2527 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4166 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1117,(R Z5331 u20 20),Z1117,Z1117⟩,⟨(R Z1972 u104 104),(R (R Z7193 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u120 Z2820 120)⟩,⟨⟨(R u39 Z316 39),(R Z4788 u20 20),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1354,Z5974,Z1354,Z1354⟩,⟨Z2233,(R Z7502 u88 88),Z2233,Z2233⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z543,Z4986,Z543,Z543⟩,⟨(R u93 Z1493 93),Z6278,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3501⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5127 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z6630,Z1751,Z1751⟩,(R u49 Z2576 49),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R (R Z5160 u14 14) u78 78),Z934,Z934⟩,⟨(R u40 Z1823 40),Z6841,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z178,Z4318,Z178,Z178⟩,⟨Z1173,Z5449,Z1173,Z1173⟩,⟨(R u45 Z2090 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u40 Z360 40),Z4840,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1406,Z6066,Z1406,Z1406⟩,⟨(R Z2266 u60 60),(R (R Z7651 u88 88) u128 128),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3317⟩,⟨⟨Z575,(R (R Z5062 u14 14) u78 78),Z575,Z575⟩,⟨(R u29 Z1565 29),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R (R Z2486 u80 80) u104 104) u128 128),Z3581⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4046,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,Z5224,Z1018,Z1018⟩,⟨Z1846,(R (R Z6940 u16 16) u80 80),Z1846,Z1846⟩,(R u113 Z2713 113)⟩,⟨⟨(R u1 Z195 1),Z4619,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5603,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2164,(R (R Z7435 u16 16) u80 80),Z2164,Z2164⟩,Z3018⟩,⟨⟨Z429,(R (R Z4911 u14 14) u78 78),Z429,Z429⟩,⟨(R u124 Z1446 124),Z6142,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2288 124),Z7785,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3375⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5087 u14 14) u20 20) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1606,Z6422,Z1606,Z1606⟩,(R u113 Z2509 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4143 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z5278,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7076 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u120 Z2773 120)⟩,⟨⟨Z289,(R (R Z4761 u14 14) u78 78),Z289,Z289⟩,⟨Z1327,Z5708,Z1327,Z1327⟩,⟨Z2194,(R (R Z7468 u16 16) u80 80),Z2194,Z2194⟩,(R u124 Z3081 124)⟩,⟨⟨(R Z510 u78 78),Z4952,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1475 29),Z6206,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u45 Z2331 45),Z3463⟩,⟨⟨Z750,(R (R Z5108 u14 14) u78 78),Z750,Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6534,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2531 49),Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4172 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R Z5357 u20 20),Z1140,Z1140⟩,⟨(R u40 (R u39 Z1978 39) 40),Z7238,(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,(R Z2839 u103 103)⟩,⟨⟨Z329,(R Z4794 u20 20),Z329,Z329⟩,⟨Z1358,Z5990,Z1358,Z1358⟩,⟨Z2238,(R Z7510 u88 88),Z2238,Z2238⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z547,Z4997,Z547,Z547⟩,⟨Z1500,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1500,Z1500⟩,(R u45 (R u39 Z2397 39) 45),Z3536⟩,⟨⟨Z883,(R (R Z5132 u14 14) u78 78),Z883,Z883⟩,⟨Z1762,Z6666,Z1762,Z1762⟩,(R u49 Z2587 49),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z959 u20 20),(R (R Z5177 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1827,Z6863,Z1827,Z1827⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨Z183,Z4378,Z183,Z183⟩,⟨Z1193,Z5476,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u40 Z369 40),Z4854,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1410,Z6090,Z1410,Z1410⟩,⟨(R u124 Z2271 124),Z7699,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3328⟩,⟨⟨Z585,(R (R Z5067 u14 14) u78 78),Z585,Z585⟩,⟨(R u29 Z1569 29),Z6358,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2492 49),Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4123 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5234,Z1025,Z1025⟩,⟨Z1853,(R (R (R Z6945 u16 16) u80 80) u128 128),Z1853,Z1853⟩,Z2734⟩,⟨⟨(R u65 Z232 65),Z4738,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),Z5620,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2177,(R (R Z7441 u16 16) u80 80),Z2177,Z2177⟩,(R u124 Z3030 124)⟩,⟨⟨Z455,(R (R Z4920 u14 14) u78 78),Z455,Z455⟩,⟨Z1451,Z6162,Z1451,Z1451⟩,(R u109 Z2313 109),Z3395⟩,⟨⟨(R Z616 u80 80),(R (R Z5091 u14 14) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1629 u16 16),Z6442,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2513 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4150 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z5302,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1936 40),(R (R Z7173 u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u126 Z2777 126)⟩,⟨⟨(R Z297 u78 78),(R Z4768 u20 20),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1342,Z5733,Z1342,Z1342⟩,⟨Z2209,(R (R Z7481 u16 16) u80 80),Z2209,Z2209⟩,(R u124 Z3092 124)⟩,⟨⟨Z519,Z4965,Z519,Z519⟩,⟨(R u29 Z1483 29),(R (R Z6235 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2360 109),Z3488⟩,⟨⟨(R Z772 u80 80),(R (R Z5115 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,Z6558,Z1712,Z1712⟩,(R u113 Z2552 113),Z3738⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4198,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1145 u88 88),(R Z5368 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 (R u39 Z1987 39) 40),Z7259,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨Z343,Z4808,Z343,Z343⟩,⟨Z1368,Z6014,Z1368,Z1368⟩,⟨Z2243,Z7525,Z2243,Z2243⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z559,Z5012,Z559,Z559⟩,⟨(R u93 Z1527 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2412 109),Z3546⟩,⟨⟨(R Z906 u20 20),(R (R Z5139 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1789,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1789,Z1789⟩,(R u49 Z2591 49),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3845,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z925,(R (R Z5148 u14 14) u78 78),Z925,Z925⟩,⟨Z1815,(R Z6819 u88 88),Z1815,Z1815⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z167 u20 20),(R Z4256 u20 20),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1154,(R Z5384 u20 20),Z1154,Z1154⟩,⟨(R u40 (R u39 Z2034 39) 40),(R Z7320 u88 88),(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z351 u103 103),Z4819,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1382,Z6038,Z1382,Z1382⟩,⟨Z2251,Z7562,Z2251,Z2251⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z564,Z5042,Z564,Z564⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6322 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2435,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3990,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,Z5208,Z979,Z979⟩,⟨Z1832,(R (R Z6932 u16 16) u80 80),Z1832,Z1832⟩,(R u120 Z2667 120)⟩,⟨⟨Z188,Z4426,Z188,Z188⟩,⟨(R Z1199 u88 88),Z5527,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2144,(R (R Z7421 u16 16) u80 80),Z2144,Z2144⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4904 u14 14) u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1416,(R (R Z6110 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u124 Z2278 124),Z7748,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3352⟩,⟨⟨Z595,(R (R (R Z5075 u14 14) u20 20) u78 78),Z595,Z595⟩,⟨(R u93 Z1590 93),Z6386,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2497 49),Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4131 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),Z5253,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1864,(R Z6976 u88 88),Z1864,Z1864⟩,(R u126 (R u120 Z2762 120) 126)⟩,⟨⟨(R Z269 u14 14),(R (R Z4753 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1304,Z5658,Z1304,Z1304⟩,⟨Z2183,(R (R Z7447 u16 16) u80 80),Z2183,Z2183⟩,(R u124 Z3035 124)⟩,⟨⟨Z495,Z4936,Z495,Z495⟩,⟨Z1456,Z6182,Z1456,Z1456⟩,(R u109 Z2319 109),Z3424⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5097 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6478 u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u49 Z2524 49),Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4156 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R Z5322 u20 20),Z1108,Z1108⟩,⟨Z1967,(R (R (R Z7190 u16 16) u80 80) u88 88),Z1967,Z1967⟩,(R u120 Z2815 120)⟩,⟨⟨(R u39 Z309 39),Z4775,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1350,Z5958,Z1350,Z1350⟩,⟨Z2224,(R (R (R Z7488 u16 16) u80 80) u128 128),Z2224,Z2224⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z539,Z4974,Z539,Z539⟩,⟨(R u93 Z1489 93),Z6258,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5121 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z6586,Z1736,Z1736⟩,(R u113 Z2557 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,(R (R Z5156 u14 14) u78 78),Z931,Z931⟩,⟨Z1820,Z6830,Z1820,Z1820⟩,(R u113 Z2616 113)⟩,⟨⟨Z175,(R Z4280 u20 20),Z175,Z175⟩,⟨Z1169,(R Z5411 u20 20),Z1169,Z1169⟩,⟨(R u40 Z2045 40),Z7356,(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2946⟩,⟨⟨Z356,Z4829,Z356,Z356⟩,⟨Z1394,(R Z6054 u88 88),Z1394,Z1394⟩,⟨Z2260,(R Z7641 u88 88),Z2260,Z2260⟩,(R Z3263 u125 125)⟩,⟨⟨Z569,(R (R Z5059 u14 14) u78 78),Z569,Z569⟩,⟨(R u29 Z1556 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2482 u104 104) u128 128),Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4006,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z5215,Z986,Z986⟩,⟨(R u40 Z1836 40),(R (R Z6936 u16 16) u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u124 Z2674 124)⟩,⟨⟨Z192,Z4536,Z192,Z192⟩,⟨Z1209,Z5558,Z1209,Z1209⟩,⟨Z2157,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2157,Z2157⟩,(R u126 Z2990 126)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4908 u14 14) u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6126,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 Z2284 124),Z7777,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3359⟩,⟨⟨Z606,(R (R (R Z5079 u14 14) u20 20) u78 78),Z606,Z606⟩,⟨(R u93 Z1594 93),(R Z6402 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2506 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4138 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),Z5268,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1868,(R (R Z7068 u16 16) u80 80),Z1868,Z1868⟩,(R u126 Z2769 126)⟩,⟨⟨Z277,(R (R Z4757 u14 14) u78 78),Z277,Z277⟩,⟨Z1321,Z5674,Z1321,Z1321⟩,⟨Z2188,(R (R Z7455 u16 16) u80 80),Z2188,Z2188⟩,Z3044⟩,⟨⟨(R Z507 u78 78),(R Z4945 u20 20),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1460,Z6194,Z1460,Z1460⟩,(R (R u109 Z2328 109) u125 125),Z3434⟩,⟨⟨(R Z745 u16 16),(R (R Z5104 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6498,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2528 49),Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4167 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,(R Z5347 u20 20),Z1127,Z1127⟩,⟨(R Z1973 u104 104),(R (R Z7200 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u120 Z2822 120)⟩,⟨⟨(R u39 Z320 39),(R Z4789 u20 20),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1355,Z5978,Z1355,Z1355⟩,⟨Z2235,(R Z7503 u88 88),Z2235,Z2235⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z544,Z4990,Z544,Z544⟩,⟨(R u93 Z1494 93),Z6282,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2394 45),Z3503⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5128 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,Z6638,Z1759,Z1759⟩,(R u49 Z2577 49),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R (R Z5164 u14 14) u78 78),Z936,Z936⟩,⟨(R u40 Z1824 40),Z6842,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨Z179,Z4330,Z179,Z179⟩,⟨Z1174,Z5458,Z1174,Z1174⟩,⟨(R u109 Z2110 109),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u40 Z363 40),Z4842,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1407,Z6074,Z1407,Z1407⟩,⟨(R Z2267 u60 60),(R Z7654 u88 88),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3319⟩,⟨⟨Z579,(R (R Z5063 u14 14) u78 78),Z579,Z579⟩,⟨(R u29 Z1566 29),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3582⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4050 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,Z5226,Z1019,Z1019⟩,⟨Z1847,(R (R Z6942 u16 16) u80 80),Z1847,Z1847⟩,(R u113 Z2719 113)⟩,⟨⟨Z218,(R (R Z4733 u14 14) u78 78),Z218,Z218⟩,⟨(R (R Z1227 u20 20) u56 56),Z5608,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2170,(R (R Z7437 u16 16) u80 80),Z2170,Z2170⟩,(R u124 Z3026 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4912 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,Z6146,Z1447,Z1447⟩,Z2290,Z3382⟩,⟨⟨(R Z613 u80 80),(R (R Z5088 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1624,Z6426,Z1624,Z1624⟩,(R u113 Z2510 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4146 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z5279,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z7077 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u126 (R u120 Z2774 120) 126)⟩,⟨⟨(R Z294 u78 78),(R (R Z4762 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1328,Z5718,Z1328,Z1328⟩,⟨Z2197,(R (R Z7472 u16 16) u80 80),Z2197,Z2197⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z511 u78 78),Z4953,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 Z1476 29),Z6210,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u45 Z2334 45),Z3464⟩,⟨⟨Z767,(R (R Z5109 u14 14) u78 78),Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2532 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4186 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1142 u88 88),(R Z5358 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 (R u39 Z1981 39) 40),Z7248,(R u40 (R u39 Z1981 39) 40),(R u40 (R u39 Z1981 39) 40)⟩,(R u120 Z2867 120)⟩,⟨⟨Z331,Z4799,Z331,Z331⟩,⟨Z1359,Z5994,Z1359,Z1359⟩,⟨Z2239,(R (R Z7511 u88 88) u128 128),Z2239,Z2239⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z548,Z5001,Z548,Z548⟩,⟨(R u29 Z1501 29),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2398 45),Z3540⟩,⟨⟨Z900,(R (R Z5133 u14 14) u78 78),Z900,Z900⟩,⟨Z1763,Z6694,Z1763,Z1763⟩,(R u49 Z2588 49),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z960 u20 20),(R (R Z5178 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1828,Z6864,Z1828,Z1828⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨Z184,Z4380,Z184,Z184⟩,⟨(R Z1195 u88 88),Z5510,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z2978 126)⟩,⟨⟨(R u40 Z372 40),Z4859,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1411,Z6094,Z1411,Z1411⟩,⟨Z2272,Z7734,Z2272,Z2272⟩,Z3330⟩,⟨⟨(R Z586 u16 16),(R (R Z5068 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1580 93),Z6362,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2493 49),Z3595⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4126 u14 14) u20 20) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,Z5238,Z1029,Z1029⟩,⟨Z1854,(R Z6959 u88 88),Z1854,Z1854⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨(R u65 Z233 65),Z4741,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z5624,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(R (R Z7442 u16 16) u80 80),Z2178,Z2178⟩,(R u124 Z3031 124)⟩,⟨⟨Z459,Z4922,Z459,Z459⟩,⟨(R u124 Z1452 124),Z6170,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2314 109),Z3410⟩,⟨⟨(R Z617 u80 80),(R (R Z5092 u14 14) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1630 u16 16),(R Z6454 u88 88),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2514 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4151 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,Z5306,Z1091,Z1091⟩,⟨(R u40 Z1937 40),(R Z7176 u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u126 Z2778 126)⟩,⟨⟨(R Z298 u78 78),Z4769,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1344,Z5754,Z1344,Z1344⟩,⟨Z2210,(R (R (R Z7482 u16 16) u80 80) u128 128),Z2210,Z2210⟩,(R u124 Z3093 124)⟩,⟨⟨Z522,Z4966,Z522,Z522⟩,⟨(R u93 Z1484 93),Z6238,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u126 (R u109 Z2361 109) 126),Z3489⟩,⟨⟨(R Z773 u80 80),(R (R Z5116 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1723,Z6562,Z1723,Z1723⟩,(R u113 Z2553 113),Z3739⟩⟩,⟨⟨⟨Z163,Z4202,Z163,Z163⟩,⟨Z1146,(R Z5373 u20 20),Z1146,Z1146⟩,⟨(R u39 Z1996 39),(R (R Z7298 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z347,Z4813,Z347,Z347⟩,⟨Z1369,Z6018,Z1369,Z1369⟩,⟨Z2244,Z7527,Z2244,Z2244⟩,Z3216⟩,⟨⟨Z560,Z5022,Z560,Z560⟩,⟨(R u93 Z1528 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2420 109),Z3547⟩,⟨⟨(R Z907 u20 20),(R (R Z5141 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1800,(R (R Z6782 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2602 113),Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23164 ok23164)
