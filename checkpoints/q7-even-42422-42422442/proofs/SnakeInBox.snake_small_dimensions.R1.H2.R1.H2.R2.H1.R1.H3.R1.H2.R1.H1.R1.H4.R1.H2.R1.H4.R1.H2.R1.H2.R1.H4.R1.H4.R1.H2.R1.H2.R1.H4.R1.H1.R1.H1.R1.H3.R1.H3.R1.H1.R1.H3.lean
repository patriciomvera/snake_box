import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s33464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 9664659472) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 864783495485456424) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 9076770943156391444500) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 10469769244) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758931085) (lf 1080962874669400116) (lf 13758931085) (lf 13758931085)) (node (lf 15906676941) (lf 9076897092324469669996) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671497359) (lf 13423108168) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864341) (lf 112162400469046) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 891797947900542990) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2023543)) (node (node (lf 118208171532423) (lf 963877534184423468) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 7822338307344378200092) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 1044953871208480856) (lf 6510321693) (lf 6510321693)) (lf 3260675))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 7895963147455695224848) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 8855247897879028072492) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1153022670682914852) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 1335363) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 10604183582) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 9371909871923351961676) (lf 16040648847) (lf 16040648847)) (lf 16175194343)) (node (node (lf 79724190736521) (lf 16107462768) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098979476296319140) (lf 116561655005256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 1044920335768289302) (lf 119311441649815) (lf 119311441649815)) (lf 1144050111280365750)) (node (node (lf 10478164980977407000588) (lf 107214061633582) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523358271) (lf 774706003769131038) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 1152998479547695112) (lf 8523603999) (lf 8523603999)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 7046897705) (lf 783705508053106704) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 1144008871808598060) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 140753461166118) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95117487743115) (lf 954842291477438480) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583834159) (lf 98967589650476) (lf 7583834159) (lf 7583834159)) (node (lf 14430150867) (lf 828747552714588168) (lf 14430150867) (lf 14430150867)) (lf 7584194665)) (node (node (lf 12013723795) (lf 918841536836894748) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 139652204838996) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 127553751547942) (lf 66526426882121) (lf 66526426882121)) (lf 1007723)) (node (node (lf 14966579343) (lf 112156629106755) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 7896125284738862252062) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1153022668803866632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440925))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 7822338300747308433424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 9371846805035894243374) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 8560262136579375169606) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980775231620) (lf 11543273516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835160998084624) (lf 116559910174766) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 134704738771155) (lf 882790748511567884) (lf 134704738771155) (lf 134704738771155)) (lf 16443662515)) (node (node (lf 810733704834072708) (lf 1144021518340046878) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023593) (lf 7895963154052764991516) (lf 66524816023593) (lf 66524816023593)) (node (lf 680011) (lf 1044942876092203076) (lf 680011) (lf 680011)) (lf 141304358953199)) (node (node (lf 417827) (lf 1144046259834699888) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 8855211866882985787432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1153002877862707212) (lf 1876069) (lf 1876069)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 7084252365015470014480) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430052551) (lf 8855401018067335692328) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 7969822184643240591382) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (node (lf 129753983303820) (lf 92369580261406) (lf 129753983303820) (lf 129753983303820)) (node (lf 1663175) (lf 8855401025763917086774) (lf 1663175) (lf 1663175)) (lf 8855504637150434525356)) (node (node (lf 11745222795) (lf 13691543628) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 131953610063926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1071941932995690510) (lf 48934106488855) (lf 48934106488855)) (lf 69827109511223)) (node (node (lf 963857191810515078) (lf 1144008874291871788) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1400987) (lf 954848889352650780) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1062977065811017832) (lf 14832804045) (lf 14832804045)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 6420241635954756255760) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745161) (lf 7527172396562072010796) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 1153040262869221412) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 878287698908119056) (lf 11476787339) (lf 11476787339)) (node (lf 130853629149326) (lf 98967321215016) (lf 130853629149326) (lf 130853629149326)) (node (lf 1679505) (lf 1080981565830070358) (lf 1679505) (lf 1679505)) (lf 16175194287)) (node (node (lf 9731956873) (lf 983107) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 13422755912) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 882795697320525860) (lf 135804116066455) (lf 135804116066455)) (lf 66528440393833)) (node (node (lf 10537312397) (lf 954870335600754742) (lf 10537312397) (lf 10537312397)) (node (lf 4228243487) (lf 7822203200455068467230) (lf 4228243487) (lf 4228243487)) (node (lf 2089183) (lf 7969669054559328321544) (lf 2089183) (lf 2089183)) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3539287) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 810727105817378832) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 8855247898978539700270) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 9076770962947600744504) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95117487743109) (lf 1144021517400522768) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583670313) (lf 112161729380396) (lf 7583670313) (lf 7583670313)) (node (lf 14430134419) (lf 1044920334828765192) (lf 14430134419) (lf 14430134419)) (lf 16175194349)) (node (node (lf 29139004465171) (lf 878296495940796446) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 139652339056726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 17181138982) (lf 66526963769417) (lf 66526963769417)) (lf 16443613405)) (node (node (lf 12953313425) (lf 963886874261880899) (lf 12953313425) (lf 12953313425)) (node (lf 17248559295) (lf 8855401012569777553438) (lf 17248559295) (lf 17248559295)) (node (lf 1876163) (lf 1153029265873731592) (lf 1876163) (lf 1876163)) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3457381) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 1080943083460100112) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 954858784957300782) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 1153056757825585222) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 25840603750411) (lf 11677491246) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691405331) (lf 11677925422) (lf 3691405331) (lf 3691405331)) (node (lf 121510599237781) (lf 1044920335097200652) (lf 121510599237781) (lf 121510599237781)) (lf 2007157)) (node (node (lf 7822230220957683957892) (lf 783720896249823267) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288703145) (lf 7895981168451274506268) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 1107993270875504708) (lf 1810635) (lf 1810635)) (lf 1153061708849987774)) (node (node (lf 1351717) (lf 92368640737296) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 7379481348182792060968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 8707836057283482812428) (lf 7047258149) (lf 7047258149)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 7379409277394614468624) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036103) (lf 6641611587432091074604) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 1153056754604359702) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261111941) (lf 3219847) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154468879) (lf 100066161770526) (lf 3154468879) (lf 3154468879)) (node (lf 1958087) (lf 7822338327135587500096) (lf 1958087) (lf 1958087)) (lf 69826572574823)) (node (node (lf 11745353871) (lf 14227767363) (lf 11745353871) (lf 11745353871)) (node (lf 99517816152213) (lf 112163071557696) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 85222083575828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204310421719)) (node (node (lf 1269787) (lf 900827139535339566) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 6420223629252828135454) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1099008061853302892) (lf 14832738461) (lf 14832738461)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 7822194185559232315408) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 918828888426643500) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 1044936275599491110) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 24740957921293) (lf 878296495001272336) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485289) (lf 112161460944936) (lf 3154485289) (lf 3154485289)) (node (lf 13758963857) (lf 1144031961552978006) (lf 13758963857) (lf 13758963857)) (lf 17114718439)) (node (node (lf 1187981) (lf 17046683715) (lf 1187981) (lf 1187981)) (node (lf 65424767508503) (lf 13690994764) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 1062939682415673380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 66528306077785)) (node (node (lf 1302559) (lf 963875879145463872) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 7527082316872943042590) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 8560027915313891016712) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3440987) (lf 13221798021) (lf 13221798021)) (node (lf 127555698237604) (lf 7379562399781945344016) (lf 127555698237604) (lf 127555698237604)) (node (lf 15638012041) (lf 8855256906177794457646) (lf 15638012041) (lf 15638012041)) (node (lf 1049465172316979368) (lf 1153052358839484472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293049477) (lf 10940039198) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362412049) (lf 131952938975276) (lf 4362412049) (lf 4362412049)) (node (lf 46734814781461) (lf 1107970729612066824) (lf 46734814781461) (lf 46734814781461)) (lf 141303419347177)) (node (node (lf 10182981059645083369476) (lf 819744752982736926) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 16107110512) (lf 1515577) (lf 1515577)) (node (lf 14564376788) (lf 1062950677531951160) (lf 14564376788) (lf 14564376788)) (lf 17181802716)) (node (node (lf 12886196380) (lf 116561319755860) (lf 12886196380) (lf 12886196380)) (node (lf 581699) (lf 9372026940224896368670) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 8560262102494514708488) (lf 1892547) (lf 1892547)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 95667980976156) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052438445024641036) (lf 1080959575597514798) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057873069) (lf 1153049062452035672) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961448974183116652550) (lf 13087703092) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 109963242962996) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 1107970729880502284) (lf 134705007206597) (lf 134705007206597)) (lf 16443662549)) (node (node (lf 47830836371475) (lf 810742501865848876) (lf 47830836371475) (lf 47830836371475)) (node (lf 105565532881064) (lf 8855247889082935050268) (lf 105565532881064) (lf 105565532881064)) (node (lf 1826971) (lf 972886381565771846) (lf 1826971) (lf 1826971)) (lf 17249067201)) (node (node (lf 55528894275589) (lf 100065222246416) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 783718702192640040) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 7969660050658608447502) (lf 7852564517) (lf 7852564517)) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 6420223621556246741008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 8855220876281263800364) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 140748494520356) (lf 7986798663) (lf 7986798663))) (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449600047) (lf 116558836432926) (lf 7449600047) (lf 7449600047)) (node (lf 1958031) (lf 7896161338824648720460) (lf 1958031) (lf 1958031)) (lf 140203907735787)) (node (node (lf 1140973581) (lf 14362894422) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 131954281152576) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 1062934734143586324) (lf 119311441748119) (lf 119311441748119)) (lf 140204310323383)) (node (node (lf 1302683) (lf 954858784151855150) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 9371702681051725103134) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 1099009161364930670) (lf 8523620447) (lf 8523620447)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3539277) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 7084333429808762830864) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512009) (lf 8855401020266358947884) (lf 13490512009) (lf 13490512009)) (node (lf 108807751456828358694338600) (lf 1108004263508508710) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42334217805837) (lf 878307490117713936) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362461225) (lf 131952670539816) (lf 4362461225) (lf 4362461225)) (node (lf 1728595) (lf 698139315229851656) (lf 1728595) (lf 1728595)) (lf 9372026984762366017710)) (node (node (lf 5570224147) (lf 878296495806578716) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 117661971955796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 101165472088102) (lf 53332287348821) (lf 53332287348821)) (lf 13872496543863466033208)) (node (node (lf 10671546511) (lf 1080969471201927232) (lf 10671546511) (lf 10671546511)) (node (lf 12819292319) (lf 8855256897381701435422) (lf 12819292319) (lf 12819292319)) (node (lf 193520556802136) (lf 1044909887320277000) (lf 193520556802136) (lf 193520556802136)) (lf 3277077))) (node (node (node (lf 1543577607) (lf 3440993) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962452104) (lf 7527172381168909221904) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7181279307) (lf 864786792409727022) (lf 7181279307) (lf 7181279307)) (node (lf 7315742795) (lf 1153030369411907652) (lf 7315742795) (lf 7315742795))) (node (node (lf 6346382602072256233604) (lf 11274838056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908652483279650832) (lf 100067235512366) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 64327135043605) (lf 698140415009931276) (lf 64327135043605) (lf 64327135043605)) (lf 1153054011731837160)) (node (node (lf 99516339626117) (lf 918823944785068062) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136297) (lf 6420178592157042720796) (lf 66524279136297) (lf 66524279136297)) (node (lf 761939) (lf 891820488761327684) (lf 761939) (lf 761939)) (lf 14093884496544902529086)) (node (node (lf 1335331) (lf 117655797940291) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 7084324435803647606824) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 9076861008551869251592) (lf 1925283) (lf 1925283)) (lf 3260709))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 109961632350236) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980237) (lf 7896026217641687826484) (lf 13758980237) (lf 13758980237)) (node (lf 16175177957) (lf 1153052360986968152) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956875) (lf 13087719478) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 131953475846196) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117540287063797563540) (lf 738675560569667598) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443547829)) (node (node (lf 100615985488019) (lf 918828892922937388) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 7822284264148849655836) (lf 516123) (lf 516123)) (node (lf 999920077649821850) (lf 1098987171132375110) (lf 999920077649821850) (lf 999920077649821850)) (lf 3162371)) (node (node (lf 99517413531813) (lf 116557896908816) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 7379562412976084877352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 9076861011850404134926) (lf 16443580645) (lf 16443580645)) (lf 3424565))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 99517413499013) (lf 139647641436176) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 9371810772940340330536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 1153040261795479572) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205152082650513412) (lf 3482023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 131951865233436) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 7527136373262611120182) (lf 15906480269) (lf 15906480269)) (node (lf 15906676909) (lf 1153056760375722092) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745239183) (lf 13422362691) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 116560447045686) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 972862741193359374) (lf 1761367) (lf 1761367)) (lf 69827109511283)) (node (node (lf 118209782210711) (lf 1080958479508570156) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 7896125283639350624284) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 1062968269717995608) (lf 6241820749) (lf 6241820749)) (lf 3285391))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 8855193839290336739344) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 7896026213243641315372) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 1153029267752779812) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 10939924496) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 139648580960286) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770662473870) (lf 8855401042256591503444) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 132507192058031)) (node (node (lf 9731956877) (lf 16107044931) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 117661166649416) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415255) (lf 1062934734277804054) (lf 135804250415255) (lf 135804250415255)) (lf 1144050111280234678)) (node (node (lf 10478164998020038606868) (lf 1144009973803499566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 8855211861385427648542) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 7969633025762309292040) (lf 1827031) (lf 1827031)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 7046766601) (lf 9371729694952907980816) (lf 7046766601) (lf 7046766601)) (node (lf 15638012101) (lf 1080958476622889004) (lf 15638012101) (lf 15638012101)) (node (lf 128108608430249) (lf 7969876246530466807864) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95118293049483) (lf 963877532305375248) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583686673) (lf 100067101294636) (lf 7583686673) (lf 7583686673)) (node (lf 16309199059) (lf 882790748243132424) (lf 16309199059) (lf 16309199059)) (lf 1657386792662171752)) (node (node (lf 14161207443) (lf 107212853674012) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 14362083414) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332425) (lf 129752774836262) (lf 53332287332425) (lf 53332287332425)) (lf 17248985325)) (node (node (lf 8191210140077751713934) (lf 112158239719491) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 918821193455861790) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 7305793433487435923464) (lf 1892581) (lf 1892581)) (lf 3473693))) (node (node (node (lf 4764852231) (lf 3195235) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 8855391997673941401616) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 7822338317239982850094) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 9076770970644182138950) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980976582788) (lf 13087637548) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 891797947766325260) (lf 119311307530389) (lf 119311307530389)) (lf 16577880243)) (node (node (lf 954848892909928580) (lf 774711505823563816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719541) (lf 8855193845887406506012) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 1062957274601717828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358953183)) (node (node (lf 1351843) (lf 139651063988344) (lf 1351843) (lf 1351843)) (node (lf 55530505150469) (lf 6641611585233067819048) (lf 55530505150469) (lf 55530505150469)) (node (lf 7315726437) (lf 7969822179145682452492) (lf 7315726437) (lf 7315726437)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 8855139796094808195088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 963862687287787560) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 9076770944255903072278) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 3506553) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062944631225090188) (lf 94568603549726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1958091) (lf 9371909859828724056118) (lf 1958091) (lf 1958091)) (lf 1957999)) (node (node (lf 96217938911367) (lf 13690830915) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 12214796342) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254295) (lf 1107970730014720014) (lf 65426915254295) (lf 65426915254295)) (lf 66528440148023)) (node (node (lf 963870386419851410) (lf 1144021519279570988) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 104465551409306) (lf 9371900838335818137628) (lf 104465551409306) (lf 104465551409306)) (node (lf 1810645) (lf 1071984265065775208) (lf 1810645) (lf 1810645)) (lf 3416479))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 6715389541134645952528) (lf 7046766631) (lf 7046766631)) (node (lf 12101532535098123534404) (lf 7822320301741961707564) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1108016365787996358) (lf 1153049058962374692) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 13624270987) (lf 878288798419763216) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 100066832859176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1974473) (lf 1144031961552781398) (lf 1974473) (lf 1974473)) (lf 17114718443)) (node (node (lf 1187983) (lf 1597560) (lf 1187983) (lf 1187983)) (node (lf 65424767508531) (lf 139651399532616) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571270) (lf 891802896575283236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528440393785)) (node (node (lf 14832345237) (lf 900825483422752832) (lf 14832345237) (lf 14832345237)) (node (lf 8523341871) (lf 7895990176750040891422) (lf 8523341871) (lf 8523341871)) (node (lf 1826975) (lf 738665108229881864) (lf 1826975) (lf 1826975)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 7379517363785671557136) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 7379517380278345973806) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 1153040264211398712) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293082253) (lf 10940022812) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362444817) (lf 116559775957036) (lf 4362444817) (lf 4362444817)) (node (lf 8929188018558074372242) (lf 1062934733338279944) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141303419363561)) (node (node (lf 46731190509587) (lf 783713201077731358) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107986675685277846) (lf 16107044960) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12691900403601495457864) (lf 882806692436803640) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 140753864851676)) (node (node (lf 12953297041) (lf 116554675683395) (lf 12953297041) (lf 12953297041)) (node (lf 17248559289) (lf 963857189729648670) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 7969885227341442498568) (lf 1876131) (lf 1876131)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 86871887822876) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 963865984212058158) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 8707908156658962727000) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603750407) (lf 13087653934) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282405043) (lf 139649654702126) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771141) (lf 1062934733606715404) (lf 134704738771141) (lf 134704738771141)) (lf 66528306159669)) (node (node (lf 954862087519248516) (lf 783720904101576748) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565532897460) (lf 9371720694350722990108) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 140750642249755) (lf 1810587) (lf 1810587)) (lf 1153061708313116862)) (node (node (lf 29140078370853) (lf 94567664025616) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 7895990182247599030312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 9002983962463372509196) (lf 7315693637) (lf 7315693637)) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 8855148803294062952464) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 7084333445201925619756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 828752495148056612) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449468971) (lf 105563719991326) (lf 7449468971) (lf 7449468971)) (node (lf 1630351) (lf 918839885153534016) (lf 1630351) (lf 1630351)) (lf 69826572574767)) (node (node (lf 6420178585566483398790) (lf 14228676692) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573477) (lf 116561118134336) (lf 134702322573477) (lf 134702322573477)) (node (lf 103366625961301253300994070) (lf 882790749048438804) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140204310421687)) (node (node (lf 237595) (lf 918829986595848227) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 7379454321087469649950) (lf 4094074925) (lf 4094074925)) (node (lf 1810589) (lf 1108015258624950299) (lf 1810589) (lf 1810589)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1409392645) (lf 1409392645)) (node (lf 3825541157) (lf 8855211853688846254096) (lf 3825541157) (lf 3825541157)) (node (lf 110514274869385) (lf 8855355984270085161004) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 1107986671322202150) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42333143965709) (lf 783715955024183312) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362461229) (lf 116559507521576) (lf 4362461229) (lf 4362461229)) (node (lf 16174915729) (lf 85221278965768) (lf 16174915729) (lf 16174915729)) (lf 140203773452463)) (node (node (lf 1187977) (lf 17047249022) (lf 1187977) (lf 1187977)) (node (lf 65424633258007) (lf 131955086458956) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061472918) (lf 1071946881670430756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 66528306077753)) (node (node (lf 10551960965571011592206) (lf 105564055797824) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 810734802398773278) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 1153011673687425032) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522833))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127554691563656) (lf 7822284257551779889168) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107668906121) (lf 9371765740242601426990) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110232232) (lf 1153056756886061112) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112710479093893) (lf 10603749406) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583834153) (lf 11543707692) (lf 7583834153) (lf 7583834153)) (node (lf 64327403610181) (lf 140747891343368) (lf 64327403610181) (lf 64327403610181)) (lf 16175177961)) (node (node (lf 99516339626131) (lf 819741998096760862) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 139654083887216) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564376776) (lf 1071957876786708536) (lf 14564376776) (lf 14564376776)) (lf 16376496348)) (node (node (lf 105563720745104) (lf 1144030866671910996) (lf 105563720745104) (lf 105563720745104)) (node (lf 614467) (lf 1144001175227400222) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 9076770936559321677832) (lf 1892515) (lf 1892515)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3359083) (lf 13355835527) (lf 13355835527)) (node (lf 3020201997) (lf 98966515908636) (lf 3020201997) (lf 3020201997)) (node (lf 12249124496039062568972) (lf 95665565466670) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726093) (lf 8781713147352444665944) (lf 15906726093) (lf 15906726093))) (node (node (lf 9961448981879765196810) (lf 12214255651) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16308953267) (lf 112162266251316) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206549) (lf 140747891376140) (lf 134705007206549) (lf 134705007206549)) (lf 16443662517)) (node (node (lf 47830836371463) (lf 819749701120606252) (lf 47830836371463) (lf 47830836371463)) (node (lf 516157) (lf 7084369465202851627036) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1044943975603830854) (lf 1728715) (lf 1728715)) (lf 141304358904001)) (node (node (lf 88253503491431971867082756) (lf 105562780467216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 9371729708147047514152) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 140747018125326) (lf 6778560549) (lf 6778560549)) (lf 3211569)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 6715371526736136437776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 9371729710346070769708) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 7969822192339821985828) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812293645844612) (lf 3441023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468943) (lf 117658348077086) (lf 7449468943) (lf 7449468943)) (node (lf 13624729743) (lf 954875277631717452) (lf 13624729743) (lf 13624729743)) (lf 16175194347)) (node (node (lf 1140973577) (lf 1335392) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025301) (lf 12885884992) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 1071941933398343700) (lf 122610110881991) (lf 122610110881991)) (lf 140204310192311)) (node (node (lf 1269907) (lf 1080959579020197934) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 6420241643651337650206) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 1108016360619688046) (lf 6510338079) (lf 6510338079)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3342675) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999397) (lf 7379481334988652527632) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906183) (lf 963864886311043116) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807751488355205487591464) (lf 140751984590886) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 80999653353768227677749252) (lf 900827137522073616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154452497) (lf 11275272232) (lf 3154452497) (lf 3154452497)) (node (lf 5839167571) (lf 698140414741495816) (lf 5839167571) (lf 5839167571)) (lf 1974385)) (node (node (lf 82814444134824463330082835) (lf 783715955829489692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 14227865684) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882133) (lf 107762541953062) (lf 66526426882133) (lf 66526426882133)) (lf 13872496543862660726840)) (node (node (lf 12819095703) (lf 1144024269602144328) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 7527136360068471586846) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 140746615472136) (lf 843877) (lf 843877)) (lf 3277079))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 7822320286348798918672) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 9371810776238875213870) (lf 5167996939) (lf 5167996939)) (node (lf 109412288176133265261412394) (lf 8560262135479863541828) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7526974222789667537028) (lf 13087604776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161132335144) (lf 105564793733166) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 102762974726248130400632900) (lf 738675560435449868) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986896979)) (node (node (lf 117108525670533) (lf 918841536971112478) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542185) (lf 7526983236581629083676) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 972885277557686299) (lf 761931) (lf 761931)) (lf 14093884496544902398014)) (node (node (lf 303139) (lf 1144031966183538774) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 7527046293573482151976) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 7969633027961332547596) (lf 1990851) (lf 1990851)) (lf 3309861))) (node (node (node (lf 40134926016521) (lf 3244399) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238057828838834188) (lf 112160655638556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 8855401024664405458996) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 1153056759033544792) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387271) (lf 12886237248) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864371) (lf 12080578612) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 85221680922638) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443416757)) (node (node (lf 118208171532435) (lf 918828887084392492) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007679) (lf 864776898415689756) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 1107994370387132486) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 95119098552453) (lf 117657408552976) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 7896071247040891846696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1153052356020912142) (lf 15638241477) (lf 15638241477)) (lf 3359031))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 6420169578360718196752) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 7822338313941447966760) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 9076861015148939018260) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152083120300038) (lf 3252619) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 95119165653132) (lf 10469965852) (lf 95119165653132) (lf 95119165653132)) (node (lf 130305886822541) (lf 7896125297933001785398) (lf 130305886822541) (lf 130305886822541)) (lf 130307497500845)) (node (node (lf 96217938911371) (lf 13423370312) (lf 96217938911371) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 117659958689846) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587207) (lf 1044920335231418382) (lf 48934106587207) (lf 48934106587207)) (lf 69827109511271)) (node (node (lf 118209782145159) (lf 1080971124496269356) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 918820093944234012) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 1071975468972752984) (lf 6241820701) (lf 6241820701)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 756683910288834576) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 819749696624312364) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 1153030367264423972) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 9664225296) (lf 11476770955) (lf 11476770955)) (node (lf 104465350082702) (lf 94569274638376) (lf 104465350082702) (lf 104465350082702)) (node (lf 1679561) (lf 9371909876321398472788) (lf 1679561) (lf 1679561)) (lf 17114734831)) (node (node (lf 9731956877) (lf 16107724912) (lf 9731956877) (lf 9731956877)) (node (lf 1098977826827436180) (lf 13422559304) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 1071941933532561430) (lf 118211661586583) (lf 118211661586583)) (lf 1112522164304265398)) (node (node (lf 10478164998020038606860) (lf 918833285130903604) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 9371720695450234617886) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1152999579059339272) (lf 17114587351) (lf 17114587351)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 6715425569931664982032) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490495625) (lf 7527082325669036064814) (lf 13490495625) (lf 13490495625)) (node (lf 132506789388457) (lf 7969885253729721565240) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112710479093899) (lf 107212048171024) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362444841) (lf 105564659515436) (lf 4362444841) (lf 4362444841)) (node (lf 14295916691) (lf 891797947497889800) (lf 14295916691) (lf 14295916691)) (lf 132507192107241)) (node (node (lf 7748434236364146507923) (lf 1144021518205829148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096552530070) (lf 131955757547606) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 66526963769429) (lf 130852286480422) (lf 66526963769429) (lf 66526963769429)) (lf 17248985309)) (node (node (lf 10671595665) (lf 112163273244748) (lf 10671595665) (lf 10671595665)) (node (lf 1441187619047702584) (lf 9371900839435329765406) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 7969876220142187741192) (lf 1925349) (lf 1925349)) (lf 3490077))) (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 9371900831738748370960) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 7896125293534955274286) (lf 1925323) (lf 1925323)) (node (lf 1071986469458493610) (lf 1153040265150922822) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1171471) (lf 11677319203) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 11677728814) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 972862741059141644) (lf 134704470319301) (lf 134704470319301)) (lf 16309182643)) (node (node (lf 954862087519248530) (lf 783718705078321192) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107974313) (lf 6420241642551826022428) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827037) (lf 1071964473856475204) (lf 1827037) (lf 1827037)) (lf 1153061708850118878)) (node (node (lf 1400995) (lf 85771570872336) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 6715398561528040243240) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 1153022669072302092) (lf 7852597349) (lf 7852597349)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 9371648630159615164432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512007) (lf 9371909852132142661672) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 1153040261929697302) (lf 7449944167) (lf 7449944167))) (node (node (lf 92918464454789) (lf 3539321) (lf 92918464454789) (lf 92918464454789)) (node (lf 129753983254668) (lf 95668115193886) (lf 129753983254668) (lf 129753983254668)) (node (lf 1663119) (lf 1080963973644025910) (lf 1663119) (lf 1663119)) (lf 69826572574827)) (node (node (lf 10671480967) (lf 13691805772) (lf 10671480967) (lf 10671480967)) (node (lf 101716973740197) (lf 139650191573046) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003799) (lf 140747891392526) (lf 65426781003799) (lf 65426781003799)) (lf 69826975260759)) (node (node (lf 963870385950048390) (lf 819750800632234030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 8855401011470265925660) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1099005862830047336) (lf 14832803997) (lf 14832803997)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 7084324422609508073488) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512069) (lf 8855337969871575646252) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 9076861023945032040484) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 756694357259911184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130854635823246) (lf 105564391079976) (lf 130854635823246) (lf 130854635823246)) (node (lf 1646737) (lf 1080981566367072342) (lf 1646737) (lf 1646737)) (lf 140203773485231)) (node (node (lf 9731940489) (lf 17046683683) (lf 9731940489) (lf 9731940489)) (node (lf 31339772698647) (lf 116561923440716) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 972867689868099620) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528440295513)) (node (node (lf 14832345229) (lf 900827140743299136) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 783713203023888414) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 6789140484234552836104) (lf 17114587295) (lf 17114587295)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 7822239221555506102288) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638143177) (lf 7896026214343152943150) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110461608) (lf 1153049060304551992) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583834157) (lf 117659287601196) (lf 7583834157) (lf 7583834157)) (node (lf 1744981) (lf 1071941932593037320) (lf 1744981) (lf 1744981)) (lf 16175194345)) (node (node (lf 29139004465157) (lf 878297595452440606) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107989974287310998) (lf 983136) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441764553) (lf 891813891691561016) (lf 119311441764553) (lf 119311441764553)) (lf 17181868268)) (node (node (lf 105563720745104) (lf 1080980466318344259) (lf 105563720745104) (lf 105563720745104)) (node (lf 140750441922744) (lf 9371909846634584522782) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 8560181037701221892104) (lf 1925351) (lf 1925351)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 92369446043676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 8855401021365870575662) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 8781695132953935151192) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81604190059559036492267526) (lf 12080930868) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 1071941932861472780) (lf 119311307415701) (lf 119311307415701)) (lf 66528306044981)) (node (node (lf 1237015) (lf 783720897659125804) (lf 1237015) (lf 1237015)) (node (lf 101717040857256) (lf 7895990175650529263644) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827027) (lf 140750642962500) (lf 1827027) (lf 1827027)) (lf 1148553160883421374)) (node (node (lf 29140078338053) (lf 95667175669776) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747322053) (lf 783718700582027304) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1153040261258608652) (lf 7315693605) (lf 7315693605)) (lf 3391789)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 9371657637358869921808) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1646665) (lf 7527055302971760164908) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 972867685371396132) (lf 7449927751) (lf 7449927751))) (node (node (lf 756683911430455428) (lf 3359103) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154436111) (lf 109961766567966) (lf 3154436111) (lf 3154436111)) (node (lf 1958111) (lf 1080969471202164800) (lf 1958111) (lf 1958111)) (lf 69826438324271)) (node (node (lf 1187857) (lf 14362632278) (lf 1187857) (lf 1187857)) (node (lf 134702322573461) (lf 117660629778496) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 891797948303196180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135805995245751)) (node (node (lf 253979) (lf 918829986596020270) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 7527028273677414498334) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1108015261108060268) (lf 1826911) (lf 1826911)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 3391821) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 9371720687753653223440) (lf 2751766537) (lf 2751766537)) (node (lf 14564270279) (lf 7896161321232462676012) (lf 14564270279) (lf 14564270279)) (node (lf 108807751488355205487820840) (lf 140749836845094) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42334217707533) (lf 878297594512916496) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154485265) (lf 117659019165736) (lf 3154485265) (lf 3154485265)) (node (lf 16174882961) (lf 698134917183275016) (lf 16174882961) (lf 16174882961)) (lf 16040911023)) (node (node (lf 1204243) (lf 878288799225069596) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 13691191372) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 1098968479434702884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66527500640313)) (node (node (lf 10551960982613777399830) (lf 107215269396544) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 7896026205547059920926) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818524) (lf 828737101985267720) (lf 193520556818524) (lf 193520556818524)) (lf 3424531))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 1044936279962452104) (lf 8855301925681393827856) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262138234951729288) (lf 7379562416274619760686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992018976014504) (lf 7969885260326791331908) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112711552835717) (lf 13087522846) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583637521) (lf 139649520484396) (lf 7583637521) (lf 7583637521)) (node (lf 48933972254741) (lf 698136016963354636) (lf 48933972254741) (lf 48933972254741)) (lf 17248952557)) (node (node (lf 117108525670547) (lf 878301993499017246) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136309) (lf 17046683768) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564360392) (lf 140749836845083) (lf 14564360392) (lf 14564360392)) (lf 2089087)) (node (node (lf 12886196368) (lf 117660831187030) (lf 12886196368) (lf 12886196368)) (node (lf 680003) (lf 6420241649148895789096) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1153040260990173192) (lf 1990891) (lf 1990891)) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 100066027552796) (lf 7315234853) (lf 7315234853)) (node (lf 12249124504285601153036) (lf 1144009971320225838) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726061) (lf 9076861052532334362712) (lf 15906726061) (lf 15906726061))) (node (node (lf 9961448981879765196806) (lf 12215148598) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8929043885775664726162) (lf 117659824472116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 698139315632504846) (lf 134704470204565) (lf 134704470204565)) (lf 134706483601589)) (node (node (lf 47832447049751) (lf 900827139401121836) (lf 47832447049751) (lf 47832447049751)) (node (lf 499739) (lf 819740902141902876) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 1062958374113345606) (lf 1728667) (lf 1728667)) (lf 17248952513)) (node (node (lf 88255274378863047984037892) (lf 109960827043856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 7896026211044618059816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678076773038304034852) (lf 7969822180245194080270) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3244337)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 7084306408210998558736) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 7527082324569524437036) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 8560118002699601379364) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812294115631238) (lf 3506559) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 25841409253391) (lf 10603986974) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681615) (lf 954875279242330188) (lf 16040681615) (lf 16040681615)) (lf 132507192090799)) (node (node (lf 1140957193) (lf 786499) (lf 1140957193) (lf 1140957193)) (node (lf 134702322458773) (lf 139650862661696) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 85222217793558) (lf 122610110881943) (lf 122610110881943)) (lf 135805189939383)) (node (node (lf 1269899) (lf 1080971124630487086) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 7527046288075924013086) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 140753461534830) (lf 8523604055) (lf 8523604055)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 7527055287578597376016) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 9371909854331165917228) (lf 119310502125705) (lf 119310502125705)) (node (lf 108807751488355205353373736) (lf 140753058463782) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000833945388945089052676) (lf 918813493921603600) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583686697) (lf 139649252048936) (lf 7583686697) (lf 7583686697)) (node (lf 5704933395) (lf 738675560167014408) (lf 5704933395) (lf 5704933395)) (lf 7584211053)) (node (node (lf 10134659219) (lf 878297595318222876) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 131955623329876) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 108862053597222) (lf 53332287348809) (lf 53332287348809)) (lf 13872496542763149099064)) (node (node (lf 14966579351) (lf 954875276826345539) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 864777997927317534) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 7969822176946659196936) (lf 876645) (lf 876645)) (lf 3375389))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 3154485291) (lf 900799098364952592) (lf 3154485291) (lf 3154485291)) (node (lf 12175328511995280900106) (lf 8855337970971087274030) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040960235) (lf 1153040265016705092) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046280383705464964) (lf 11543085091) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124825265393434640) (lf 109962840309806) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 102762089264516544363790356) (lf 85221546704908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577896691)) (node (node (lf 117110136348821) (lf 1080950779504255006) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023605) (lf 711654509474201628) (lf 66524816023605) (lf 66524816023605)) (node (lf 778323) (lf 972885282054144068) (lf 778323) (lf 778323)) (lf 14093884496544365527102)) (node (node (lf 319523) (lf 131954482479200) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 7895981175048344272936) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1152999579327774732) (lf 1990819) (lf 1990819)) (lf 3326245))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 116558702215196) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 963869284357554228) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 9076861061328427384936) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731956871) (lf 12885450816) (lf 9731956871) (lf 9731956871)) (node (lf 31339638464533) (lf 139650057355316) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 828747553117241358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 134705544077493)) (node (node (lf 118209782145171) (lf 918841537910636588) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558540946620442) (lf 7822320292945868685340) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 140750777180230) (lf 6510321749) (lf 6510321749)) (lf 3219847)) (node (node (lf 125905692598437) (lf 9664462864) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 864783493874843688) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 972858889278373908) (lf 15638241445) (lf 15638241445)) (lf 3408183))))) (node (node (node (node (node (lf 155659) (lf 3440955) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 6715317483540607893520) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504384708614) (lf 8855355982071061905448) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 1153052356423565332) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205152083120300036) (lf 3424633) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 129753983303844) (lf 139648446742556) (lf 129753983303844) (lf 129753983303844)) (node (lf 8707854107422429315212) (lf 918834387595395126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906480301)) (node (node (lf 10671480971) (lf 13690830883) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593337380) (lf 12214599734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 1062934733740933134) (lf 65426915254343) (lf 65426915254343)) (lf 69827109511255)) (node (node (lf 819742003734659206) (lf 94568939716652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466523) (lf 9371864809538799108124) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 140751984877656) (lf 6241755165) (lf 6241755165)) (lf 3326211))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 9371702673355143708688) (lf 3825541159) (lf 3825541159)) (node (lf 57729259970569) (lf 9371765739143089799212) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 8560262117887677497380) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 130854635823274) (lf 95668786282536) (lf 130854635823274) (lf 130854635823274)) (node (lf 1974477) (lf 9372026969911710318676) (lf 1974477) (lf 1974477)) (lf 140203907735727)) (node (node (lf 9731956873) (lf 1335416) (lf 9731956873) (lf 9731956873)) (node (lf 1098979476296204436) (lf 131954818023496) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804116164759) (lf 90170355662884) (lf 135804116164759) (lf 135804116164759)) (lf 1144050110474928310)) (node (node (lf 85837127663780156267462668) (lf 1080962874132160564) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341879) (lf 7379481342685233922078) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 1153002877594271752) (lf 14967038111) (lf 14967038111)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 7084360451406527102992) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 7896017207143898185774) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 8560262128882793775160) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552835723) (lf 1080971122617221136) (lf 112711552835723) (lf 112711552835723)) (node (lf 3020234769) (lf 109962706092076) (lf 3020234769) (lf 3020234769)) (node (lf 16309215443) (lf 972862740790706184) (lf 16309215443) (lf 16309215443)) (lf 141303419363565)) (node (node (lf 1220629) (lf 774706001822973982) (lf 1220629) (lf 1220629)) (node (lf 1107989974287311026) (lf 14362280022) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 66526426865737) (lf 134150821412902) (lf 66526426865737) (lf 66526426865737)) (lf 17248919773)) (node (node (lf 12953313437) (lf 1144026466477916236) (lf 12953313437) (lf 12953313437)) (node (lf 12953575609) (lf 963857188119035934) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 8560172030501967134728) (lf 1990885) (lf 1990885)) (lf 3522845))) (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 8855401004873196158992) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 8855355985369596788782) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 9076861042636729712710) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 11678277678) (lf 25840603766799) (lf 25840603766799)) (node (lf 3557187603) (lf 131953073193006) (lf 3557187603) (lf 3557187603)) (node (lf 134705007239381) (lf 972854493581082636) (lf 134705007239381) (lf 134705007239381)) (lf 1108019665060905138)) (node (node (lf 954862087049461892) (lf 819747502097350696) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719529) (lf 7527046286976412385308) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810643) (lf 1098986071620747332) (lf 1810643) (lf 1810643)) (lf 1153061708850118846)) (node (node (lf 1466531) (lf 86871082516496) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 7084333443002902364200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 7969876222341210996748) (lf 7047258181) (lf 7047258181)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 6420178585559972954128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 1080956277062631464) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 9076861016248450646038) (lf 7986815079) (lf 7986815079))) (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 1827015) (lf 1144014369366736950) (lf 1827015) (lf 1827015)) (lf 62129856929839)) (node (node (lf 11745222791) (lf 14228414548) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025331) (lf 109964048269376) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426780905495) (lf 738675560972320788) (lf 65426780905495) (lf 65426780905495)) (lf 69826975031351)) (node (node (lf 963870386419851398) (lf 864786796906020910) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575917) (lf 963856090218020892) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 1071986464089030764) (lf 1810637) (lf 1810637)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 7527046280379342618640) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502125765) (lf 7896125292435443646508) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 972878680487821350) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 774708755769425936) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 109962437656616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1974417) (lf 9372026971011221946454) (lf 1974417) (lf 1974417)) (lf 16040943791)) (node (node (lf 9731940489) (lf 17046986878) (lf 9731940489) (lf 9731940489)) (node (lf 65424767508519) (lf 117661435084876) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 1044925283906158628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 66528440164409)) (node (node (lf 990878240020267148) (lf 954868679756505152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 8855220868584682405918) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 7969732104954111623176) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 101166412497032) (lf 819734305072136208) (lf 101166412497032) (lf 101166412497032)) (node (lf 14564270217) (lf 819750796135940142) (lf 14564270217) (lf 14564270217)) (node (lf 8855486620552901755048) (lf 9076861034940148318264) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552868493) (lf 13087506460) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583670289) (lf 11543511084) (lf 7583670289) (lf 7583670289)) (node (lf 64327135158341) (lf 1098963530357309448) (lf 64327135158341) (lf 64327135158341)) (lf 17248952559)) (node (node (lf 46732801187861) (lf 810734798842003486) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161174) (lf 17046683744) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311374647496) (lf 1044936279022436408) (lf 119311374647496) (lf 119311374647496)) (lf 17181868252)) (node (node (lf 10604478608) (lf 116556286296131) (lf 10604478608) (lf 10604478608)) (node (lf 565315) (lf 1080950780041494558) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1153030365385375752) (lf 1990887) (lf 1990887)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153092) (lf 9371909855430677545006) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177963) (lf 9076843038133824847960) (lf 16175177963) (lf 16175177963))) (node (node (lf 9961376916589078724614) (lf 12080144436) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308936883) (lf 105565196386356) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771093) (lf 1098963530625744908) (lf 134704738771093) (lf 134704738771093)) (lf 66528305913909)) (node (node (lf 30238650327059) (lf 878297596391964716) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565532897448) (lf 8855220867485170778140) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827019) (lf 140750642700356) (lf 1827019) (lf 1827019)) (lf 17249067249)) (node (node (lf 55528894341157) (lf 98965710602256) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 8855220874082240544808) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 9076861010750892507148) (lf 7852564549) (lf 7852564549)) (lf 3457325)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 6346436645261274316816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 7895990184446622285868) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 1044925280483065892) (lf 7449927719) (lf 7449927719))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 112160789856286) (lf 7449468967) (lf 7449468967)) (node (lf 1826959) (lf 8855355999663247949896) (lf 1826959) (lf 1826959)) (lf 13503521126143666995246)) (node (node (lf 9346855575561) (lf 14362001475) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 12885688384) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1044920335634071572) (lf 119311441748167) (lf 119311441748167)) (lf 140204310323415)) (node (node (lf 1286299) (lf 918841538044854318) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 8855193846986918133790) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1108015258960576620) (lf 6510338135) (lf 6510338135)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 7046766629) (lf 6715398548333900709904) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 9371900847131911159852) (lf 15638012103) (lf 15638012103)) (node (lf 108807456308923179341512744) (lf 1044953867785797670) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 42333143932933) (lf 810727102260609040) (lf 42333143932933) (lf 42333143932933)) (node (lf 7583686701) (lf 11275075624) (lf 7583686701) (lf 7583686701)) (node (lf 131955087179920) (lf 698136016694919176) (lf 131955087179920) (lf 131955087179920)) (lf 17114718383)) (node (node (lf 1543675923) (lf 774708756574732316) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 139651667968076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 140748495478820) (lf 1777753) (lf 1777753)) (lf 13872496543863466164312)) (node (node (lf 10551960982613777399822) (lf 1080969474624847936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 819742000042917918) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818520) (lf 972852292208607240) (lf 193520556818520) (lf 193520556818520)) (lf 3195157))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 127555698237576) (lf 864770301345923088) (lf 127555698237576) (lf 127555698237576)) (node (lf 1663051) (lf 7896071250339426730030) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 8560181070686570725444) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 11275624488) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583834129) (lf 98967723868206) (lf 7583834129) (lf 7583834129)) (node (lf 64327403610133) (lf 698139315498287116) (lf 64327403610133) (lf 64327403610133)) (lf 17248952553)) (node (node (lf 117110136283283) (lf 900827138461597726) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023607) (lf 6198817663272125448220) (lf 66524816023607) (lf 66524816023607)) (node (lf 778333) (lf 891820483057057819) (lf 778333) (lf 778333)) (lf 14093884496544902529118)) (node (node (lf 12886179984) (lf 1080981571400237142) (lf 12886179984) (lf 12886179984)) (node (lf 1614019) (lf 6641602578033813061672) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1153049057083326472) (lf 1925315) (lf 1925315)) (lf 3227941))) (node (node (node (lf 891795199122014343) (lf 3309933) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 7315234829) (lf 105563585773596) (lf 7315234829) (lf 7315234829)) (node (lf 12249124504285601103884) (lf 1080959576134516782) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307900154029) (lf 9076870059731589120088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387275) (lf 12214362166) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 12080382004) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 698140415144149006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443547861)) (node (node (lf 10256777044238822162438) (lf 918828887084204067) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1007677) (lf 9371765730346996776988) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 1071965573368102982) (lf 1663131) (lf 1663131)) (lf 141304291786944)) (node (node (lf 88255274414891845003001860) (lf 112159850332176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 819747499211669544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1153040261392826382) (lf 15906709733) (lf 15906709733)) (lf 3391797)))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 7379454313390888255504) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964745) (lf 7822230229749414133804) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 9076626836764408348708) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812294115631236) (lf 3539327) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 34637770711055) (lf 131951999451166) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966907023) (lf 963882478497087564) (lf 14966907023) (lf 14966907023)) (lf 140203907735783)) (node (node (lf 1224988445433233416) (lf 1597536) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 828761849185206420) (lf 112163608428616) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415303) (lf 882790749182656534) (lf 135804250415303) (lf 135804250415303)) (lf 1144050111280365782)) (node (node (lf 1286173) (lf 95668451344430) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 7895981169550786134046) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 7969624018563054534664) (lf 6376054815) (lf 6376054815)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 3825541129) (lf 8855220860888101011472) (lf 3825541129) (lf 3825541129)) (node (lf 128106595147913) (lf 1080958476085887020) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 1108015258624950310) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017446539126980612) (lf 918841536031588368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362461201) (lf 95669054717996) (lf 4362461201) (lf 4362461201)) (node (lf 102158438002440724053245970) (lf 85221278269448) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7584211049)) (node (node (lf 12013707411) (lf 900827138327379996) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 14228062292) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769431) (lf 118757658394662) (lf 66526963769431) (lf 66526963769431)) (lf 1040507)) (node (node (lf 12819095695) (lf 954875284275494988) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 7822338308443889827870) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 8560117987306438590472) (lf 843843) (lf 843843)) (lf 3391773))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 7181033515) (lf 9371846788543219826704) (lf 7181033515) (lf 7181033515)) (node (lf 1679563) (lf 900815591039369262) (lf 1679563) (lf 1679563)) (node (lf 15906726091) (lf 9076861041537218084932) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980976582794) (lf 11544059948) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11216124835161132302352) (lf 112161863598126) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 102762974726248130400632852) (lf 828747552983023628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662547)) (node (node (lf 117110136283269) (lf 107212987891742) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279119913) (lf 8855148809891132719132) (lf 66524279119913) (lf 66524279119913)) (node (lf 778315) (lf 972885279906660420) (lf 778315) (lf 778315)) (lf 115457101795695841518534718)) (node (node (lf 352291) (lf 131954482544752) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 774711501327269928) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 7969660049559096819724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407))) (node (node (node (lf 9740205138888510980100) (lf 3342703) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 117658213859356) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906480325) (lf 9371909858729212428340) (lf 15906480325) (lf 15906480325)) (node (lf 16175177901) (lf 9076870070726705397868) (lf 16175177901) (lf 16175177901))) (node (node (lf 96217938927759) (lf 13087801408) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 105565330604086) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 882790748645785614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1103514964915290292)) (node (node (lf 100615985488007) (lf 954857684640227372) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 8855337961075482624028) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 140750776918086) (lf 6510321741) (lf 6510321741)) (lf 3227907)) (node (node (lf 99517145063557) (lf 131951059927056) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 8855301938875533361192) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 140747420778516) (lf 16443613413) (lf 16443613413)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p33464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e92401c89710060df27f3c1dd02360a540428f3b04253dce7b98fa383ba08a47d14fe58dba1c7a7f1c5f70cba1b143444fe19ef603c27efc4ef0aa91406020809489fb13f42b385009f8f01a47e343fb87ae0fea7eec4031fb703c43d588268adf15cc2b7852a9fb311b47ebc27715913f5601f812d01291fc63f887de9fa700fc09680969fa30cb410c4fcf8ae614aa7dec3d700963ef27e6c36903993f2e18d84ef0dfd3f261a0836e9f8f18647c9832f83ba0cba336c6570cd93f1618d81649f8706a406d4f798c460f6421d8f789f8313142bc479d87a20cd43ce8fa71f273e4c4154fbf80ba020a7dec48507f13eee2d185789f373e6c7a1451f87b2188421d851e9f7318542014fb780ba100a7dac05d0c313ece370838a9f6316a43b648639122218c2e04faf89ea0c6c37f432f8c360cba043c65d0d1102160428001010d3eb6281832903193e961eb8fa49f5718747974f3584d60e2a40dcf3510353ea60188f889f4b013c7d24fa783ba187410c4fa5888e0fea79ec1dd065a3cf40424fa3852a085a7d0c1a9008e3c3a30cc3d10c32141c2024f9f8016006c30284eb07f53e7679380829f37208c447879701053e6627681629f2f3b0c4124f958636059a7c9c8530fcd3e4631287611ea214762ea86b88a33147428c85789f1f18e47c6c4031e4221aa7c5c297042d3e261e785ef09a60fa2793c79f101a20b4201453387b210cc79345318a6215b42994f87898214ba7c2c4d507d13e0e2aa84090aa13ca630284eb1e513a4e1eb8e929f03011c0d48f4c8f3b18642878404869b214c3ce409b80da026a1a5c34b06fe0d32090c03f02421c9a7bfc5f90ca13c5e0ed8f169efb06340c5800f0202025a7bdc7e30f5722143d54f798a42104a7bbc00f0016061a7bac00b03113dce79d808290fb077409b832d043205dc3f287bb90fa1eea7b8c24d08a602727b7c1950e7e16641d6875b1d1206d27b6c5a3081214aa7b5c5a90d4a1d92763c3bf1d8d3da622185fb0c95063e2b283bb0ed1062e0c7801703153d9e1ad8afb06c22bba3f7c8830fdd3d9630886389ec71824107433f82f20504192836a86770cfc19d838a9ec30edc1a24f5f827a06227aec5c30b8a1ae2438c80d10e109e64478823080507d60ed803504f207d27adc13d02cd3d660ae83229eaf028c089472781460372391c7230b9e1c9a7aac3b11d95227e44f880b86fa205c40547ff91121ffa7a9c70b0e0e2c327a8c6250ec21c827a7c287051a099406d4f4d8146036a7a5c19d032e036a7a4c4c30dcd3d1e0f28265004d3cbe02e8f2e865f0cbc10c4f458032177a7a1c61d08070f442014f4185d60e2a79fc38905093cf610c8f3b902a1e5a79cc06b1e253cde04087d58faa3cd644887988feb22143fa4f338c6e085c798c81510d51fc644787f09e5f0f4420180811e5b208c44787969e57098c152483f911220fa794c3d708923c9e02283fa9e4b111c3254f238c3e19323c5c78b10ae16ca443c39107891e363c6888687cf0f3c1f34f21911e208a78fc1db03e93c7603680969e3708fc4f44f198dbe15e278bc2fd0bd200e40fb4f158bce108c31c4f1384c602a40894f118df61d3a787c13d02c5038e2d683c10ed5037e06f800d01c53c362d2871b0ed13c2e37b86f10bbd156e39f87070ead11de42e885f102511ce239855b08ed3c261da876a9e0f145475e87cc8efb163c3a8416b8e9e1d4436e85ff0bbd05960b2800f02d5027e0f180430c0e0c64123820c813b027c005809c8ef7013c1fb447980121df43bd40a7814e11e406e4f058b6a1d74781c89510a93c061df876c9dff1afc306863a9dfb17a40fa4edb87b23b6a77dc3bb0ecd3be627785508a3f147c20944f189ca13c42bc4ef785e60e2a77ac2eb068d212e02781668f07223c435454b8f06212c2a541af832e06ba779c13d03193bbe1eb8eee9de30f5c0f18051004d3bbe1fe84a507f521e62c485788f6f22443db4525911e21e2247c489091e14942bc4eed9a1215e2775cee510d93ba6304805107f1207e429881e9dcf06e40c3801d02253b9644887d49dc71b743924edb8a4210d420947dd827e0e2a3c4c7890fb902b60ce80ac9da7124c76d47c99da61f22770c68b05551e563e487951dbf21542da4edd8c061a2276dc49105553b660a081869daf04f40c34ed582220aaa769c89710a93b460ad8155004d3b3e1c586e30e493b360888ecb84c60aaa764c58909f13b1e2d486b70ed53b1640e87a5910a1e923dcc87d0f7121d644288749d87224440d4ec190aa210e44b88429d7f1efc42b47ed91261fb2423c85f108d3af63c688449d772a8c58e81c7150d3ae640f88530fb53ade2c784869d6b1fe444487c09d67206c448886c9d63098c15346558c42192a329c6530b861952440c6250e411e3e3c788809d5f0d3c1c282ae9d5b07940f3838a9d57098c1444ea98d0e1d4a753c8110f7f224c3df4ea583f20a123fbc8930fed3a8e1ed83dd0af13a8629d84bb09bd3a7e25d85149d3b0c3474c4e9b85d63a66131838a9d2f1c2c74ac2e506713a4e30283fa9d231f4c40ac88f0fbd1e4e3c988149d1f04f40134e8d901e3a2e44b87c89d1322743e7c85f0f9d225644b88948f8b225444b880e8f231e443e24e87832616041c881a28b7306542cd839f036916de2dc85570b6d3a1633283890af1) (ReplayFast.packedGroup 6 0x383c83e8df900d6420420a843920ee11442808e671cbe39f470280670a1200dc308863d1f09420620a8e0f1cea087421c8451088a399c2988e7d1cbe019c2848611006e179c202882510563b0c43783e90c7215145a1507f8872399a83ed07d0232383c73a84391cce14c481d507d823202bc73a907d0a6201bc04b80431c5a0a3413989eaa0fb27d44fd8541140141ee1268e4ea0f30acc4f55077808a111404c48298c12082a2a5c54b105141d67f48fd100da383a839c4911cfd41c62d1852aa0df14dc0b683ff0a62142471f8e4f06960cb4582506d808602523ecc06b012d1ee63dc87d8a06301941969030a0d7105404b50698926399a833ceb31c0941962508e7ea04b00f41f481f7099a4092831c6130462085a773c61d00d20a5c77343e580760f92274c02702f2044a271c4e909c54186266905f85ee05927c5c0671f1541761d783cc8d2f16cc3f588568b7b16f434b4fdb80c63ee414d8fdaa0b70bac18f505985e63d2282bc26b0bbd03d622f84671f8503ce07a800501e51a5e14d8696a0ab13d41fe50538c22179c7c750518b56070a827c663014a09b2826cb510a7e2d12762c5eb014200dc13b80bf1d8a0f9a825c61304562242824c61f0bee1b1432643e589aa0f92823c5f90c421932822c3bb0715410e0cf81cea08301b404a503f833e075a81ec31b09ed40ee28489faa07314fc4fd50378352059281ac6dd202140ce7908f42a063179c39a8218a05f055c0a245ef8bde0fa2439c7df0fc616f4439502d89da0fea815c5e70fbd40262d583b90385400e14a82169107187414a88828eff1dfc0784891852a22427fdc2ed02893f9e365864a9f4718847f24889911238741158e129f2f16ec1f3477f8f561dfa31ecf97080918ee31e85bb0c753a4e27a8e929efb16b40e1446388c602b27bdcd2b0af13abe1db8eae964714fc5914f6780c20a5430982169e7b179c31b4f3380c20a5410b8f7b01e93c962fb864a9dfb018c4494ee7911e3d0a44bc60107f1224e7a1861d052a223a448c0f11ef6085a447c82d0fd2085a444c241044e385a441cfe1043521ee3dc800890e721ec34b48698c46104a19fc13d067d050e751814290cf08a47f3486580e23df242fc22d1e791f7e30987de90bb01c4773485387ae40aa427c41d2011213602b90028cdb1af4336483b80b63e8a3cec0690f3920de1e18f66906b076c77e455b8b3a156a419c5fb1e49068e0c981a2836f06540db41f383b607ca0fbc1db03ed06960c981a4834f064c0d341a1832606821f2c3cf07c90fae1e783ea836b06540da41b3832a06ca10dc1dd0435084e0ee8212880b0f44202421783ba085a10ac1dd04291d6639f87588ebf1cfc3af475b8e7e1d6a3abc73f0ead101e1e884068ebb1cfc3ae481788463cca400c81710011f4640b87d08f8f205c3e347b3902e1eca406c85f10b91e1e40687868f5f20343d7479f901a1e7a3c2c8530f0920ae429882a8f5b214c3d645f5910617d2418c883106d20be44188308f63220c3d8413b911204ea404c889105d1fe644487f88fd7224c3f5478191261e02403c8931069196e44b865a8ac7225c2b147fb912e1fea130c89104c11e8e44887a288bb223c22e4779911e1de232dc8730cb517d643485f48b83219c2e0480590ca17022b1c84d0ac51fae4278562897f20ec25f445d906611721bec80906f91ed6403837c8f0320141be42618fd6098209dc7b5027500263c080088eff1dfc00447798ef200223c2c78500111e1e3c380089f73018c7dc4fa780d23e9a7dac41f1f693d8e0f18f6283eb17b40fa4f4380d23d0a78bc23b1e2d1dee1eb877a9db701d476d414583360512136c1e504d9083e0f1820e841b078c106420983c60822105c1e304150fde1eb83f687fb0f5c1fe441387b2104a17ac1e705e9132e1ee84ca838706640e143f987ae0fe21fac3d707e93fce2d48ffa8c5318a47f94f0d87763c32774c3d71dd13aa62c78ea8a05712041fc5029870a0e041a3501d898214aa279c1ab09e63c3a759c4231d653b8e1a08ee28433184c0ee901d04313e5609e8f949f0b108c7c25027814203c2799c03b1f091f7e1158f328f0718443ef87831ec93ef63008fbc9d370edc74d502585ee059a3f4c80d0fd1408e3b087229fa308bc7e84823877a07523efc1dd07a21f7c41182191f5a1012808c62520213cce0ee82970d7e3cca810c0450892026a80fc6250cba177a759c03b1e2a3acc7c2501d9e6218e280dcf8d0c6d40662b98534a02f136c80ac857107b224c41e4f85879e179c7c24f8b87a23e2a0a1cf190af2050c26543e9879e0fa2809c1dd04313f460ee86131fa140463b0871ea01f045c040500d8c22100a805c1a902c140262f287311ec9401e0168082a00b04240134f8b8a121012428c1dd1f1521162888563108a222442850038c263e8a800c5e70c1a1afc31b478b8f1620f27d7c6dd0c0a3eba7ffc281071521c63cf88710c6d3ff6438879e9ff71adc7804f7980ea3de27fcc7df111e3fde3cb807c89c7138c2bc4ff5893e15e27f9c3d900ea14a42094ff1823601f243ec06510f9001e00380f09e0b16647824fef8a862cfa0e6c3c30399221607887a7911e1e9a43dc88510f519b613b85eb08da19b27f6c7f105b921fe34b87e9101a21fa7d2c5fb1f493fae0dc81889fd3011404b4fa589da)) (q (ReplayFast.packedGroup 6 0x40cc3cb424d80023764126841b0096397a3f2c2a10c6b020479d8216887b20ac2014301892637e217fc6230876194217ec8850f2d09360008dd9082a106c7e0409b800237641148e3e80733cb403f40018002026c01c84531cfa08ac71f409b80720874126812d013900e6000824d0072399c037843d1fa500e601c861d1c7d00e612680010136393c01c8e7d025a3dc201cc24d007e000404d8e4f05fa00540358e3f1bf23d9c3f08ee5089e04bc04e82471c5a0bfc20c8e5f09020fdc06e84ed04de381401c883485ff000417e8e3f00d637e47b3844f0fce20ac02a830108090bf617f824d8c6a087404d8e4f1c7e0bf47078065049a39f430982471c5a37bc01a8273106a1f4c40a90031bf2085c14b87e48c6b0004224c44f080d0bf6000844f1bde0bf4203c13301390bf604d8e4f043a091c1268e2d1cfa38fc2f48613042a1f4c40a8f671bf2000422781290c6a41a204dce3f044e000404d845305fa36542248df900c2400c3f3882b0aa6155428185a3080e399c7bc84891c1e138c43e8e04889338fc11380010136114c17e84930932399c73f8069052e085c3f3882b080e0c062818552813738fc04d8e7d00021ccc7408f291cbe0904180805500de01ac7338df90832224a180c09b1cfa00043998e811e52397c7c7824105fe37bc1808e67083201a43ef8e7f0932224c6fc430184820bf42498df900c23ae217fc001089e3f4a17ec2fd1c7d026e71f809b05fb187430b90731ccd026e04d82fc842b00d41398f1e8137000404d8e2d0be217cc78b409b842a39f471f822706a20004125809b1c1e0d2c1968bf685fb085473e8e3f044e0d444328e0f06960cb422487e11dca0bf4716824b17ed0bf610a8e7d1c7e089c00082fd1cbe3ca47d28e811c0a0c0444742fd9c7e089c000803d05fa07dc78f8e0505ee0bfc1398e811bde13bc81b4865842a39f471f822700023de4733806910ca37e480187e11dca3e5472f809b1c5a0bf401e8e0503ee010409e82f705fe059c2778e8085fb00ec17e81f68137114c021824b01353e5610a8e7d1c7e089c0008f291f4a40847408e0504960c04716888f807207da432c2151cfa00047bc8e6708a638fc11381270c6b01a403680970052010c01f8e2d1bde09cc78f87d3102a3c847d3832910ca14ce2818406889301941969012842b38fc11380010c261124733843d0a663e3c31a886b102a3d9c4478df900ca12847078e7f0a420a5c10a832910c93e3e00085e70bca3c5e72f8f291d01223e3098f67042e37e414b9064889338fc3098227000201a44478e5f1e52112474085e502663fa483a806b102a37e443586350d7612dc2408def1d73028408c8890911f38fc0348613044e179c20c8f8e8f1304cc04b47838c0e0832225c5fd041510fe772886d0c6d0006099800080cf13047dd40019cea019c21f8e67111e3f9c716800100520114020803f1cbe38146f7841709aa09cc75c400180ce01b48358e7500ce10fc7338fe7000239f4716806d089617cc3c1444b800239f4716888f00da112c78b8f951cbe04f401e8e051f5a20843c481f705fa41ec04a444b800239f471682f708953eb626a83e88897223c0368097089638fc72f803d03ee40cc3e94f95911e01b47ca87e1104a38fc034861d1f4e3eb42024f9580da3b0c7ca87838f06397a7cac03d07d2133426a81671c093c5e03687838896025a000ce2d111e184420e85e91f2a1e0c72787350c7221b44358ec31dca3c8478b8e05027a409472f800105ee0bfc0b384f51d0100060fb800108053e560148045008200fc72f8e051bde13541398fd08f0717a420e8611111e01b404b8e3f00d21e0c3988e811f2a111472f4f95a062133426a8f951c0940c601e85e91fa20fa440c8ec3102a21b410b82b70c6d1e0e034841d0c22223c03684450f06397c09e90669fcf10fc73380671cea010c7f38e7d2062393c1239040a06338fc0218735083a223c03680692062381409e80970f0611142f38e5ea063010c3088735111e01b47598e5f088a025a7f3c04300ce092c820488f843a223c71680432081223e10f8e3e887f39d44478029008a010c020803f1cbe38b47028def09aa09cc21f8fe704e617cc75c8f1f20ee1f5c3ed8df90fea207c248811907d639fc234829b05ba1aec25b4fd1846e108c75c443f882a10fc75c82371cf9223e03384391e3914ce35f9072826b06a40e74067826a399c21c81351cce01bc033849f1bdd04d670781351bf2019c6f78e750a6638fc284805f007e0a5430e888f1cfa3f4441687e920063f9e10e809c9fa3142420284171f83397c2fd8852911f187420e822b111e1012299ce0f0a1237e402f841508a239f43088405105a1fa471f822b200504d60338def007e01ac04a80671bde383c73a85331c7e105483f8065026a38b4837824d1cfa17a43ef87e5893239fa299c0671bde01ac24fc03f012d10ce30f8fe6826b0874051806b1b2a091c1258e4f1c7e39f403286131fa20cb439a87e5102a1eec4358f151cbe1824778813502ee142473384330a66126c24f8ee90b123f02033ce0f1cea41f46fc8067206142060218096a06301ac8188fe91cbd40c604e821d00d602bc83b908104e638b4123824b2062393a840c097158e010c14650319c7e40c473e4eb98be63c7c75c83e8a0ef105c83440679cea) (ReplayFast.packedGroup 6 0x3be07780bd000237646fc80570072397c01882e901021e647728ec3000e38fc2dd861307d239f426690751c5a07dc17b8165042a06a46f740ef817a00046ec8df900ae00e472f803105d202043cb88151c7e03bc1948295042503be05e80011bb237e402b80391cbe00c417480810f2e1e9c3cc8ec3000e219c28281b11b2616ec1f484cd1f4237bc05080ee9b2702f40008dd91bf2015c01c8e5f00620ba40408797102a400c71f48679c9e02f40008dd91bf2015c71f8e0f065a219a3dac5d50dfd1416003813d017a00046ec8df900ae00e472f803105d202043cb8f211c7e061c0c580750a06399c30e840489db0fa483081f685d314146fc40bd8072397c00180011bb2106c7e14039800e38fc0008dd91bf2015c02780391bde0a7c05e8e751f4a13b473e82e91c5a00bc201850501021054240877a8a0b000408d8dd888071e5c40a884c85d338fc003804f053e02f473a84ed1bf2182481683fb1cce105477e429f800e38fc0008dd9044608b41188e2d1c9e3c5c73e40bd807237bc05e8fe71cf902f60008dd91bf210a408d90371c7e00046ec8df90f2e205405e884d1cf902f601c8fe71bdd00e6003804f1c7e37e40008dd9007239f41188613053e3a4c74085e5017a39d4214873101363ff431c40bd807239f4003804f053e3a4c74085e51c7e00046ec82311bf2045c050802b00ae000c27683fb07ee18242348e2d017a1e647f08080817b00046ec802b0f463b9405e81f7033e417a14fc4151c7e00046ec8df9007239f430982310277026c3cb8815107500e66fc80011bb2045c01580071c7e015c7d28e752066399c30e841f027600e4201413b800e3e9473a80011bb240cc733841f1c7e18741e885fb0006187c6fc8117014200ac027814703ba015c6c98d9707f211a4366864f043a026c3cc87970f4611e440a8f21017e02f410b8fa71f1610141cb829d053e0ba4282813b0f69381601684251f591ede024820a800f38140008dd9000e393c71f822d005a37e402b8003023601f43cb8815200618747e140079c0a001c3db8e7c8f7318243dc47b79c7e00046ec8231005a37e402b811b1ff23d9a16fc6cd1ed1001e71f80011bb2001c7168223005a37e402b8ff11c7e00046ec80071c5a088c001861f005a37e402b87990f2e1e6c7618ee5102a1fd408d8295200641ac10985bb0c3a3a0419481f71cce17e417b82df1cea1edc20a86cd0c950b7e001861f0876192c35d82df07860daa3dbc0011bb200b40018fad1cbe10c42198e82800f37e471f82950002376408d8229049217f4016805700fa1e643cb88150f4e400c2df861d1cce0bfc73a80070f6e00046ec802d1c7e07746fc805708f202846f78049041a0bdc18c815109ae3a02835c2350be20c0c8355075809a3c5a839c38b20df1b8417a44038002376402b8431082a100a835c1f720d31f6c1a6807ca0cf0134303831d041940b6217902ca0cb046c7975037800202146ec50338922000a818c5e904294096304805107f940863088421005e17a4180500f80563cba7fac26d07153fa6331826c9fc310847e1c4911ccd3f062ea85c50dfd39fe2f4860d0d7e10fc10a409b8056015c807400380061e5c40a8e7f013600046ec8e3f0147016c42840038006028c6f7809b000237647dcc11d01091ee602883fa8807100c733430190e20202001c0a31bde000c73e80011bb2108473383011cfe124c71f8df900b60a840508fe11f81146e24485178a36145c2bc43018002376408b83008147000c73e809b000237640518415084210a42138e671cea397c025848110563ba41fb85e10b86181471684cd09da3b6c740802f1c0a383c18181370b7b1ee40fb452588d20f9a051cfb9013600046ec80a31bf2015c04180a31bf239fc0018e7d0c1a026c3cb834d0a4a21bc35f85bd0c6d028e05190689f830a848314fb98146399c0008dd9005e00c47168e5f0c1220aa7cac27d071520ae2168fc0849b0c5c0b040a39cfe000c73e860d013600046ec805d014604542018f2f105600a4437824c814700046ec805d1cfe000c73e860d0136028c0258e5f0bce406c0018e7d0d7e39fa051c0011bb2017473f809b014637e47dc882d10561e7c4378083049b000c73e809b000237640178031005a38b472f8e050c1212047e083fd088213d473a884f1d01028e05180011bb20934018802d1cbe38142408fc2849b000c73e80011bb2017473f860d01363e72001c0011bb23e5408e8def1fce397c01880030926399c126805d01363fa4041427984f21f4a7f4c0011bb2000c2498e6700ba026c7fa8e7e9fcf17ec2218fc09f2b026c73f80011bb23e54733805d1fce09347f48ff58f2e20544288e3e9fd300046ec8def005601f27f3ce7f1f2a399c04d8ee71c7d3f460278e929f83012c4294f958926000a7c7c49b1fe9214630b88508007000c6fc4f298262036278bc2490bfa221618b820c800700046ec811b013639fc7948def1e2e00a4001802f006238b472f85fd110a1e5c042841510a522160008dd902360a6c02b88849e2f00046ec811b1cfe015c04d8f170f2e205471f8f718c2e20ea796c5f90c953ca60008dd9023639fc14d8057013600ac05082fd1e2f000403e8dd89d7317cc1f347e58c2e00ac08b87e497ef106c201488f88c2199243ec2eb06911ee63dc815090cb))) (q (q (ReplayFast.packedGroup 6 0x1af432b8043196a337421ec2970c2e016c43f821684eb0e24144819b0706067421e827503c63bc4878802707b2172c49c827719da33846718cdd12de0a9c35e829719d226741258649196a106c4c849398ad615dc2438389032e0e0c6758d8f054e350c14b8997017224f22e5c389051209d40ce819b03c6009c2b585771de2121c21e8197070625e449c85cb19d6363c05988b1130a25ac09582aa930b0a6c0958d068b970e24144856b0aee06740cd82751de2121c21e8383054e172c8724275887a0e24144838304ea0a9c449896b21ca172c6c782971a85172e4b5897908da172c457498387b2128a2e5c19b033a066408984af095a261401385cb13060fe4879498587ae2614879c6bd1ac943964b58ced052e3372449d0f321ca33aa13ac43d07120a241c182a7112622bc4b590f304ea33aa879c27304ee34c2457c8af05360a546a248af8aee15c42b5857519f60a5c7764893833a06642548112887b0e24144857703360e0c2b5819d087a126415290f3115e078c77890f1004e121c1ec90f519ba33546708ce300c2224c20c841b19d2092c65a50f584ee43d44b548af87060e241448499054a10f42bb819b0ad6067413a8277115e25ac01383d7090e43d64bc846d1a760a5467f427599ba335466d829504ea25aa457c38307120a2424c82a5087a09dc4b590f521ee12a425388af0586260a87bc19704ee24dc2e5897908da02cc45784ad095e0fe44c186c11ac143d613b896b0ba6172c3668983058622bc256864aa1e7066c0ce821d21e609dc4b582bd21e243b487a80270d9a260a87ac6cd130943c60cd819d21e143ce10e8cdd043e08ac66d844b19d143c610581e30b92009a4bec39f078925e60cd819d12f225f401350efa1de087c11a8cbea1df349c1148cbca1db43b411b822b1a4d43b6697821f1a8110f61c48289033606746a1843d004e078c698821f21da358c2488d750c3a33ac0f18d3104e6258c0cb8937006a172c877897907f202cc20a88af1e5e024c66550ef99d6078c69882730952126445781191a0d43b66a181e31a62087c6758def0fa62054875d0eb092235d2875c61d00d243aa21ec3890512350c67583d707b2358c6ba80370c3a01a421e8d3104e617cc10f8f1f0fa62054875d0030932341a21ecd4307b235d430e83d71ac600dc2e4820b041e087421e8d890496332c08e841b1e5d10f610e8d4307b235d4034861d07ae358c20c90eb087a01a430e819d03321f9c7b382171a0e0a3c094c129022543ae1eb8d6307b235d420c862d043a350c03480371996095c08e83170632020468c8d910f323b0c01c50e98c223cba873c43f106925be6768ceb0bc60e24144819b0706067466e82a7052e25ac13a8cdb03c63bc40138ce107b2338c03484190fbd25ae0cd819d12de25ac01350e584ea336a788c86f069a18660418d9700ba33542498ce28a97162c78845078a0e152c30c420986320822871c0b9034943861ee83d90a59437e30085ff09ed43760bd8181004d436e2cc873f032616043f550d98a6214d42608554a1af13042a684f8a1ab0c7485550d384d20aaa868c6790cde177a867c6f30df2177a866c5991c5a432e78185b28b9f173c2e186fea19319f424350c78b0242c2716c3a71c5943162c090b121873afc2d950c18b0242c485fcebf0b691ece3d98860a17b18147e883fb2177034c0d750b9836e42de3e485b2a16b225474583ad213a06dc34580e5094540662d19019094542ce26085a3081215347b6852d1edf1c040b68f6ea1630e5c05881a4a15f117c24340878d92021a856c5930ea142ae303820ea153168c20884a2855b1adc154c2ad07020aa278ccf190995428e35390a2a14f40a415350a58e0e420a851c3bf0ed542862648144a13f1a4c84ec3ad0b421d7284dc6310e7942662d28f08a12f0e4c0f5835f0615425623380aca127180c10547b58bfe1ed43445091827e059a28ec5cf0a39227e39f870905ca227c3ad508f81ca3b82846c5a91e11422e30182088eb31a4c3ac50898ec20d1a843c57d0a8a16ba842c6070c061d4a716c5991c59420e25d853b0a2941fe05782a7055a096c090827b03d2094a07cc46701f202b2402c74305191e163c288048ce319ec33885dea05b1674816507d87421d6a445c80d111541860649060a0f7098c08186b7077e0aaa83bc6930eb941860608026a0bf07e412750378c020fea3e6c7ff0f9940ce44a875c90830bc426281448f8f1f1c420488d8f262232816c7070eb53fc6142860304193f860fc8fa71f871d0c1434fa783f20c827c2c4c10a593c5e2a286ef0e713a4e33f87509d1f040c7aa4e838a7e16da740c3ad0eb63a240db4e7d9e321bfa73ac6670511399e384870f1959397e1c282869c9f0e04143455f8abe11d2270c4e10af138fe387875a9c5b1c243ad41a78726160c05c814f034d211e423889c9c1f181c1044897809e225a6fcc16d0e020d226f7c5f3042937662fe80430415365e02b8ff09b2701c474748679e821bfa2f7c215023a3cda174cfe907150a7e017811d1e6e40c2077c61f0d96193205ec02d200e206c7c2403989b217ba001c1151e5d000600184990001001e3668f22800300046ec8e3f000e00e4111829f009a38b201cc0bd000237646fc80570072397c01882e901021e5c40a8e3f01de400a282c2f703ed) (ReplayFast.packedGroup 6 0x35d2077cceb046a1e643cb8ee5102a3c7c0f990310b7617842f882f71b1236440948d8301de35d46a1805b2006214468384a11b1d04a627583f50b9e20cc36b877c81df107c56340a3808a332c08e80511a6208d401483f107de028c3cc87971dca3c8478f81f3206217c417b8d891b2210c42238d751b063ed437f86dd1b29028e20a8084811f09d41c482890aee15ac05180ef05b6064416f8045090e052c047809103b604a46ae8451087235841f58d5883b709dc2368a2f17b60aec16a8c150d5230ca0a5c56b008a15dc24382db04ee172c2ba856b008a010427c80290252357468981db04ee12446ac83eb1ac21b340a581f5043a194a0a5c3d10fa61f5c3d28133093233fc050811900c602ec518814b0ef10fae2f686c1046e184420e843e85bf06441c4828904ea028c07782db198e124466283eb08da04a466185ed103e3b9443682df19921b0411b8611083a18da1f5c0ef014609d41c4828905b606441f58491198a331c13b802908ba04a440f87d70f4a21c40508119017d11762bb856b07be105c2438c2887d709d405180ef07120a2416d85770ad611741ef846d090e0faa22ec4150252330c2f68443085a332466286c1046e184421fc43f03e90fae13a80a301de0e241448fd705b506460778389051209d40518301196614dc16d8277005215dc0c881970ad6066440d83df079e17ac236848712ee2d9c5ce8499186232dc2cd85810b62028408c8855017e1e843d28491103a33141f5887f0ef212f42b1865908b9206e1c4828904ea028c077830105b609dc0148129198607a40ed804f103e124466283d110fe126465b80a10232206a43fc06310e3126465b481f83d243bc0fa481b99720e1c3e987d70ef21e9405d814b02922b2c56084eb06490c060cb81990266073a16dc029196a0114021804119c2224c66d830119d20b6c30f84510bc71b3479642db99ae336c670856b070e15d4677832509fe0b6a180c5eb0d8208dc41a8ee510da124467184190c2218da077c0a301de0c0421ec49119c50c0607780a304ea00a424c8cd502360c04674861f087a178c20d841f19c2339436688328bc700a408d805d01021e5c40a8cdd0c3a400a21ec22919b903be051827500520474077881b087a0c0424c8d048603017436085e3048610843088300887b017408e8029103e10f46b080511a5e08d483481f4887b047420d843c903f1b042f1824308421844438809a903700a42488d730486206c3cc84991b2e340240dc5e30aee066c2b8856b0aea06747618ee503ea3dec7788d5908da109c1f342098fb60d347dc40ef81de028c10482748caf126468042098412195a336c49919fd082611a85ed042a1f6c1a687d70f4a047413b8029103e00a410482df8c3e0b7a104c46d0bda187c3668f2d046a105421b85ef00ba3562077c0a30c3e047413b827500520e241448577033615ac2ba819d01de08741048ef1009a17f40ff8249090e195c564846d1a9634ec366805b00fa1e5c40a832f1ad21b7437f864b089a13e2104c0290ad6349c02d8753043a04742fc82090c3e1b347b4864b1a5210542f583e710360202104c61f08da0b7c69440ef8146082432b85f901de34da32bc56b0ea508260518389051215dc0cd856b033a3bc42fe84870cae19b410487528cdb09dc69c8d4b045225ba32bc277047e2f6c077846d1ad910f62368ec481470e241c182a701450b6e26c8303183d073677287f2825304a40288045197904a666180431a51028e21e812905b643bc0518cbd07120a2413a86570d7a224c0ce81990cda1e6c3fa8979039a33e243ac59b217119b608e80290aee15c42b585751b2e01f467c805d09263dea170cffd01010b6e094843d21de028c0948389051209d421e86570d7a224c0ce819903ea1f5c3fa897905b6073465b42db81460e241448275087a195c44986bd03ea1f5c3fa811d05c20f0c0cb819903a107360958112814704a41c4828904ea10f432b88930052336c65a85ed046a3c7c3e9881501463372094c389051209d421e8657112619b466d8129043e3372094c5ed0d7a00a40cb81991e3e1f5c3fa812919aa0a6c16e82db022a0732094c19d033204a2336c56b0aee09d4022848707120a2421e86570d7a224c0ce819910fe25ac0fa87d710ea1fd43368979025233fa4bcc29b02320b724b5c045033a0664694846d182a2f6c14d808d022633e243fc0450d7a25ac694846d182a21fc619496b808a087c564846d1a75195e44985770ad633b4699865712d6333402284871aca11b45ed821f1a8925ae32b8ced0052047411a8a1703ea25ac3ed496f88da2f6a4b5c34d0256365c684465799da00a410e81f50fb60d3432b8045199a047449cc21d0aee15c42b585751b2e01f4776805d092635da40fc0bf000a01f232bcced0aee15ac2438d650b9711b4564443d87120a242bb819b0ad606747788487087a35947ec8cec887b15ac2bb819d03363bc4243827500860e2414486570d7a172c40f8cb519ba08a421e481f8d7a09dc40f846d182a30cc5ed887f857612bc517481f84ee330c69d87f1852e08a45ea45cb8d7a0134021819d03363bc4014821d03fe172c13b881f1986047469d82970c2e016c16e87f1042d21de7fe8fb8903f09dc0cb846d0bd619b460a8b67183a21dc14b881f07d6053c68845cb843a)) (q (ReplayFast.packedGroup 6 0x90c2f08499092234042f5c09b0f2e20544268d3c8bc3082400285cb03e6047430c41f3833a066c7788ce519c217840f98cec8bc306740cd8ef119c200c42f382430d7e183480085eb10d6338c7908fb683e700c40f945cb8412178435f85cb19b633b401781f38922338c31b81f2817f180405f4637893210f22e5c5e10d7e082412180050056047433682430aee15c42b585750c7212442e58d33053e015c0958eec8bc30b841048243000a023c394802b023a178432c86370c7318e4696463787120a140cb8491086a172c5bf8c2d017212a464b45e18c2201741f580811a5a0d3443786371e7a17842f28d291a6a110423f84eb07e91ca61218ce519b617a401785eb19c6184402e901a8bd7090c2488ced0b96183408a86371ffa17aa336d0e90cb3090c2bb85710ad615d47bd829f0ca3016c69e463b9ab20fac694463984860a7c73f80571b0a128468145eb8102016413a8cd885c308242f582e1087610f2170c08f0d921aec12185770ae215ac2ba82e10bda18647bd8e7f1aed186601581f28bdb336c67183eb80ba4082170c08f0d92090c0cd819d1de20fac6708ced19c600c4800805d05c10fae0ce819b1de21aec12183eb1aca35dc30885ec87d706740cd8ef10d76090c30685ed1ab20fac21d8cfe8bdb00ac79e886f069a026c040805d087634022f5c08f0d921aec1048243000a066c0ce85eb19ca36143068e7f1a5a3bc46ae8f3d10de0d3404d84931a0517ae04786c9095e172e249843507120e0c155843d115e28ea21ec11b023a3352104c00507120e0c65a8cc70412333421e85cb087610d465b82ab02320a6c2578a3a8b9710f41048ccd0d7e00146638435092633341c48383196e0aac14d8c5c887b08246668cb5198a0fac65b843b832e0664218c12b039d01a603487de87d7028408c8fda841311740478cd30412330c65a8491198a18441f88cd107d61ca43a18cce87e31b1c32e86250ec2126435c8cb7051e028408c80631fb90fae24c905300c632da1f2c2372061082665a808f0712066c0ce8ef1050a32f411b8e7f199a197410486c719a50826300847f0d110016047819b033a0f940028cb519863bc465e8237206239fc7728ccd10da082439883ea841306740cd8ef1197a08dc2f48f6507e100161218209000a33842188eff1aca35b421e87971e4210ec28fc4911ab110ee3088fb5109e10ec6b48d670a0640d221ec09b0cd910c61218876800b090c0478389033606747788285000a336c0178f11033a066c7788cdb0bd23bfc7b2843d19d900163008005033a066c778860104863ee41a6886f1dfe34cc05fc47f010d001608e802b048609cc818829f1cfe1f5c3ed8ee5000a01743d2834d10da02fc31d84690d761a242e5865d1aed0826121808f0336067439884311de208246778d35053e016c6a34209833a066c77882430e8633cc1048d36887f0d040c34209841240c2218cd670e8635b21f2c08f08621cc41f5824307c90fae667874319a50f9604784310e6a00c41f2851f10323b0c40a886d20020fac79e843f0b963efc69e443f80b6085c161808087d7023c218873507ca147c761886d200218442f543e580621cb439885e70f320d34761886f07d2400429d83e50c22184c1f543e5869a21bc80085ed0f2e3c8479e843b0d7610fc1f245ed9b3a1d0c6cc443f8c4e19741a6886f20021e5c40a87991d860fac426805b042e0a3c25086b91a1a1d84685443b80ba1012218c43f048610ec3cc834d1d8621bc2188f14887710fc121843b0bce147c761886d20023c547b285eb8c2634f42e5c491092633b404d8d088a3f090c01885e7102e0fa47c484cd0a3e337c08e809b010233f402e84931a99147e7dc819719ae3f1467744bd8336065c0268162887f10ec65a8cc1087e11761158cbe887f10fc3098cbe887f00dc2f3819b032e18e4759886d19723b0c77283e91f1237bc2668ccf197a0c6c02681688877179c0cd8197048210ec31c8eb310da21bc7618ee5069a10fc65a8cb9006e37bc1f48f89197a1334667804d088f0c740b4443b8482183430884470f3210ec21f83f0888f3b0c218443f80623ee430c443b999a3ee467644318c26184430683eb199a0fc62488cc487d73ea41f283eb092236621f5c7431a910f966be87431af10cbe1eb83d908a90bf60cd81970ad615d40b1903d02c10b7e300814a85b7183c396863884eb066c0cc8521031106463008441029711fc1fc412987960742077c5f70da6113432540a38926341a047c08f01460c0466540a3811e0e2414482750146358c6758029023a03bc698804d029636240c88129084e07ce12190e88323023c1c4828904ea028c6b1802919d603bc698804d0296362421382431a0e026c3cb88151ece350a0a5cd63023a06440a5841b084a35d46c186230922124c76d8d8f1a0e348c050829b00ae0bf40ed41918452350a0a5cd6301de34c40a587990f2e3b0c40a8f2103e606446ba8f431a8506462fe8623032210ec28f8651000209246a1832f1aa1064668c8d63032e15ac2ba8d8309f20f9426a8437185602e45be414b823a06440ed80811b06348c02e8f791ae903be11a8def0fb60d347dc8d970836052a051cceb0052014402288931a62332c11a811d014603bc03e81f380b6350a0edc05900f906467dc8d97083e052e68381298926) (q (ReplayFast.packedGroup 6 0x74c1378fcd041d074e65b8cbf045601540398cc50c3a085c3f187f505b20f0c0cb819903a50b7665f822b00aa01cc662861d042e1f8c3fa88771996002c41382dd0d7e21aa0a8ccb50cda001402a80a1197e05448258cc882a300142998cc500ea0e0c0728389054a32fc14a887f09ae077465d8cb5014201540058897104e17dc448828502a2083226bccbb197e0e0c1c38cc1068a089c1968be482a30bdc2b5857505fe41d418c8cc7197213ec66784d7026e00cc4cc887b02a122462258890912f21fc0028cbf052a0e0c0728389054a32d400582891996112c13b8891a1de2f5243fc533198a32fc14a838301ca0e241528cb510fe22441448ccb04ee225c60c86bd0922333244bc6d719a5224643f85f70a6633143118883886e1b4c325487f843a001465f8cb5014219b402a8cc90c26224243bc2770d820b72413c26f10ed02ee05d8cc88a670ffc65a80a101ca19b40028055033232fc03b82950c3a220c07883290f56062c413853290ef09cc8498cbc849b066c0cb802d0bde093466b487190a221ae24c8ccc90671b4c326466d832e0454336481f80c222420a5c601008a11140a540058602001240ecce904e634ba3edc7db19c1206e2bb85710ad615d467182731ef5205e68282951a811fce693829519f11fc669390ed1ece34ba3edc2731a511f5e1c48383033a066408984a1054d1e961148faa80b317dc362805889db1e647618ee509d91e862d08e808c9f1b4466945e181023cec42843f180b63fe4428408789263412002c00507e233243278087092617846748d050142362c14d8057023a00ac07887ab0f36365a327c00507e2021c1c483831ae60a9c043800507e2362c30a8cc900ba33a408e802b0712066c0ce8d4104520a5c10b87e7069a020420d8d611de20a14697825304e61fc21f8c7a1010e15dc2b883f10c46128a1f8c7a10712021c1f88285011e1b4c2fb865903c6066c0ce83d9086e009c0fd864e8f4700ac0188ce08f4306741c4808707060664095872d854e044a1f8c3f10e53065c336c199039d19662bb857109450fc625483f08c7318e432c8a2d056e295232cc2b3058228ca31cca290c7228fa1f8c08f0da617dc0438577071215c41c186890b9a192c21b82a707e2128a31cc2cd14710fc60ce8199095a044a0f9ce91042d021e04786c907e2021c0f94637882a192a30cc619083e106c6ae46199ab210946b845ef805e00ac66d40878bee021c30f84a50c9507ce04783f1017e00146748cc91ac200ac08e85e103e634bc6f785f30fb60d342e585ef0136017431b45cb883618620f9ccc90d92180c0f985cb00ba015c31bcd73094234122e5c603010e11a42f080bf1ac202043cc8ec307ce16ec2488f2f1ae510f602690d487e3023c0028389050a0fc421e8ce90bc21b2430181f3023a12442e58d728c3312446b945e1845235022e5c02b00ba02043cb8f211e86350221ec08f087a15c430f86c90cba065c1c181990a3e1da43b881d08a3f0e241c186b908bb1264152443d8c3e0fc4047865d0d920e241428603033a066c0f183830c9a192c12481fb004e1264256843d054a231c35c88b50ec20b041e688b887e3001404786c907120a1430181f3196a33242488cbf198a187c30186c90c9a187413a8cc7043a09246608fc719a20fc466942758c3e03ba0f9c19d03363bc420a849103e6016466441f3882a07cc20d80591ae507ce20a8d6100b3187c3254005811e0e240cd819d000a01640e68ef1050a02fa0e6c4910176109c210851e8177331420c8cc280b3001420a808f071207cc14282750852109c210805919ca336c6708ce3005e180423f889707ea124c66b84eb087a3354677805720d5016612183870056047417080591a6636146b282732062180423f889707ea1f6c68d84eb069a3664192893906062f5a02cc49304861afc0e680591a5a02ec68141cd8d7e34a405d8cfe80b31afc2498243070e18040c8847f009e0fd4275832500b2343c67a80bb84e640c40e6897880b31afc1c4838309260aac08e802b0486065c05d827319f2028402b829b0b9602e4622845d00b1172e50284af16dd117605c81491326265423c40bb8d7e0474015824308ba1e8c77283e519f2028402b829b017625a44b68c11029211e222ec11d0fe622bc16e42e1823a090c2bb85710ad615d47bd8d7704e640c435f87d70fea0b7414b8d3c84eb0e240f98285000a10540478387196a333465e86bf04e608dc81887d70fea25e465b8493198a107420c8cc7198618040c8847f009e0fd465c84eb199e0c941818cd30daa30820f9c0050712066c1c1819d1de207cc65a8ccd19861afc20c8cc5092632dc1558119053611740ce819b03c60f64013819704ea2fbc51f8b6f03f6306405c84a918cd09d60ce819b03c60f640138197095e129c50c8a05147a07ec104c0b9145107ce0ce819b1de2090c213842119c235946ac811d0c1a124c67f80a100ae224469d40598f3201f2002c0050412090c2e581f3005604742f0805921d2186202cc5e1041200142e581f3033a066c77882e1023a090c1c4838309263b4c02c8797069a20544378275086a18dc684884d1a8918de35f900118ba0a6c67f42759b0a40046ae40598056026c0408d0300b209d467b4619833a066c77882431aee356443b90008bc3082400285cb03e6) (ReplayFast.packedGroup 6 0x2f468c80830f323b0c1f48fa9099a111c6c84003848600d403e86111ac600c420a80030e5101f603e8ceb0262120203ec035088a332c2218d89048600d42228ccb005610b46ba805d0886362430884151f3900d604c800b03ba358c09d8d43006a341c039806b00e235d46658d230842107c6c48d831fce17ec7d28f9f19d60fec68c8d9100fa00ac26681371a62088c2f883030b7900d66a1813b03ba358c04c800b07120e0c1c380e5006a348c0368075199635d4210841f1b12360c7f38fa51f3e34646c8807d1a620a2c1928303054a0a544498c1080fb3e947f3838900fa0a24414407d87120e1c124828906463d8a01ac1dd1ac60264005807d006a332c017802b1a6233ac3048852806b01f40ee8d630132002c1c480ed011204bc6758289006a0f92076c09900de35d403e866d02da07746b1800b0ae215d42408ceb0066346413a80ec80fb19b4180807c81db360c296903a80fb07746b18215090233ac0508213043a05b40728d4301320154665807700fa1e5c15780ec80fb026402a807c842b084c10e8d4303ba358c04c805500160224665821519d6028414a82ff81da3fda10acfe710a618241294213842a07746b18213022a045c2408cea855f0a8417f421381ca350c0ee8d630132002c1c48383054a08a414a8a1902620a24414889317a904ee18080990276341c0398071055e348a09dcd430602332c10981dd1ac6026421d8d2300ea35d430e813b090233ac01581171e5d04ee098813b19d510ee0728d430602332c109809900aa05b403b843b022a04c467582950056026c05080ed0f2d10ee1808ccb042607746b1809900aa120467587e505ff12446c74213843a084c10ac4071995084e1218d8903ba358c04c800b1fce08741c48289046a112c69841dd83ba026402a8d430602332c0188229042a35d430e8213055f05b421d8076842b350c1808ccb045200c40ee809900aa0e241c1807300ea341c1528d23052a046c0408a3b0f2e04c407680a119d5084e69180711ee6341a0eec3011996109c20d8031084a36246ba8d8303ba34c42f980991a8634c411180751a4601cc683805507120a1c08d8295042633ac050821501da1f4a109c099001617b20eec09900ea348c6a180731a0e01542fe81dd1aa2092417f41dd84520a541968d971e76084a04cc08f026202646c484811ac6179c1578d750922363c0ee8029007e01246658d31084e08f424f83e708d216fa24fc4811ac63b0c436900083bb02646c482af1aea12446c7860d07b212046b185e70336065c0ce80d9004e124c1378d4303c6341c6988061054200f411281dc8903012c2408f4a855f02646c485bf0902358c20c85bf0902358c23480991b120abc24f8cca855f179c3088031055e0f9a2dfc389032e067406d80df00920a1a157c05d10323c845fb4099811e0abc66585bf01310abe0478fe71ac6066401885e31a86016c11482af1aea106c30e8f4317263cbc41681150fd2085c14780e71eae341a157cd4304520e240cd8383070e06741ec84930922188c6838d8f055e0a844b280270092011c7bf8d311a323644192830317c5178e6a18389011e1de468c864f050e34c410e8fe71ac6016c2f187a71032205442890eb1b1d1e9e7f38d630be600c40cb8e051b061e9c6ba841b0c3a3cbc75c811508d2037a3d3c4931ef2341c691811b03b5178e02d85f300621e643cb8ee5102a07dc42883031b1e364430f85e28c9f08747f38d630062066c0ce81e30092009c6a183d900b6193a3bcc3890336065c02385ed050e07e40b0464f9aea106c7cd45ed832e06747944099825e00fc04c45bf8712065c0ce824b000a0a1c097803f01b104a60cb8199025107ce2f9803d1e6e3c7a0eec1f31e3d05be122808481db07743d38815042e084c07685bf02de1de2299c5a1036d135e6a182311b110f964148d3085b308a46a442779d1a0f1213ac19b032e3e620fac229048635020e9c5ed19d1054611f8d3881fb00140a88cb7197e01c465d81d305b207d41248cc1065a32d407e8ccb04ee0e24144838707060d14336812b145507d6002800b02a232dc0e9838901fa0a2413a8055199632d465f8cbd03ea1f4c40a887085b3001400581d3071203f41448275199632d413b8aa484eb087422590ee81fb074c0028151196e01cc6628cbf0c3a01c465d805507120e0c2fb80fd0d7609d466682a7052e0b64310864d0c9603bc10e8415198e21447c98f8a84eb074c13a821d209109d632e81d30c3e03f435d85f7000a054465b8071197632fc0398cc50032006c2b5864b082a1e74668816b0ec2043c35c40fd83a600140a88cb700e6331465f8071197632d4005857107060e1c2ba83e501fa09cc4138cbd049233041a2832d09ae1b1413a8cc70a5a142464444d7997e0e241c18ccd054e0a5c3278c5087cb17dc65f8389070608748248ccd054e0a5c16c82dd8c4220ca07ec1d3000a054465b8071197632fc0398cc50cda01542b8857505ba33343628275198e14b428480fd14cd09d613a81d285bb0a5c7f6885083a700140a88cb7197e19b465a81d3052e21aa0e9ccb719920b7412b812b03a50b6665d8cbf198a15c41c183870aea33441a785350a1e0cd462641d3996e0b7465f822b00aa01cc662861d042e1f8c3fa887719961f8477283e5197a180c00581970332))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc69982791069058630880350006065c35f816109063d2c06f8029009601241378d290bd2439a0b0c61100ba00d47c6900082a300d400181971aee120c01d848101be00a40248d5904de34ac8008eeb106904a601a90e8817f09bc070409b8906065c0ce809b024a036a03fc28300fd02662bb81970ae215ac2ba819d1ef602646ac409b832e067467f8cf90133121414180e0811f023c3098069006a02646bb809b013f00a4797409b8132016c01a8003032e0674241803b01c204941418d091a6600bc20180808133184c02d8035052e1afc4398850811f01a401a8003032e067469e8d450d7e0fac6938283009201fe24180e080d300d400180050cda002c02a807f013201c40a8808f013e01a466e8d3d1a3a00ac30880810f2e0d34790886f1f1602f40c88d3e80d300d4002809902a2000c03f808f013e01c402a866d0c2602fc3d1802b005a338c66c809b19da335c034885f0bca337c7d78cee817f001402a866d006a02043cb881520c60a5c0028055006a184c33680810f2e205480983291e420e0c03885711aee34943ce840510be366c2818d530e4604a43b5409f800a01543368ce91a82362c01585e0811f001400580bf011e027c6b9408f8842023a0a8c4990131026e6748cd919ba33c4210879c813301fc01a8003013602646b98d0119c6023c2f5414b8cba006400d856b025f04bc076816a825f15c41c183870aea1b9c3a18768811f1054213808f1ab102660028055001619b401a812f084218448078611084200d466a8f27013205bc66f413b8bce0f9a097c00500aa002c3368035000633a4682802b013e02043cb88151a82187441d40ed8cba1d8436386b881370e241c182a5013601e412940bf9e7e0014005809f1ae6338c2138d59017e0b8204fc421083e106c6c081911ac1026e03f865900fe000c79f80bf0d9219b401a809b14322f5440d87db083612b45f4409b9e7e19b40cb809b013e074c5f08b63017212a4603409f856e2a9204dca17056e288a03fc079000a01fc129838300e60e241528055001600d400184910146026c6a08d2719ba027c69d40a3885a0b7a04dc00500aa026c6c58d3319da359404fc427053d026e2f78f3f000a015433688510fce0d34040809f05422f543ed8427103901fe002807300ea0154005866d00f2000c03f82570922028c01a809b01da34246828cfb205633fa076c0990f2e0d3440a886f017a21347b88d8a817b35046a290011a75028e216808e813700d40018415011e1e8c04f809b084e34ec68f884d0fce0d340ed409b813e1e8c6748d211a82205c04d409f9a0a109c67f409b81420bfa04cc08101360932047c47f1dd101fe0028073006a01fc24888ae80ff0e0c002807307120a945534035800601fc0fa807f006a087407e8cc9007a08dc65e407f80fe08742fb82dc80ff023c1c185710c3e1db403f821d007a00d407e8099013e1b441e58776813f01fc01a821d007a0b6407e409984520542047c21d0bee20ca01ec049007901fe01a90ee80fb35cc20d8d60807b180c141820a806b00d410e8451080d00d601e80351a9e089c6a0403d806a09041158d388077120c7a54035843a15dc2b88035007601ac037806d1a3a08ac6909049094500ee10e8fd5000900d601a800b007e001201ac133029605b410e85710ad615d404e844f08a210e429682fd09f200ec1158d611a2e35cc01a8d80807715d42b584f90ae205b42968d3f1a7a34ec68880358a12135459c4003806a000c698803b199611446c48237006a00ec66584391aea11446c48611089e360c03e8d63000634c42f984150336066401e88191d863c844368f8b05b63d946918d950e6a01b421f8d50807b00d401d8ccb089e360c03e8d63000634c42f9803d082a066c0cb83e91f5a133468c804102c500ee03e8d63000634c401e8035082a00ec6ba8729022a01fc2268d890c2208f4797407f80fa358c0018d310be600f401a841500fe1e6476183e9099a1e5c7908ee50e5212d401d8d7500f2360c22a8fa91f6a36446ca85f90c421b7432686ff043a141203fc729022a00ec6ba805d00fa358c0018d31007a00d420a8235010100ee03e8d63000634c401e8035082a10dc6c4823d0076020c03f8d19000634c401a84371b1208f403e8d630be600f420a819709d901fe0018d31006a10dc6c4823d086a360c03e8d63082a02f401dc0570145000e001800b0092023a001c07d1ac600d420a80031b12114421b8ccb1aea00c402e803b00fe419c10e8099010501fe01a80031b12114466584371aea017420a8d1900fe0874803809990ca350a03fc035082a000c6c4844d1b0610dc6ba84511996017401d8d1900fa358c26a856b0bfa083418c8d5100fe3654310864d0dae1d4203fc72f0a0d00ee01a80031b12114466584371aea017403e8d63006211346c184151b223ea4410879f0cda01fa001c07d006a15ac2ba80031996113c04c84f7097a00d40018ccb089e360c04c8d910e6201f46b184d30aea15ac27b84391aea18442f381e3082a066c0ce8d1900763eb440c8f211f16348c03689d1004d026601a8003199610e46ba8611089e360c03e8d63013e354439a80991a323acc1178d428133066c0cb831d02c1000e03e8d630bce18b40f18035082a066c0cb819d0062000c6ba83d9086a009c6c184d700aa) (ReplayFast.packedGroup 6 0x10d63c983c48863167c0db442d8f7e01a2203c0d7051110161dc838a880705d42cf81b487e309a405f43eb8402177a145c38505150fa60d4831e87cf07e412c43e584c60a1a1efc69d0d46177a1a6c73f1e09085e2c6821683bb18140ee432d875641da077c59701dd0c5e2c790c8860708dc73f40f5808e03d2180c0711fd50bfe2a48b2285fb1d0432d42e187aa12fa130c1df04c109361cb824c83ef16840fb41f5874e07d2076c62501d90b7e0368f5e832316ac0c8403b862a00ea01cc60500710b762c9874e85b7092c6ec42d9832e1d4c34086730af2131c2ef42af876a3c2480f8768853f0eb474588950b4207dc0da870102da14ba13cc3bf0d663ac213ac57f0b6909362c390e28433161c1e28ea721c5085e01e8603041a08560ad81ae84270a6c84e41f7875a1d6a0fac59d1c7d07761fa85912179076e2c290b083a716847458895036a0cc43ad40698b0e01a20c8c3bd0222070a0b7c5990b6505863b98f0882a3165c2c085b28297060c804413f9e0e06d2097c59b0e7e16d478288550d163a2c7aa80e5036d04a622f8ea90d0e3adc146860500a23bbc37d820c824b16cc07ecf030eb503be29c8e9e817f0edc15240bd8b5a0f043b4409f88ee16d204dc6a501c502661c281f9050d020e72f832081031a1c3be407f8f2a06da034c0b3034901661df86a70ecd015e1e08f7c80ab048c7c0403b827e41ba01cc04f20a900d62c4845f00cd00c60368ef2805f2fc415f8c00805b066c0ce809a80530cb410c400380060c0407e81310e51000e001802d0052105402c8069032e066421886588053000c01685f70da600a431180388053000c01680290062023c03f80351ab200bc002866d00aa02043cb8815007634f442884991aed00ee03f8003005a00a40478d59005e00c43368035000a01540408797102a027c6bb88511a7900be01a8003032e0674241803b024a038408a8d010506015c695802f01021e647618197033a07cc0418eb880ff00a40168003013200c60178031032e067404787a300fe34a204cc0290132000c098803a8147006c7a24099800600b404c8499013f001400c85f70c3e006c32e85df0d8a0e241c182a502961ae204cc0350cda1e9479786151a89023e22182de810f0a0c127408388d202fa014c08300d2000c0168035010e002c002804b1a7634f420d80291a8a023c30a906519f5020e034800b000a012c01680350006016c04c8619010e023c45780830f2e205442882170c3a35da041c0290105021e369865d0c3e147c35b8086813301a4001802d001615dc2b880ef0c3e128c047c38907060a9c002819d0332049408940878022004c2fb856b0cba1b142ef812f0d7102164f7814f13c901a601680030c4617dc4414039886e192a016c079006a000c034802d082a3ef401c8421084e120c6ac8085005207346b2849319fe046c1f88d3a810b00d40018197033a00ec0708d3b024a09bc141861319fe34a441d802f1d2220d201cc02d00d2000c20a8fbd006a358420d8d730062021c2e58d8b07e23502016c03507120e0c0ce8199005a350404c8d730072002c04281150236341424c872c810b187404f4039805a350402d8069010a35840188079006a000c0a8808f010234bc3cc8603007a0a0c1078ec304ae0c5c18c8d170072363204cc02d1a82016c03480851ac200c401a8003032e067404c800b00e605440478d05010234bc3cc879705063b0c40a80e1200611a47cb409987b200b4034819b033a0264697809b83c60124013409980d200b46a0803500b602146b08031010e02043cc8ee51d8601e40cb81e90be6023c12983e903ee011c68b814f14d9021e08d8086811f02146b085f3006200d40018197033a054404081f30f3209bc761852501c1021601a8003032e0674025848501c23d2c13782831a5e3504017811500b602043cc87971dca205478f85bb10760494682402d80d201e40018085013200a4018802f005a04a40474099810a124403480850132028c01a8003025234ec04d805b19fe046c05e80808253180441540bd915e02f2051c003090600d4005805500e63d2c08a80a3010234ec2018cfe8133021403480350006065c0ce83df0132002c02a80730906124401d80e1022a09bc141808103e61fcc05e4099810a12442f383df010a01a401a809b115e026402b80bd0236020205ec797069a205443790630179026667d809900b61f7a04dc1250fad02662bb85710ad615d42498eec811f34a46898603007a0a0c107831704ad02160348003011e02140148031005e00b404c80350006065c0ce8483013603841418d291a1e18041fe819109ea34b469a87f11e62213a042c003010a04a40a8c115007504a60428129006a000c0cb819d090600ec09280e11a0209bc14180571a5602043ea8834810b000c32e8151090602120a8c049006a15dc2b8856b0aea09bc0a88ee5106a3dec094811b093233e20a8c1510f322094040811b201a195a042c049008e012c01a819701be045404287990102054602e8650810b00d40018ee5010a344c31d8d290d7617a40fb8689060617fc6b340859dca3b0c01a80030bce0fa426681291a2a34ac01c81f71af20bdc2ff80850dfe1a241a686dd0d7621bc6bd860f1e79023e034808f022a00d4001819702a201743088161090600ec06f80290092)) (q (ReplayFast.packedGroup 6 0x16840fb8333036930a608882a8981f0b3c5a54bdf98522f7c1678c0e98530b1c16a8c3e815302a47f44c218b26065c8568a670cba038a60fc1c7162d307627680968cb7164432d49d18a0227440d74c198f7e42c260ac64304a1304626084ff09f615347de4c07908e1442600c4c90af11e9e0ac87a697fb168c4c14bf78df63d623dbcbed0f6e0c7a3cbc5a1075a3a2c44a879697db0c7c3038322837b1c0429a4143837a050a03ac075031920ae1dc882a880b0bac20243eb82ba3d6419382ef07d517ee19086030bf52ede1e683b3039d28a62c7867d0ea527760388186936b169c0e149b384f2208e57282b5159d1cb613c8ace8a0b0e8c1d58c8e89af1e4444e445d876a117211dcdb51b5608ec6dc445d8ee61cb213cc11508ba2fb40cb85930a0a0b743a986830cfe19d45148777077e09e426b85ea8a0b2fb40cb850503f2117408a8a2907ca1d0c4d98823061d26ce28281f914520f9434386750cfe2fb40cb86f90de6117408a89b303aa0ef47568bb705ae27724d9c115136a26cc2ef82510c8612da26bc4d71d452fc62d68ea292d7187c4b54a29902e28a25f6c45d0fe52f9675383c497c71c2c25d813f8b3e04fa5b3c6ab16cd2f867ab800b1e99111e2238bfd05aa3252426c9d1007e213228fc1bd02fe05e428f4bdb877e1dda5ebc4090a59295603582a48a0b141422e811514aa1ca40eb81d51d5a164c5db8bd58b563a8a5dbc26317121a7408282a494ab141422e8a5486270e141898286973b0a3418e81ae94cf02f407185ad0c4a1f4a514c45d162d141622e850517fa0aec62c445d88ba0da40fc8a290762098c1e68ea5050e1a1c3a1832700ab01541524a2988ba0da40fc863f102b2d2c1618ae48c7f1dd433f8e4f0799117622e863f07962052511c4bd050e15ac18c8752902b0ec408a8729061e04540e787f1876228a231fc63f156d1d661d18758861f164c16e90ad06360c3c7ff81ae8fbf410440a8094861b0c3413f463f94ce117408a87750cfe1e8c5b190ad0e9a1f7c379831903ca099c1468f4f007e004c2ef86a10eea2c8c31f87f114451f7e3ef874c97270ce45bec16d032111765be83b108b92e26101881a88bb098c22e8eb096ff1dc41da83cc96fb2adc5be83b316fd2df65be8b7f879a1dd45334b7d822a073c1e490ad0cfe299a5b7c5a90ed61da4355843e96cf1ac48674b638df21a0c3a6479d8e0205b43ce4b238eea19fc36c4a6785760b546384a55877a209a51fc0c3015928f611f8243045238c2517c68b213917be33885ef0bbd1e661d685a10f324272416c3ad105928ae17583449453098c43244ed80da13b2511cdbb043e36ca50bcf13071509fe13f838a93a300fc04a49998c3241424c9c115039d26162b285690945260e22f84a292f301b40c3497785862d2a4b7c451012d25ae310876c92d33c4c7ab828892730aec55b48b9870a0a123fac7f51b7522be4198a9c912f01ac44980948ecf193479186210ecd224e00681129107220c57283a31125220e4418c4e91272d2c54e8833169d22462cf83ad03ea05d43cc4883991a2edc647887f875220ca43dc3ab205921de22b847490e738d46dd82391c3121c61018159063d213e068884e90df01b40c6486d8c4a1474390486b807e0a12432c1110549217e0388f12905b098c1528eb101ca1a2c416853281070814041485380da4104428c00f0319213e0d480c30bda0c7a426c01501b520ee3df81a0906b04447aa48338d2610d4416ce89213920ae0bf8344905316741964827822a0752412cf772081208613187da903b0ef474c47db877a1f6a40dc0d1050920661c2831e902f0afc57244818b1a120240ac06b20a11f862d183bb0e361f823facdb3044a375a3f9c11503ad1fc603d8b248fd312ac04e47e5870a0c923f1c71b0ed91f86352876c8fbf0c6414347db8d523b523acc7090eb11ee62c787b88faf07e414647b988be121c25287b88fab119435586648e8b1d1475190ce8fa73a8c0b547a783fe0c7a3d2c743064d1cb6352872c8f4719f43be479f87c211ca328c37f0ca11e760fb87999d1206d23cbc1f71bf206d23bcc5670ae6121a3a0c1e70bd91cd635380e28e63427484785328be31adc2f8472f86fe0c7a2ddc267071510d62d085ba83a7074c21a45e981ae17a2396c5a90ed5186608686188e4f07e412846e7875206da362c10f20091a760cd82ed1d31041608581048cb7056485d443181ce0ea421846599eae002c39343e984fa0fa232bc15302b2009a328c385054d193e37487388c771974143462d870a0c441424619820e009a30ac2d71695184e2d487688c230e141c485e084ab022c12a460f870a0c82082c105004d18361ed89828c130bbc37345fb86420c8c026820a8be71adc0ea85f1877e3b322f7c4650cc917b617680268bd73a6475682ef0bbd17a62c881ae8bcf00f4192443f8e3210fa2f1c10b0551178675690570715172e0fc82528b7b0bbc1c545bb81ce06da2bbcb8900d2326a145c28b064914961c58ead04ce177a28fcea31e8d142602583fc8a0f00740c6450585a20afc5f644ed80d6015a26bc5ad03a9135613180031d3a0a12269c0a904d912fe16b82cb187d12f614384b5861a0e2a24fc5ad07821db2240c15d035d112e35985de888f0b4416b8c0e887f1c4c2ef443b898613da21bc267111d) (q (ReplayFast.packedGroup 6 0x177a449c06b1126025a6a4c603041d351e0a0838a93bb2d744ee42e9803a0bc4174481b83f6206a610c3c1032e3ab46104141868605026a2c6e10dfd2f7e1a08d2496bb007400b81128147028c010811294cf16a42488f0882830504457c6e305e90ce61d283388a0b162c3a84447832606545ae4161969e14140b08446842b1634068821482c32f7c5a58161038e22bc1d88a669a3b0e5466648af9a3a071c5a58ae5075622ba68ecb4b02c30b540b04d17835e419c1424c31874e30c2182c7f7060910d61d584349a03169c7c34ced876e33ea5efc50517bd336e707908b0e9931d624284fc8a0b08742824309871a0c22432c3bd10c931060268284984b168c14f4615832e00d2282c6150a092eb60c181909743060420880769107163403347ed87c2136a282c883162e09e457b81610dd6071c3d182dd215a17fc333867f0a0a33541a8819707623ab433786e90b262a740ca8c8f160e0b945a7891f169a2b3c39f870907262e843f687f70f020c2412d8147071606bc37085df07be190483f4ba18b4222643e5875f196e14ca282c27915ee2e845d68c2505ca1cfc0ca850519b62b94567825d0f95309662082b518e92eb66808c2497432eb415a8ba0991f0e941d68c8e84bb09741c9878099d3180c1284cdb8a0a10d45724c73828e0c22634c3931999307e2d18ce89107058460f8883104d313e0728d1c8f3b0edc1d685a11ec21e741a3488399b6220c1d88b4f14cf20b454e48838dd6220a457cb4f115e2b924c9c6e108951f8e1ca8ced19ed191600f80190225135e33a8683087d0c1e1e081991d5a0c1a0b0c7f313261f8c0b085f109ad058608a81cf09ae1f8c55b8161150115de2a882af8a4634920b0c27915ee1dc41da83cd06a21bac533858b010209e408a83950aee344c3e087f902c225dc6398c4f18d20b9468b4161872a1dc41da83cd06a21bac533858b017a020433f81610e9a099437486dd055e1bfc0f48645051a349c1294a67876a06647568771060f1d4433a8a66855f0c1c1728b0682c316b40b086990ee602f434f83b503323ab41c58d451a7219ec2d680bd0dc60aba6a2cead07160a1c69c86e303fa177a6a1c5a90bbe10fc358876c8dcb1b9426482f49a830d4c67a4d3f8d0e1e0c7544d3d85e60d1a69dc3b71d61135e26b87f29a73176c01282f49a6f007400780da9a6b007406d44d789ae264a699ce8b112a1cc226bc7e30fe2135a698c68b0ead34be08880be9a5b0e346904577872a33dc2bb4c318b3a30c226bc4d7132534a60f182509a4b126482844d789ae1fca67fc3b306da0f3226bcab704f22bdc54087e31a5233fc5a78ae51a4a0f2c6928d2d09ae19fc3a8874d0b161ba41ca8b0716622cec172806919db053c67644d7872a2d2c5838b4d16621d6426b80689a5b0f2c0404d2b83f603541464d2595ca0ecc69283cc9a532b943758d258eea25da272c1990b56163c22f85791d463aa434384c509ca349475b4d27807e036a692c0d5018e30ac4cc4d2385e20d22690c3a11a3f0d741e24d1b901e22548164ccd8e12346a3f1c7e3159d0c5e1eb83db199a0c5a682c2511a0a095a68ec16d0e021a2c7574d1b874e06542d087a1113e039412d82a49a331a2c1534c0f8dba1c82411c0350b9d1f8e08a81cf104632d460746ed87761f8a375c3af06ce0f322e0c6eb0dda170268bc6ef0611026e3b7809a9a2b22541964d13829e2cea688c6dd0b9e1c82282c505189e0e9c63a4d0f817e0aa4685c385211134261db83671a121f3c44e81f7213a1c0434590a69a130d9c1d685a10a6606d4072816d1a0f02fc1c28f608547131426182f481530a8c0544d05808642aa681d029069606e405f4d01856a313a432c80304b621923c3c149029a1e1a67fcb4d06aa2c1a67ec7730e69083602485fd041933ee74588950f2e0e143984cf98bfa0a3267bc3950b0a053c0d14cf587360f12398c3ad0e61100e1d2840299e3098c3e6c3bd10c9167e3df81a2867305d42cf83390f9a06d2677d06f02820642676ceb506111e0e144828700921e0a4d9c2351b7d1cb60248047063d12fe3b7873484f309e439689b3097d112e356844a90a3334c42880dc93671cb44d98115196a0752675c89520f933a62518409096d197e32f84a299cb1c2c8414ce38016058a670c5fb0ea530ce7878c3299bf004c8678c5986460134190472d98b21cb266ec041049d336e5a58cd9859e2b3a66bc1a9007a0c9a3dbc1a90f6d33561d883cc99a7005400580dc99a31c8c7294ccf8ee23b1a666c02100260362665c7530df21bcc61682a687f7117c25283fb1d6d33262d083ad0369331e37d8cc58b161d4a299c3ad0a6531664d983b10eea31641e64cc39866010c18f4cc1969a2cec2a38b24997f3ddc78e4cbd845e36ea65dc25b1dc118a62d6811103221adc7f98983094a18a265cc269018a118a65ac111196932de34580e5055132d635482a898b30da462c4cb38a9a13041f68ec8993705fc7b044bf897e2c5a64bd0af096d32561349094991b07941534c719ec201c41544c6788ca019a62ec48102ba1eda62cc279188b2b3c61fc2c7156d30ce18f8bed041530c6387875e985b1abc35a85de945f13042a6858907da13da199c895145e1cfc1d281951d162254299833301ca200c12d82aa985705fc0bc80268e5b303c3964333874e) (ReplayFast.packedGroup 6 0x16d2306c8570b6917be1d6834c8a132d542a48b2a87ef334c6d1811d1bb50fa62428508848336744fa40a78afe15f4602402f8d9e00ba028c05107ed00be05384ab005e29742aa402f814e29743ba84ab094e029c50d8241005e1b5c1f388211482287c2108426805f075c053876f0b2619fc3a98b9d06261be43bd81990b561b5c2448d890dbe286c1f387ed095618341f487db080a0e2c2f78a410732103c017822714b715f455944279b8a109c6e84a1b814e1dec2d5860d0dae296c0eb402f8b6e215444a8d53143600bc60190cd205a2fd2601cbf3057e300a6a9cdab1ba208ac6db4a5b8cfe1fb42c9875306322e7414380c301a2094c1c0836f18564142053ca5b014d334e08c811b1b3d029e36a80a6945b28b444e40fd81fa16d23a2d03310a9104e2cc907c814f029c36b82570eea104a365cfcf0945104e367877b05522872053c3cb014e075a18dc57f0afa2cb2053c5ab038e164c3a983190332029c36586a10d361d140f28253080a0dba053c77b0b56129c0e385930ea60c6c18c81af19a61b5c2558d5d0826128c2328467014e36546a9875904da1012209c5ab0912363420784129abb007400780dc8827104c0a58d5384a60dba66bc3ab06991fb60f187ec9923164c3a94c6387420d32630c3b11d61317e37d8cd70901312e06d82031cbe1cb237ac3ad17e50bb626282ec8c570bbc37a440b881618aa202c199080908661cb82188ef7296c3bd4a5d8cfe331a52dc6d5198d292e1ee85db0ba21c84295477b8eea1dea520c2271aa51dee253877a944316642da4a198212098c75582870092036a427c391034910862108e5b083639823bdc77b03a91fb60f282868ef7043408381110b56066425585550ef61dbc33f80e503ae06fc0dc85931d5a1d4c7518a5b0cae1ba418981dd015e0344427861906a2051425c84c905fe124c2db885510ae216c42c8895107a1ec43c68a1906ca1fb45108a010e7a289e2108dc5084f10646e544218842109c72a4a21949629723f6c7ed057e2884512c57f0afa3242510cb1b163a433457f47ed8fda15fc2be8c628fdb288457087ed15bd288662f8c4b219a318250cca1f1aba28645208d7d14ad28665128a19144e21ec5104a41857235f45204d5d823e01ec6ae8aac9b3b14f44fd4d6d8cae1d046b64a618cce000a52fc57f0afa29823bdcdad0dae095c3bd4a5b83ae07542c9810714b606ba3bdc7751b39090677483f50ef61814193423f94be08fc1208dd094bf36f41218e4694b706ac751865694b317e42fe83209497292c52d8a5914be160c8664dad9b5a1b5436b836903ae164c3a9831904a536b61e58d9c9b5708a41218e369b3b07540888a1c9b372c4c29c8b149703382472483351c5d0a2e2c0857f0afa2e02028c051051526fe2bf857d137d36662bf90cc9b2b00440098a3da19e1d4a50dca25144e433450d41258b320492113ca3d044e08ac1208db4844f28f46dc82271b7d36463a083230642078c32b4d8f9b1e36dc10f8dae9b1f08d41148e149b1b065c6c485931e321d4a6c5c3ad074a2c326c4c1970b2615e262ac3a913652fe60f1824e8367166c3ca81b285db0bb48174be98b3642dc0d94a518dfa0c8237ac6f51e9128ee006800b0225139e81c8a0089c3139c2704a1f943e28ec16882bb18a928ee52882b91475287e50f8be9057e2fe26c2c83d09b5360e3df824c982718041fa45098c0214223e4c7c9036926ce2cd90b7036908f62a28a7c8477304c29f8545167108e6175904480cb165c2d9402980ca00a2112c2391b0626cc112823d0475360e11c8245045e08ea4d9cdad0462384a11ccd831366088411c823a9b07387470b822d1b61354e557854915750a2e025804f0515304e5a38539167d2f662fe85f91e9e0a3414380470fc928e60388a2a909f030c0cb8ead0bda09f44274a1d9aa628722f6c1971d5a17b41c54a2d901a16d250eca39145a28745ec4a3998262f9c1638a389b032a842a28a989afb18cc39e4d7b8a8a2aca6bcc59b073e01fa6bbc277036d35d61d48874943b0ac415a8a1c9ae7032c0ea4d71895e07526b6c1af004e159c0a24d6981a20a326b3cb130a8a2c6a6b2cad30a7e2b326b1c59b073e42e26b0c57309450bfe17f8b470a7a2ca26aec2bf05a22a9a6acc80d0b6d354e6a889e9057227b26a8c2bf1a9f0b2c55f4d4d8b2e14426a5cdf51b7a045c6f14507802a141a516c2bb056228b2398c8951d16098c1db87309a8f176c2e486fe9a7306646a381c2853b352c14e8b4b1a72353c1d88d4c853b0a7455b4d4f857a2b926a6c1031e55352e5a5829d156e0b2456747ff8b163c2c3a747598d6a0aa214ec29d1a72072c3ac83b506a20f323accaf7053a16a41da87691e121ac435586eb15022c1c172891b123e2d340b5858b1676111e37787e2853b2bdc5a78d4b1a722d2c0e581c9088e35346a7829d15ca0ec45408d1d16990a762d082e5074e0d445408b4d072a1c243ac889f0f42226c14e87ff066d353e0e48a9c9a9b0d9c5834d4b8dd634e457b8b4f079a0ec41cc81c903962d2c223873f153a1684572832d1132226c44e87ff0f9e14cc58382e5169a2a043848355072a0cdc14e87809a7305844fe4c738dd231ca40ac2e504b91f4e0cb87d282c305847638814932734e44c947d38b261f4a322c36706d20bd2051c6450146)))) (q (q (ReplayFast.packedGroup 6 0x247c2db88570f7e233c216c069114d0cbe1ec83db1376314c4ab4169892a0254256801b084e3a8c2c58554812b1a2c20b891f11fe02540b481d7095a12a44dd89ad1a36318a073d0bf0499025647f8417012a039c252893e81cf247c2c08095082e163c197877117e2125424c86b7094a12a475189911176255c0738d0c865f163c48f84170d1612542528ea3137606642f74095812a05a648f88ff02d2233a04ac8ff123e346c34585d70ba21ae424a8499012a23c421684ad12c223244a2859b0b6a215442b87bf218e108448940958ba2175c35c83b111fe1a2c69281c9096e24cc0e4891f1a3617442e480250036004c2cc85b510aa22543ab87011b8a06346a980950c9a0cba216c91f1a3623c4256842c926b16642cd896092270f641ed898b18a6252247fc4950e9110b668d8599069a16d41b983ad10ae22ac49a842d12b523c648f8417137617be2f7895691b7247c1ec802500360f747098e1d0a5905a62c0868b1c1e24ac492816911aa166c73a88ff076a1dc42da885510ae216c42c8e8b0f7e1e3c3c68e7f0aca162c3b489131c8e1c0467b88f1079a0d441b4873b0c62236a73fc7710ea2199c361863111b6000c3758ea311f2169420189189ceb05a446a892b1c1e24941c8859b0b0216d46bc886105820b34072879311d6238c6e78263017e23e20b4c16917e2162c72bcddf1cad05a6495819f0026008445381691232410c1e08bf10b1e162c06d890d1c8e02cc2db88570f7e01a41c888ff0ee202f4157c2af1bd905a6495819f0a06165c29f816917e2073a0b4c58f0b1624342a881689cc303fc0eb4e5f882e395e25689049ca70f0c0e84ddf882a377a23bc4770789360e6c188568a0b379c33f85051a8d2fc60cc8bf09c8f15144894e0f895e0f6400d83db004216a435284a30136044c6f5c76f1d8d346e2c0857f12811cbe39783cc92eb1dd416e90ad0cfe164c0e58d1b035e10f400d8deb19aa25d47238e0f0a0219241284e478eea0b740e585931a3606bc3a484ef0b46154271bca5f219925d64ba8fdf082d25d645d8975056a26426f5c77505ba164c0e58d1b1bd606ba707c6d3065d37ae2e485db1f96105c25589049bd31bbc7504de78cfe1d323e3ccf70f8e137a6efc555082d37362d487489b93162c6e3c7751d25370e33f83e49b631dd42a540cd8b2203340d749d58742275268dc0130042368c3ba80dd0cfe42b2687c36320b9339e1eb83dd0df6275e2c584fe93ab0e3468d8d2093031ddc0b0433985ca0d543858338918b1c241ac82111c65230e1ed83d70d0e033c75b421b8c36086a41dc58b09f11d260cb85931d4518de75381a289e70bac1b1832289b30bac1b183af0689134612684cf9d7e16da235c3ab0e8910a61d0812482d3162c48981690166229a0b4c0130b1e00842c980db0b1615ec01283d71bce10a46f584d91bbe05a441d857b099d10a621483d70026163c010859301b6379c67381930b1615ec6a387491bd211ac2b18855099f383c2d888c488530f5c009858f0042164c06d8de70af612ec26884cf1bbe37ac2148db113a910a6009856507b20f74279852c884f04c40024425882e2412211c237043e38da210c3b11e5510764eb88c3059e260220bc4170266107220fc3bb1a1d107600984150036025c20bc3d707b2105c20e841f0b920f5c1ec84170c6e107220fc6d71b911076210841f0852109472b44178846107436b8417084d10761eb83d91b91105e1ec83d71b9a105c20e8dc6884f0f641eb84268c6f174431b44238b92174420a842307ae0f64513864b1ba1108e2e485d1082a0f646e184170846391a6e2c3d907ba41c26e1c3d70b92174420a8dc507b2370c20e864b1b8d37366e184231b990c7618e828c8ef7166c1d2877a99eb33d42db4e4f8036004c04b4e478c96373271fc1df03c21e0270ec71b030d3866252890493b7292c4ed47638ba2176c3b1871e9c2f0e841e24a4ba1c20f64525818312c1384e495853f123118d632e8661055517362e185cd0d11016e114811d00b618d2442c04d1109383e2d882788c47188c12b4127824e2172704c61f04a538161c282a499eb11dc67a4df98a8a15f40b74def8d260d326e7c35719e921e622f88789b9337246f78dce9beb01b43c4487390e608b41108db29bdf39642128e649b9337246ea841b1cb9372620b841f1b91378e2c48486945b1664516907c9bb7166c2da8f0303ed37662b9856909ed36fe5998ad101722a0a6ddc3a701fb166407e4ce3802e338a6dbc381079936d60e581629b63430c0d0483b9076215a328c2ef185a19426d6c729006936ae2a485b69b471dd43d14d599ab2204a6cfc5b708ee34826cecf030b6d36562c089e4911f19cc4474d8d8d021bdc3a94d89875a40b268fc38d1a3d35f63b88f0c9aeb165c29f85b29ac30e540d14d5d875604926a9c3671a0532560848c9499a70e2473a8002825f0eb409742d98b260b62629c5a12169227e1d3889e89d301c42744a4187222902017c4af005d020e2fc8082980b0eac4a647458b321d142d94c0387420e741cd8c52955f2acc2a18aae97cb15247f74bb5872e06925cec399071529065f281a4943f38b45da4a1b8b32166c2cb8bcc93eb039c6ba48878b32166c50a47db873e221a373c0e70dcd00be017877503a91f262d1852c8adb15b46b0477b8f92) (ReplayFast.packedGroup 6 0x53c3e348db8d621aac2e848d58c4a1d4432e816a919f197431385d0919315f42d942398e4a08e438f48c780960fa41fe86050ea500060008d928ca3000432848c380023642292c0010a4922fe0008a3c8e8300043a048bb800235b22f6c0010bd91ffe00087fe8caf000432b44d78002135a45ac001185522c60008d429157000466548a7800230b2225c001089522260008b6687d700041f5487d8002266241ac00116dd1b1600086c48c33000430c4105800204122f5c0010bd5178600085e08c230004308443f800210fa338c0010ce10b6600082d887bf00041ef47f5800243723b1c00121a11d2600090ce8bdf000476845df80024182274c00109d1176e0008f468baf0004785416b800205aa2e8c0010bbd009e000802680b704f4805402b852e00ac02d45c980823c7223dc1af09f213ec025860508f60fe22a7c263017e0edc1c58f61000601c4333802d050d141600083b704c60bac74d869d033a334c396802714720a9224bc40f203110b65568abb06ba2aa220bcd9b162d00b6000802d00090f6e0078f7487b31b7469e43d7873e26ca196c38d1b3d08d61a88cec83830e446e740218e0e41f2000c1c1119e1d242d58001004207520e0c001004240fa03ec0ff077a3b2a010ce5f004200040e887490b4612b42a940218b5601f41ec83db0202128a00dc793076e25f41a88cfa80270e4470b4001846a247c01081c1126a16d442a88950026006c000807d07ae25841968e8f12990f5e11a891f0042070449a85b510aa225400983d711d60cb449943d7846a247c0e08001025e24ca11ac01b0002247c2c0857f0396230c4a041c18ee201f4846401380262492010c1c9003701f40e0801b004210744644021923e070401088bf0afe006c00988c7000201f42cc85b510aa225419688351169008600d81990b1e2f5200dc1c11156004c4638001123e006c11a8d95065e23241d68020846b006c00083db07ae164406b8687090d00860978def1169006e0e088ab0036008411a842d022508d648f81c1117e15fc00988c7000201f41ec83db1eaa128c45a85a9075237bc46441c1846a0704000807d082e3d540e7859101ae125c48944178026105a212c8550b6d08d611a81c1084a004c000891f13be257c4f189c5075a20cc2bf812f134110960e0807d0bae17442e483d907b6176c2d4842d0146128a0e0c07d083a24cc11a84250a0a00040e3891f0b32066403e858f12863a8c2c081c10b6a3d5442a8d151341141600989de884b247c2cc8013000201f4492890d04ea215444a832d106a23aa11ac235038e1094216c07d18c20002212c01300fa175c2e885c907b20f6c2ed80a3094616a42824235839e247c212823500fa0f641ed81990b56128c0888ea30af6163c2c58e470b6e215c3df89331aba049449e899706e610b2212c07d039e10762d683dc846b01f43808235083a10940098504804b0ebc0124505924a24cc46a887f11d51096380807d093e24cc384842489c30d8c77a44958b320cb2212c07d0e02127c499870711751076000807d1eaa04440e74243875637ba11ac3b51f6106262a290cc81cf032c14240958fea08d41218e2a8027000400989750cfe368c3ba874d0a0a12bc7a78319176d000600088cf0002247c0c48da31a36025420e80e70b6a215c3df90b111c5107648f8e0f0b2a16642cd8597126a17bc4ed819909c2377a0c4c09503110f763b88f088313238c49282cf114d0256471891f0312160472b841d10ae1efc2c585c907b2004c1eb83dd072e2ed40d180af028e13fc673820f092a12c404a89050e8604cc1398db31c4a106c711441d923e16d42db85950b32166c29b8e131496072446d8dc483130004467402586c621f2000c1cb0b2625d42eb85c9084a1a243a980011a8e1ba43a88771123e26fc3a48595004a006c009802101ba071c1e483cb035e168c2da8147062a062420e876310aa215c1a48895107a24ac7508888884b1d2400084a50b46153c2124417924a0b0c4754001882e065c2c68ea30b2a247c2eb85c9004a006c4ba86890ea21dc40e581c70b46125c0c48e130ec616dc42a88951256107400088c913c20b3c4c540019c5a01f4383800103ee3abc4aa40018e0e23e443d80010d7a2672454c7071bb5105e0cb858d1d4612942d18553082e3862444c9d31c5a26a218bc3cb04b1039e45488b1062e039c45f45ef9c1e17ba11bcc1910ad08ce4448233046e087c71841f39c5a3c0c843405d80ba07ca11ac235043e08dc6dc407d80fa247a489c01b000a3a8a47fc0ff029523e684e8c050eb923c60b381ae91770f641ee88f91232169c0c185348bdf12ac4dd4577874e0d3203ec57700fa1b3c36490ad1a36383c34586a91266335c4754577894e01f2271c12300091256126890c839b360c2d7409587b60f5c6f1407d80fa373424a84ad092a073403e80950aaa154c2d284e0892b075c03e83b5012a16a43b88769039e06642708576865f1dc404041cd8036109a0d0c3ad0e8905a60a380bb815e068203ec169092a0cbc20a8e4f096e10542e885c907b20f5c2c78ea30c96073403e80ba865f247c0b48495012a14dc27184b70b6e163c42a8ea303320cba271c169092a025434585ee89c30f6c1eb83dd09c613844eb45ef894a14dc48f85b710aa22543a489330b321d741b9890d0a6e)) (q (ReplayFast.packedGroup 6 0x13861d784e080b7011c02d46118b1e363228fc3810c2110de33b843687130e2428f42e983360ba20f3c1e7132513961dc84e48f13141c4284051982601423c2c3bb11611d762fb8ce88023004466f430f832e0c3a041c5f701051c160868ba08c7f0eec41a45dd8b4a244c3b445d98b4a174e1da84768a9f130410fc54d11f1007e2bf8ab1003e2ad410f858114d911de3b8892507b9087e30a8a5a803f15fc558857d1566007c2bd8abb1b1a0c2455e8e8310aa3a2c4868403154e087c555433d8ede1e8a184cd8903ca227210fcff30d6e223c21f41e5901a3a0a0f1c16d2031008e23b85b28033237c2ec85d303ca079c0f1802306121fb4142866700060cf400f867f07161ae41e383af0792087c14a812300310a562588dfb052a390210fc7ed0cce000c19e81e503c60a142e985dd134622cc4c6812d17f21c8410f433d83ca079c1da838a8613237c3f6802311be23ec33f88e705822482011c02311be0c2447d402391be008c00f88a2804707940f180e711960e44011854f073e18fc0f281e703c625243f682850cce02bc001833d07160efc4e3454f92be07940f381e312921fb414289590cce02bc2c38003173a2902011c35103ce153c0114695877e0e2a31fc1ed12f9084e10985328c37186c799433d8b0e2902184c3b11299007e456894d0d2a22b40f18399003e0c241e383b10c7e0cf200fc827077a1c1400f89b7057e266a382c8ad0cfe1fb234ac88d022a1c141da86948e0b2234413401f85ae0b0c4c740198032007c0df81128e0700bc13c46959286073a33ec4c117ad0d661ca8068867b248449788e710662342185c38d06b108963178224861306644a242e786ca3bd2011c92706a20d5c1b0802312cd07be3808f6c83db203c0ecce8b112a2312049c91b0f1223d40e288d1124e00143c4819711ea19f4049802303ca0dac19d894307320cf41dd83b711f625541a883c5101e3a2c2dc859b036e017c409880d10221fdc44a86e903b2240448480cd028e23b446f88a1125e239c184830b20fa1d74381870501d20b9c0f781ed0d2a1e12480c57f0b6635d429b8549122a14c420489008cfb001447d802301260d9447a8789038a0d4437d867d071e237a33ec67d078a204c40689271236243c468859b210d22360cc888c926b05d449a47898f12258a462c533196e42723c4c00511f623d44af88df0566239a049c91b012622b44a88093033224dc756839903ce078c1928147111a008c1b289270f120d44462838f078a20443df8e87119524de011800506d61e244aa89270126008c1a880050772250c0eb895f12c224dc4b28101029524de2c08937056624ea4b2cd75122925864308793078a0e744734951838a228a33ec39f07362542049c789115a008c1a8800511be2344451838f12fa204c406896503a2246c2cd89430b261d4c04985b3119215fc487890912c219f43bb40939236249c0f185490a8a2404487809312c2094c324877692cb0b744b1c00503a125861dd836b03ce078c0ae832492bf07941de895a92ab0e341c7897091eb22b445148c592e624dc4c4839b07221c241e28637101e155c67548ad8f120b2c46f488d87823ab23c4c00511f50d663e28d208047008c5fc8d2908a2240212ec593035d08961e2888d0e75008e5fc8011003210543c44005800a0ed4497800504ba0ec4011836911ae239c15888de8047078c002825d03ce0c7c19085dd076a0ebc2e9872111ea0ec4112821f0046261c4628962843f078c4cf89650e120d64719821f1c3d008e008802305620ad445686fb1b6908965fc825d044a078c0f3831f0642004400c80230df6058c0e5896e91eb00141d788f48527225440182930eb9097600283b311a2097400283b5125d09760028955000a0ebc4af88f5073223b439f819504b9257e2d08005073222643e581b701ca0e643ae83c9096125561d888e689630a6c14b8df284bb0b9412e88de844b0da469440059286004400f801903ca079c1c5800501c2368c2b580030cce1d4c4aa85d3044a12c4796422583ca079c1c580030cce250c008801f00320014070877d03c60f2c4af8317044a235a4afc011003e04b406c495b81fe0a924abce150456389a4aac0110032007c0cb80d9000925360f281e70fda29841c549498d0e1fb24a2c3b31d591b2e24786ca9287065c75649418eee1d4249fc71b1fe5199633786650ed615943a8466587021d442b486648f4b10fc77d462d8e2e1d92189c3b71e5506760fd824e826b02d40598b6a80ab015466981310e52015609a805507620f340ce82830f4906761d881351d32098c14383130ea60124754859302623d34152413584c60a141d88eab0c0616f475688a718c1015613183b100aa18b4669838a80ab0ec41318055050e0c441c5819d019e066409a419d8762098c02a828706220e2c0ce81a90262312a02ac3b104c6120c02a40db855632340824015802a002c06d493d82ea0d5438583a51d2924d629d8be284ef09dc0da49338b0e02cc52044078d0e101a447c26b111d24ae29e85b6924b23543b4491f8b2e232226fc6ef09bd2466264817b0a5d007600e80171185244e38b87110ba124362cd86e6920b117c3438ea901ae12940ee8eb691f310243e448eb8a7212ec2d8901509bd238e33388768c6f0e4431b80128ecb16943b247c78b0a) (q (ReplayFast.packedGroup 6 0x356c7c18d5686f323f412e85990e7e034c06680c503aa1d8c30a85110b06433421483750e020d4449d837911ed160e2be88c10b0617a4165897e8c4f104480c44ff8982163431386fb198e05742408fbd09fd0fa61f48c90924b3e3c29a46138c26247246cc25d0b26304464846139252184c2be89110c2615fc46c890a92371a7c31648e985820b3448d48d991d2185446648b78b4a13041e08763093e070c25085348c2723a446685930c26176449846138c2623f2313c59309821bec0ae854d09f5184e47488cd0c4e24c42d288b706ea166c30982d711b224f44ae48d998421dbc49148b786ae0d8446c88f70e360eec173462791d224ec49883750b36233445b838d0c4e35646e783c512a624fc492493d91ce1dbc85189470566252a313c8cd038a30843b78626908f211c03348b7929e071404d88b705ae269a49dc35d11dd23a603289169093164c30048478a9a211a422c18311a520261ea83d3032a166c34b4801899205ec0a98ffa8fa3136c80a85b68f8f16dc40488588e573af442c85b68b07144c4e585831381144e2be857f137914461e783d514521ba44e7857d202e16ca19ec597079e0f542be908711d20dd442b872b1b09019646689290a22071448e80650afe242c2888503114a144c3e3893105ae0cf44914627914a0b5c49145118c4e2474032857d122215fc48583d111a6144449887710fa223bc0ae80cd03a91f4648e80650c4e0f4428889310ee223f41cf835d071a0f140f288128c4f2474032857d122215fc4858611079e0f4485682dd0a9619cc37888ef0ba21f4446985111262200438588f70f4a189c73284eb1cb1200648e83d507a235344248801127a23dc38c87a50c4e39a23e8c503184224c43e38513838e23f2032c91d07a20f54289870100c9184e46981c51149144e48e83d107aa144c032cd4d1d7a21640324513923a165c28187d11262144c494870b11ee24a43b888fd123a0dd4422835106ba244447782eb17ed144e48e859707aa0f4461088d30c260eec28988f68fa31f44494437985d624741a483b911a60f541e981950d2d0dd61ea83d30b660de442a837706ea158a262c4c510f124de1e783d507a635bc6b5869686f30f541e9802306f20dec34b44c5898a186249ac2cd12fd174e2c585d2925f16b419a49278b520cd2300c5a90ba50ff62c988c704ba013c01c83fd0c023242474c3d507a23534760891e908b15f42c984cd079e0f541e988c90aa2215442b883d09ba136c0a386e9035e32441f48d5f1ab6158a3e8c84506f21f42422c73f07aa0f441e9859d0e0e2112238c3cf07a602cc2c3847091c3104404b45059b9e0b341e2835106ba0b0447b88e111de1414474450b8a1607da492c39d073e252a3e3c7c7125124863748c909237265483d897a92330fbc86b491583061c6c6804847879e0f442048467122639541f787628f8f0e843e889168ddf1bbc3e347d187aa0f442ce8707180e40b2289c1750a2621243e88402827f1c2c1d28175027d144628888471b11244e2d38f84921f06a462081668847108c4ab490984fa12d2052c0a505d605742f38480920312040ae8c5d04fa0c7a47dc1b1111f067c75d42ed914e4142052c48105d60d943d38405014a223c45382ec8bcf331c37d85e6911f0bac1b287a71056009a116ce4d1bae08b471e483784c60bc41438eab0092009a216c8370859084e7458895042501d60cb803508be16ac08881910af218cc65c84c51112223c03a898291eb233c476cebf06b1239e33f876f2159237e1e983d50fd5155e1db90a68a2315642ab87070a21236e37885ef11121cca46bc35706aa2bba434cafb06a62c6a039c07310d10d062fc86210dba0d0477186ff181e0dac2c585d882c7011c69a816291ab0ebc7b0834b070a1c0469882a691a316dc2da85990b362f4c2a28bc4919f15fc5104335876a163c00242239c760cd47064221844236f41118e1a844308841168dae91970efc75848bf81fe0aa232fcaf114f2053c59044778cba197a002c00508ed174e00285d28bb300142ec45dd800a1772447c005111d1e9600287a49177001446748b5800a236a459c005122522c600288d48a0b00142824001800a0002328c0050ca122b600288be9157001445d47ff800a1ffa32bc0050cad1f4e00287d289af001426b48a7800a22d23c2c0050f09139600284e4914700144554889800a229a225c005089521f6002888887d700141f547f5800a21f231fc0050c7d1b1600286c48c33001430c4105800a041221fc005087d19c6002867085b3001416c43df800a0f7a3b1c0050fe91d2600287628c2f00143a445ef800a17ba2efc0050bbd13a600284e88baf00142eb416b800a05aa2e8c0050ba1009e002802681273ecc3a7402b8c2e00aa00cc10103ad001600c88a30009006647d8093058a0062049c8d70126228e137801887070e0c2b8876a90e721cc71a8e21044637020dec16d037922860fe83e48e67043c15445e58b1e1d4a014c5e50e6600a23bfc05f01421dfa3a5c2f1214118ce26188788a8f17e42fb874a8663003c005818c82ef04dc198817680f718cc03d85471ba1223e45a8190911b0d740114851876e381241ac3bb1a1520ce1d2893480431664010481d83322072413c37f1c0919963b786648fdb010482047a38b4e246200ec00f0039) (ReplayFast.packedGroup 6 0x243457140058b520012477c1c701b51b7e11d8b4281b72d0c06d84a70dbd208663e8e2d18f11b7e4108b150dbe27ea460c57d0afe3262410c1d701b623bc58a89fb03aa2084415c8cf165d2086410885510c222543c98b471c5a34b415f88c1189a20ac62348ef83ae036c4778b489217098c3c148ef879e07523ddc0d1004d16f61788026890f121c5e640098f76002206dc9fb11de2c5204cc3bf04c6065c1c58b8901321a742de86830896036a481c5810afe2e0a47ec6830cea1742415c36503f20bac415840491ef15fc12148ef85ae2d12474c0d5001d21c6692849e90572064415887104ca054c01348df9792234e1678b9e908b233416a8844919b32bc7338c88918323045fd82bf17d5230616882bb18ad22f63ca8c3c914b32bc1678c3c90c7218c5ee82cf1811218e16a82c71871211e4238c6d059e305a423c2c3056a30e2422cbf518161c24606480990122fac16a8c6c90130b0c15d8c088fa30e540d247c7921a3a2c42a879d8b3609d21f9c3f309f907ce61d8c35187a308c2cc81f28ee71dcc851479598761c24611435f8c620d7c39e4245848a32f2058c0b1016a02cc5b440b1985e02c45c1477f8b361e54486401980321dfa2e0c0190b811e1e00c878680130064004475b8032218a23cc01908f11d565d582c317910cee19d8ece8dbf0b2c56643898772414445383890d53119c51f42398b7a08e2306cc0b219a2fd22cacc9f219a3212282c243168913c614d811e89d711745a444cb8d523182243cbab04862f2223ec1f91d4a06a43974471959a0b1c55a446f93f62b3415a8ae2885f164c6e343d5815e0972007c58f1d52117c34385790dbe1de427886051dde003c26543d3894a154a1e8c77118410f3e3b78c2086f7164c3438ea908be241406b85e909ea121a1bbc5db21290dd617583650f390cf6131840683df360c13a403987021e5a00cc019125211f40f78199067a202401a80190a6e245448e89290a9210bc01c88fd11ee240c4858357073624cc25688a4867b24741ba8019925220240f7809b124613ac4048019067a0b5c47488bc867b13ac1bb880903de18a475482c1059a25b200cc019007224742c083cf07a616dc42b880708de199c488837719890066275891d00720cf42db88610f26070400c4377807224742c083d50b2a16cc1e981930d2e0ddc430879306f620240f7809b07a2141449143d1901207bc04d86e9007224742c083d5079e16542d98857107a136c42a8843085e0f444d789b90dee1bc423888b51356127c30687011a9a26c22cac6e9101207bc2178039123a16041e783d50b2e16544d8809b137211c44d5860d0fa226ba306c1ef0332162c4234595923a165c2ca80198032245a2cac039072224746ac8dce803323dc0f7842f0072067c00c814a89d710bc47e4471923a0f3c1e8862f0f8e10aa0f7c1ef11a510be01c891d0b02064c1ea83d30c1a202421784eb0ba6165434b442f901218340f7891d007210bc2ca83350b6e242c46981c910ae22944038470885f20243b8860d007224742c0819307aa0f441e9842f0d2d183630689310eb607bc2e985ad11a507be42281ef0eaa162c40485d911f9202630689308eab20240d8860d0072067c3aa4809923a166c01c858107a21d6c404842f926e361c6bf842f0aa921160d88039033e394a3adc375123919f62d485d283df24a401c891d0b0219f40f78809036218340cf85511b0e1d560e88771126119f60d8860d007224742c0819f08fa20240e884eb126111f623e891c89d7162c1e787710c2635bc2758d868c1b24742cc80390b020f541e990db0c19199635585dc8c2b130461246138ee21d3a2c1cc59114d158e2638608888f0b941aa84468a2f1a64332451388ca19d474243e9819606ba196c5a70ec6070a01cc91d00722332032c62106f2193201cc03900ca0dd20eec32d03ba0fa412e40d3818a034c01345118ec222c21bcc5f90bee3242185c4110f91019649480390a2213fc1bc81970a6e23bc03288d3038e23f41d0830b11a616643ad8e2d0e0223dc4228d0080cb00e42a489030982166439f8537032a0eb401a890b0afe237c44c80648a2324a423ec53f122d0de62c68537126224a42a4853f1206245c2d285d909fe23f4477893b071a0de4469859b073e09dc0b6867c86f324c42c681970b4a13042bc853708ce0de4204891286f316340c087630bde24621bac9110a8a24a20f7c1ef13b215144e441ef8a7e14e44e7406583de1d6a01cc0650072245a066cda303a900e6309891d119a00e40e388d30e7e065c0668035101215f448840cd92161cfc2bf88088073184c48e88cd019a23f401c8197006a16dc0a38857107a0dd4482897f059a129c4e64375879e0f542be84dc865b013c7e89037192100e62cc873f079e0f541e883d3121615fc2d7885510ae158c403846f0cce324401c8d5b1aae13bc7c140cd91fa0dd4466891d0c26065c1968035019a17a412e85930b321cfc0cb83cf07aa0f4c2c185b30d2e215c41e837919221ba426d893513990de61e783d1090a11f46ad85171aad0cb6309891d06ea23342cc8755065a144c1fe8777126d0cb6309891d065a23321bac8cd0c26247447e83790a220cb627f83750afe270c19689a486eb184c48e859906ea24ec49445118b321cfc1e783d507a20f4c28983fd0d2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x211623785930b4e065c0dc861910561ddc85686830dfe131c492482b8cfe1eea410c00d1013059c12e47bb81a207ec14645a984c60ef40cb846f0b520e2c837817b03211e562b687c88eab131c7b646a9871a3502306d095004d178606187ba8b53065c13183b71dee16a43bb82dd215a16c634186fe8b5319fc6e18c910c0e1bfa2cac67f1d5514165aa8545168113d67c1853489870bc41c544878b461f247b7852a88e32d045868afd16aa15141a9838d19e911be16e8c910cfe1dda1f2c57d0afe2efa19dc5db07150c0630c818105ff1d8c2ed86a88077101c06d83011b8e162c2b583111bce19fc1d983cd0076098c6e18a230716181c6a2403b93f6001418880db060200ec17f86eb0676343c0408ab5057631bc62388f518c90cee5b682bb16c10bfe180803b01b6371c2c583110dbe15441d983cd1bce19fc0028081120627ec53f833b05fe10f4511831916920994146860d1a4e363a17fc2ff0b6216646588ca51916111c63f433b8b2a3282180c005039e0c041318d2f01b60c4419d8081000a27ec39183e50a9610f42a886df108a39ea180c00506760c0221ec369176d0cee06d83b303320c4405e80e30c4a10f4131833b19a910f621e831101c602f406d83b3000a2f7c5db443d86220c1c2c586df0aa227ec06d8005087a02f407186250766066404087250dba1b8c3a6838b05022edc2378cad1912328c2238c7b06d22022237c2c318ca02cc6f6443d971a0b0c5b64407800a073a188cb4313f6001406d8771062229fc56690c107db16645a44301860229fa188c0db07960c4402a83c90ee200144fd81cf0e522d0c131838b07da3bdc68190111a750fb61f28cef1d510f9653f8b491056215417f8895193e38b464243018b020c045a4431193f6036c3ba8b4505862b8a180c50515c50bfe42a8857112a1efc1ac882118fd0bce40c8fc3064d09ce0fc8ea5051a1d0c3074005800a036c2c98dc713f611c406d80050eea09cc66a836907621bac2c98dc711de00ec5a38a9b15ea2b345828c69169109ce06d80050b26371c23741f3878e0da4839415b887e016200bc0170016059a01dc45d01b5001606d859302b61d444fd803b000a09740cb8863101203441408cd507620e2c18782a504e60db20adcb4301b60f2c01d89fb02b6324443181f31011085e7168b0483e70154485415b81b60f243b8803b000a0974477819713f6218c40480d10502085c1c582f10d8a214201dc0db0b2600ec3a886eb13f60584002825d11de056c0f983b1042e0bcc46f421781ae0a0449841f39222035c423415b9092036a01dc8ef01b61dc44fd8b4314360f2c1e4800504ba065c01d8c9102b607cc0248607041e035c13e8915071621547458895042e24345718933017e09ce17886c4842f286c3aa8bcd123a085c46a82f1060107ce3b88b4304e607cc42388a51a120bce3ca889d101a16dc151d04d059e3592139c75507ca237a10bc487017e24720f9c7711686035c1f2891082b727ec06d88ef000a1dc45a1803b07960f242c98197198e1b7c2db88551d1622540ad8385112a2a6c5a38b491c5a1e5c582415b9e82247445185a880771d0c3b8825d143600ec0ad81f310aa225442388a511be34243ca41f38b6e245429b8c7482b71b7c2db885503e6211c4528d0911a6231201dc7710e860f2c1e4825d032e035c1408911071624d41788932800b164c4fd81a9080e056c16e891701b6101c1d8815b05ba3be42c987510bfe00140d481970dd600ec1c5826304d210f446d87230dbe38a46f68e7b04e622f20adc4070352164c4fd815b122e056c06d83cb080e27ec648821710c50956345856c842f0ec40d4826300aa0a1410b890e82b7036c1e58005080e06a4477815b0e863aac21e8255049e094416f8fa3069509560ad89fb11de036c0d48407076200141e587431d5610f412a892309ea164c0cb803b071609a42f7824f0116325a12ac197062a0e2c79a82690b2622b432b824f04a201ac30f82a882b7036c1e58005080e0ec40d488ef032e27ec6488311090205540ad89351a92095412782df068a0d2c1c282f320220a9a12acb43192212040ad8d49119a14dc17f8c910b26065c12a868107da13dc15184c3182a178212ac93304d219842f7868906f20952466c5b710aa225448e8795914a23343ca81f6926b3aa413189331a7602fc77b830120220d2a499cb431263286c48a8855112a24746998b488623036c1e58005080e0ec447789fb0622243c491c92303e524a644486430815248e4918257049e0de4026820e92470b7c0209091068907ce36f8b430b6e07cc42a8895123a233645282cf119a07da48ecbcd143e2f2a487c19704c61f74487431181b61b7c2a883cb000a101c1d881a911de065c4fd827902a6056402a891d06220e2c13488c3125216dc42a8923118924a67b08a3900da0fda491c2cf03e5231644a8e8b17922314657491d81b60ec44fd860f192a1b144618a5507ed245e43182631a2d001606d84070762164c002440781b623bc4fd891707020ed41e481611222101c423491781b623bc2c989fb000a247448b84a505fe16dc42a8e8b0b521d5248ec9fb01b623bc2c98005122e24462438a1b12222452243cbc10afe121a48cc15506ee17ba48bccab195231ac43f8bc6922b20ac2da857f1941244642a8e8b0b53) (ReplayFast.packedGroup 6 0x75a0d5c1bf018e009a042c08513f105561338288809f098c34a400b8016013c0ea81970b4a13042c68154809f0754005804f06e21c5c3888057021a16940cb81ab035206b42f090a118020e1423288b311fa324430382868357002c02783710e2e1c4402b8107021a06ac455868511fa22cc6488607051906ae005804f06e20974026834e80bb0a24146804d0bb5013e0ea800b009e148c0cb849f0b26122c28c404f85fe102420a837f027a06ac0dd800b09361c6c0ea826f07820c040ac8041009a013c1b583151c5e386c7218e451b7a088402e449b85fe0dfc09e800b03aa3db4263840907820c0424f8159116a0de442542ff86fe002c24d85a90e221c5c33881d5027a0f0417f88a5060116a63b78f6a89370dec25b437f8b260dfc0d7407f8b3601fa1b8c3c110e106ae0ea8197001616942c981ab098205562bc821507820c04232846702aa22dc46c86f7116506ae0ea800b11ce06ac1b88d66869f1c4438b882a83570d3c2c9800b032e06ac02b814b05fe201418a836b0b52352c28c852308e3122c24f41ab8016164c2d28197021a06ac24d85e0835716dc4308793001617c41a788e703561c1416b8b09057e11c41cd8d1f189106ae12e81b90782164c2d281970dda1c6c0d586b1124a0c04263804d105723f41464705801606e42db885907820c54438878d0e021c4438b88fd19221ba439c8b1a8d0b19d47e08c90869f0d3c0ea46778b2621f43588c9111fa14442b144b58b4a406425187110e2e119447e88ac869f002c1e0880106f60ff418080d1040605642d4805286030c043fa4315869e0c521b8c5f106e211c616b82bf18ed0dc62a282d716790d3e1a78b0b06ba2bb218ac34f15fd05be1618b18801705bc0058a0282df0754237816f042a130423883a10b260dec00581970b4e15e423284670bae1d8c20788630afe27da0b7c00b03760754238800b06f6297c0b788610f2610a43808315096a19dc0a5818310560dc41a54677949e34b452244b587420d3c38483c5071a292218ac47100160dec52f8429100212d44f8814b0772186408680d1062912d63848a0088e3002c4f941d3874221540e9886086ff0bfc0ea41bb837627e21a7c8d710d10916175834e840f1a1433b85d0837f06fc01341bb8a8a280201ec2450459002e0ea800b1002169c10381bb096a06a406180d1004e18643fa841102960dfc23786f310a21c140fc803d08e121462aa90d90a5a22042b6422b9cca38ec738822b1df91e8e175871d0a491c1618f836f011601da25ac25d0376081c0ea800b1002056425a85550c321fd41c090950cae113c38244b583aa002c40081590c3207542d381bb0016052c0e18381212a195c20885310a5a15b4263888088f712d41424441889e110402941bb8016075440082ff030206ec18a441383021d8c2ed80ac862b065c12e815908de176c18a838a85ff030c428420789fe002e00581d505fe104c1038f8303aa169c0cb859308de11ec2bc85351a2212340a5447b88de173c2aa84c711fa11c685684ab0eed081e00581d508260bfc0cb8593040e052c1dc88bd105603441b881af068a013445c420788de173c2d38d110f4614bc29884c708221bfc47e82d1040e35a2209c2ff0322169c0d884710a6e15342db88610f26065c2c6806708ca067c23785d7081e436438e84131d7511c62c684c1032e244c47c841100ce119c2f7847a85ff060c0dc82ff042a06c40cf84711d750bfe0c0817b05fd06ae0cb84c905e224940d590a0917b18642648f8f0f91228e2b384c911e1212e425804108a9118e55783f68827300c5aa8d1f15f9002e1bd800a837f176c231400b837e15fc00582150b1a13040ea85a7032e15e423384650ec611bc2eb840f122614d429b87011622367420941bf801608540ea81bf02f60c020dfc00b042a163426081d50b4e065c0df81c306fe0e642bc846710c6104401385ef0289218e26085a7122614d429b8701024906fe005858d098207542d38197032206fc4928f8f0e02244c29b8d5d15b5002e18d800a900b06040bd85db100921460688762908f0afc422c2d715cd20160bd876302ce030c0d785690159189e131881a8b53034427ac04104b90b460b38027018609720dfcf8f10a1002e1688d6703aa169c23785a9108a06fc0a58d11001613d4313400b801620120dfc37108de07542d485930b4e065c0df81b9021a201430c84c91f1e14d468882f10689201623783710b26034412e8501009a2014749887317fe0b0c5f3484588de169c415814b1a22211427ac4c902f613d43d1484588de20ac0a58d1106d6211c313c1670c4e097434580c30e8a0e64196482b8b26169c0cb882b09371324216c48d0af10b460ea85a90b4e065c2c9846f108a126c216837108de3f042e781d510c6228c3bb86b91ca212c416882d717dd228e0a5906f032e19fc451818103760e2c2ed80d104ba2296026828c914741441c0878290c7075430c810d01a20974280804d10c61ddc6f2811d1b81218e33f828c908b11bc2c981d50b4e065c422849b899205ec2bc88511f06126c3d1814b1a2121463e485350a6e1c04214484590a20752415c46f1f82173c2c98619108a20ac3bb816a90a3166463185b50d16215444a84130e0221140a5836b0c4e211e06881fb19ba0972313c16704ba030c01387630c4d)) (q (ReplayFast.packedGroup 6 0x2d740e78f391eae044c75282d18156220c168411f8b6e1ecc08f43e787ce005c051806b122212ac04b81fb007e0a343688914869f025c1a7857583f600fc142838506890f9e051800b1222005c2d381b902fa02441e4834f8fea1324227884a843f215c3df834f024a35741d38ad882fb01ac04b81fb007e0a343ae8623122a103c32a90d88147005c005891101461dd439480350e5213041e4817d0b4612dc2a68575081214ac47c834310be0e2a0bec4c10372087c0dc85a700bb17f402e90d88147005c00589110146129c056c0ad06f6073a056c17d0e9602b20bec0ad0e5215541f38a3b02fa073a1f3c1830b1e1a1c69588bc815b12942aa80ac81471ca43dd801700160f2448886490e9628ec5ae81cf0f4620241f3864306923bdc7a0868501450f9e48b83e705a120261bc893a8f472d7451d807110be3d5c75282d08e971ca40c181c70b4e0f24204819d0fea13243a5853502ca1c541f380830f45192639487bb002e002c1e4891110ba19240e7905f02cf10242d18b5d02ce09747ab8917049e190c323827d0a4a0e2c45785348c93002c48887bb002e2174029c19d079210243fa84c900a61f22185c5a30a5e0c2c4578a1682fb155405681c716ba05f4139880882fb241445240ad8bfa2174298805d84ae18841b8401780ba36b400b405d80161dd4056814b00ba005c25b808b0122073c499817c815b002c3ba805d002e02b4005431780da01bc7c240ad815a153425b40ad898202b401f884b00da025c7b684091f22307c4c2844501ea435a056c4b70872022c04880ad02fb163448c81ae80bb005c02e866d0069017600b89110c920c5c26084b70a9a162c12b88f91eda190c221818502fa235c38a88fd00ba435a482c71d06e1235e0c289328c93005c48887bb10d2192412b48698a9a130412b8f6d0c86110c7c88c1f08ca175c6ec47bb9222235a0d5ca8d03ee2baa006c00d127a3dda00bc9110016005c0d586871a563aa40a583c9126e073c2f482730d0a0a342e7886903fa251a367c00b126e15541fb85431b021dfc2be8b3f0a922c820d5c01700161b3c3dd844f0872022c0488937015a06ac0e385e90992054c76b89248f771b3c00b800b0f76241447747bb9bea1a1c69546cf802e129400b84a7002e24442fe85a30866260a00bc00b1222005c0a581cf12921b3c227808b012224cc12e82731eb6228c42546cf8aaa12dc36a86cf0f76025c6fa806f0ada212a4a4c8d7062e25121a4c38504ce0d244a3c7150ba1251602984090296073c39483c904ae190c323875511b6099c7a0868491b71ae42e88c1f0e2a15ba3aac5a30dda1c6c3aa88b491af12dc18bc6d704ad005e18b8017089e155200bc00b1222005c36b83170d9e0f2425588d6810f169c04348d791ae168c2b688db0a5a3ddc6fa48d7887201bc46b4317802e1b5c4888256802f244425b8017089e014e2268256802f12dc20485a30e52002c1e489111286014c228808b0122005c7d082f3010e3b641c5827d04a1021e0bd85db1269005e0568273002d014e25b89430812168c394800b079224440298fa1062e073c1fe84550c86191c17986850a4a174429586dd010e324212ac50504aa360218bc3c9049e09f40fc893484ab121c12a879880a712dc4a18409001624441398017015a05940fd83170886014a00bc1c7002e09724a1c4090a6223e47c8856c927b0674196493b83fa0c5a179c1f905e524de06a80c701ae238249acd390dca14aa056c3c911c2073c13280ad0b4e3a9469c856e9267052c0e785e1035224c60be874a924b14c429685a51a223aa2311c1fb122a3c9414645fd8c460dc21ecc28d0ea607f41ec86fe86e3095c1b8824e8867095c12785fd08650fd612383f50519248e1238f4e830f3ddc00a8186923b07f412948cd8992176c372457593ba23e214ac8cd069a2fca0c3cd35030d08c614a82d515cd08b62ba8524807b08b401e8dc1046238d248bc06b04ad24560fd825086770ecc828817b05ea0cea45bc14b039d1bd645b877f0dea01fa489c1b9039d24461e5800a88c702740058729039e23bc01a818102f606ac11380d508c5242e1e4838a91df073c1e489b48fbb066c3ee48e1839e0f2419648df83f2183c75248db8b4e070c0c0825711af09440fd809691a72a8c3bf8aea919b1dfc5cc84b1875612c41a641198232369408e8ddc8237375408d8df68233046c08c8da0845337541148e3a8a872b842a18adc918b3aec45cca8d04862a7a45bcb991722090c5cb48a59eae01c42088530910b2a9c3bf8a8890e70a14438888482cf2d7451d816690e30a243018284841b21cc106822690d3059c2d48d22900b201455342078a3a1ae410381548e0b168c382838a90c7166455146e58dca0e2a425c8f911c21f22292c4c70dca1492415c091096d201655c824315791c16372852b0a5e104476c4017802e3b5a34ac0e3017a1c4445a46718b4a428a302c1bf0d8916c61918c591e1d16a60c2817d03550fd601f8f4e80a30fd430280508abb157484345198a8a2cb2289c58f1159027e2cc809f1a59126e2c0857d16f10dfe2b384c70e9e16c43a843718bfa192a1a7cb3715fa0d6454343018b16168c37686ab0d62175c3a9905911f90bfe2c584c10b461c4438b876111fa144c2eb87528443282467b8a46837f066c600400b8016) (q (ReplayFast.packedGroup 6 0x116321844d0c8e149447c40418016071c1d98017000e426460f814b0ad2119c19684b7091210540258041008a1144227809121ae08ac2b7828b0c92141438084b101fa0b541d38c508097001c60f80170016122425b83b308ce0cb423285692132046402480f50096435c12482310c92046c22684ee8493005c25b856904a6190c226816b0add08ce23186f4800f126400341879e263d5c1424047897a0f3200ac3b50bb9001e00b800b04662edc0c388b706da00548248bd9000d00561198187002a213404e84ab089e124400b800b176e0db40238043040a4104332886d0a61011e0c38017001608cc5db836d002a02742558415089e12442d1868b050a0a341c28381039e070c3f683250bfe19942a5828b0456192428284b10aee0b546284015830e005c0058233176e19b4124801512660db4245869b0d421b242fb82871e9e0e1402386170649122e1248187002e002c1198bb70cda0db424585f7878e2422245c187002e002c1198bb706da12dc24885a30916147444084ef0982153429544ef812a0fba245c3b50d562d8c2ee4249802e04620c3c1870d9a002c00b823309de00540c38d37176e19b42558fd304a609f437581f31bcd061e00b800b04662edc25b81870c3e092432386650d72099c31d418789de122c24884b70466002c00b843d0dd6168c336818705060a04129844f0bee1474440807106fe14aa2fbc3b5126a073a0c3c491096e08cc27780150016005c21e86eb176e168c33685f704a601240fe86650a3a220419d81870a9e0dfc29a4665876a199232ec91d0d2917de01f892289df08cc2fb86c905120a341c081fb09dd17de00b800b04662edc32e861f049217dc142838104ce177435c465d8016005c1198bb7096e091c0e783c7082617f60fd8252848f091c0488285070213be20981ce86870ebc77b42958fd20462119c00b085e005c2fe82330c3e1ae432e90ac846717f428e8f5d0016005c2d1866d0d160d0c27782dd215a164c14188bb050222c411983af10ce130446b85348467071c119836d078e0c3a119c3cd04660e64231829489df17f428e8f5d0b46005c00582dd215a164c12e88bb1a2e22c41c083cd061e3f2c80e86fe868717f400580170686168c856859305061ac21a1c5a30a3a1bac4408f5d038e0b74856825d11761b2c0fc86ff09de0d0a365c25d05ba0a141288381061e3f2c1a146b184a612dc245808b037e17822fec01700160ed42d186b10ed2127635587d2845708ac6fb43ef8c921b3a1a1c5310a563ddc26088a2844f1d443a6858b0b9d06262bf812e802f17f4005801719e204a61e580550e520ec413181cf044e0e2c0c484c10a9a153c7b68343025106261d882630716164c487825d01a206241a4c5a30762098c37283490af1089e1e58055044e220c1a4c421093a3182113c3b104c60e2c487855504ba0344094818985e21b1421041298b461c1437286e302821c84207852c81db1eec3ae408385aa0aec57340718b16019a032c4090ace26147c88f6c802f04a4255808300160f2c00b872900e213042a6854f0b163db4033846701da073c10a80652082089a076c54d09823db42a784ab081206043b1874b07de1fd422a40718e5204a42fe84a50106002c1e483cb002e03b407280710312073c18d87df0f4612ac20483cb0a620d24032806b044d0626005872900e2071c08681890f460d2625584090f9214c42b384c70e3a1d2c47e8227208e1d4a0c4c4a5051612ac0c440ed8252020c00583cb0f46005c094800b0796020c25585fd0e520f2440481cf0d96164c20487b30f9214c43ca84c70e3a03b47ae8c910692219a3d9c1cf02da235c0c282550f6520ee2bf857d19391ece4e883f68d97164c25585a30f662094113844d00ca0de479186ca90131294255800b038e052c145818990120aec5758ae103122b62404c28b100b2d54574824316a11fd682384f68fbf0aec5468ad9074a01fa3ddc5451b021dfc57047b38956250c3d1c44f089a089a3aecd810efe2ba23a5c45120da08ca041c129094a005c2b680170252020c0dc854f0c9216dc42a8895095617f431146d191fa0a222fec7710015020e09484a5002e15b40948083089e111425284ab00160f2400b81c70fbe010436840838252129400b80830adb118c442408382521294255800b002e15b42fe800b079241440c0817b0296071c394840907961d2c19685db08ce307c7c88f6d0ace130437288c708aa020c791474b808e012c368c7710da20a2c40246d1898220ea324cd7b157515b600583c9038e04a42558017082615b42fec5370b6e215444a87710c4515b609484a50956102400b800b07ee17f422a85f70c9a3c8c310856d1ed9104e828817b065a119c20945fd87de0a2c3b885050b3219242da45f78bee33e2231c57f003e2e52038c1b900e104a6005801708c6027407285a3091a1dd43b88653096e0dec094858f01aa06fc30c83cb044e17f437a40719476217442f80711e8225a47ab8ff08d9f16dc324c855112a188e55c8aa7092a2af2231c017013a002c3ba84628bfb160400f8b5688c7005c32984b708c61ca401a86ce88c7002c1e580170332071c01a855508c50c5e03785a310960c5c263885087cf168c04b806f21b212dc7c88982861707ec43540a38dca0c2a00bc017014601ac39483e71476) (ReplayFast.packedGroup 6 0x7cc0fd8d11050211047b640a38b46070c0bd81810a3a0cec32281fb012216ec70486b8809712942d183b50ed21dac3558015039e191c69c865d04ca349c1234041801600b402980650812168c3758197038e012c1e68381076a206c05584c10a9a16342958c67116203d4222804121ad012e00583c7005a0194051800b038e065c02984090b461bac05584c10a9a16342a782150a56319c0a090ad071609fc0258281008206ba055c00b005a071c03284a50dd6001c52f81bb110e280c50085b3219a279c42a8213146d028e00580958b460ed43b4876b0e2e1272032c02d010212da029c11f0879010e5098a0f04862852016c043094a00b2021c043005a002c029809514761f641b38064812b0ebc1b381b900ca01ac2ba809680cb36b405640538086014c00583cb024e224c2d3817c80a700b400583cb049e0dc40fc8ea90e52208a021c02d094a00b40058043075e0d9c0a5805302aa24dc0e7871d0e36081c2c88687086e22b41ec86110279014e127825703fa07ec32a85a90695010e2d18911005a002c0328053008607e404a840f130618946fa87290a6a00d42b384c9126e23c44774095801600b4488806500a6010c04a845f126e025c10390a8812b01940298043183a0252029c5a304a2014c7968ea880cb168c12b837100a7103c30f8982805b002c0298065075e0d9c05180ab16ba28ec0b1806b1e723d5c0898187005a3a9416881ce82c7047451d824f04ae07f40fc86430ba2119409e8be11e96220c34240ab8146002c0328367075e014c055806b1e7205547ab88710e3a04f2055c053014628ec072800b00ca0d9c1d78007049e095c0fe8655068e0d2c1c3816d09d2244c055888314be06cc4f340a38016019405184b706ce0ebc0458933012204740b181fd027a1c741a3902905e218320b1c251051a190c47e4155a0520d2c1858f1c823b1c5469e40a3801601941b3824f04ae07f40fd811d014504f609e87150ba223f40aa413d9a7a40a4368411d86ce095c321824f03fa168c204844d0eaa236c133846508ee0a242df80711289028e00583af0caa0d1c814834b05e2235c0c2860c80cb014c0328b5d001604740358f391eae061c0168ea5096e277422783c901450476488824f03f212dc029806501ca244400389dd0a9e297c0dd811d073221d44f3411d93ba153c3948167039d019603284b71222014c005808b01220f2439481cf089e114412881f9119a3db447c804102820e2c13e825c80cb002c48884b7033a0f24029824f04ae07f40fc864310d208b42268729039e01944a18f6d1eb605047ca81ae812b32fc1f3405d88860d0427b405380160ecc04a805d06ce060c08e805300d60d3a08ec05d0306002c1b383b30aea067202ec09500160ecc2d381991222071c0dc811d1e9a014c02e82891d4a1b943a3842c80bb01ac04b83850bb6153c26490a110960594229872680a7002c2d38095122206e4029805c823b0674048817c812b002c04a85a7038e052c1e5811d11c20ecc0e1817b03321dc41c5841308ce307c038851d02c60bcc17a411d8616067204ac00b0766169c0e1818102f60f2c2ed81fb1056093a041c3df054d016e2f480d710e50116131834307620e2c0228c6110e22222022c1cf01a217842f682f106d9005e2c98348800f002c00380170932318200bc00b0842001e003801701010106045844f1dae212a01ecdd5023a37b2003c00b002e0114687805b0082001c01e809d104a102444b84490f2900f60058041039e10bc0058017008a343c2d18041039e067c0039099078600f44ee84b70a9e102418d88d1091a21544698c53118900f602081cf0016005c0039099008a016c3368119183e12dc0d481ad0ae61224041803d0ad9020e22684430f2a046c27c816d04a900f601e85f701290116022805b008204f42558017000e002c84c80e5010608ca09ec0450812016c02081cf000e261409e844913a201b43ca413d808a102402d8041002e046409e893311ae01da09ec1190ada0db4106405b8082073c00b800b00b6047e1b48db708f9016e02284ab00b503d685684090b461e547b6804b02821f4c13f8643078e095a02dc0450016005c3758041039e19b402d89dd0b46153c246859306fe15e202dc041039e002c00b800721321bac022866d183e10242b9856908ce119416e805b01160244222844f004e1e547b6813d21ae344202dd0ad0d060b7408c82810506012c226854d04b21bfc1e380928097168c7b687d30c86094a022c00b0082073c21784b6808301042558045037201040058dc71b92159c24985550f910116005814b008a005c67f8041038e0a5442684ab0a96155408d854305761922022c00b002e071c1d98041079a011433f83f4808b010400b800b038e12ac21e83b30b4e070c0c0817b02960f3433680072132046402d804500960cb419d85db08ce171c0f984a307f2148427e404b83f617f43698641050e099c3ff40458516155408d85050962150a020c0170cda001c02080e50372011403c84b708a2113c20a854f11f2159c45e80430122020c324811f1c5239e41818e70808b010400b800b000e426425b80450372153c04183ee808b002c0e38041037212dc2a7828b0926005c1d985a70cda001c84c86eb087a011412981fb204a186422a84c90a6e14d42db8701043d)))) (q (q (ReplayFast.packedGroup 6 0x2c220d9c2b30d5206cc1038e2d03fa2bf2103c15915a507f61598e2d057207045018ad5157a2a1c33f80cb0fad06ce4028e2d023d06be54b8aa30afe090c54f82b302b22a2a0c2c0f5001a2c4458e8a930afe090c3bf8b19095e27ca0acc4af001503d607a8adf001a061407a811302b1054e2cd880f10263a2c40681b50b6e421c0b68549165a153c58f40f5835e166c2bf85b510c21e4c0ac800d01ea054c3b781811e1a2afc56c838f1b9e2ba20a9c0f502b206bc1cf859b0afe16d442a8e8b036a35e457382cd157e002c08a88e502da15fc2da88610f26215c3df80e515d2347c56b815314e23a1c42780b7035b04dc00c41538196054a07ac00d030a05640d782b301ea0b0456840f58afe35e41cf859b0b6a215474581b502da03942d2800b01ea1bb438d81ac81eb002c2da88610f2603d40658153062a0b041e2838d15f1054e33b8152835f00345468159001a06bc0d941858d4a145c3b785a5030a1d920d9c2b3151506be0ac800d0302061e1608a9e82b300340ea8adb02b21f8458c8163001a056454983a90b4a1bb438d8301144a359c4d9816d035905662d2800d02b21a943b785171ed6061631687d303a105660ac81631631056600681590afe2c420acca930752166c2da88551d1606d40ac816d0b4a07442c985110359056654983a90b3616d442a8e8b036a21643c6807f01ca05b42d28aff16360744065825d02a60c541b581590eda40641c0840901f22c3c2a4818682b31c5c388818511fa359c17f90ac82a709742c984b502b2054c2088377115506b6256849121b106763b08b631165061e20885ef1f062e020c2c7010e2e1c4439c88fd1241060647381d081470b040554045895a2c9a00bc2b5158900360518017001a060402289ec830304040e2814b18062bac5388ae915b216040bec70901f9028e0518007001a011483c40ab85662b42051c1010296071400b800d01462a1c5428a7b14ea1c242bf8a2c814712bc2c08805015607044078813112a203471685b70a9202562568b2a802f025400b80a30019059e55f82cd15cd028e080814b038a29c45748ad90382204c40685b70a9212b456e4095812a005e1e085a7002d025600680950202015c0bd814b038a026c0cc80a30b1601c4633846704da059c1598a6e82cf162c26083c1013606641c8816702fa051c409880d0b6e14dc27d86fb20e5028e051839102fa204c40685b717ca12b41598ac682fb0e7415983c515860d5c5694095812a06642c58071060e0bfc23840958202052c0e2839d0136028c1c88167028e025418a83c5102620342db8be5095a197a051ca75150a29f405185451ab1059e74387bf0582204458480a316a100360068ada82ab164c3bb90ad05ba17fc34485d50cc2319c433400d82aa00345888b1d158a15fc2cc85b510ae1efc1268a77038a01144f94155801a002c5888b1d0afe090c2578b18801b003456d401783ae308400b81831a4a1bb204ac09507820404209820302a9003604d8b19001a058e15b8ac4801b026c58c83c10016025408080570296104c0b1836b001a023615e8aac801b02340064163812a0f04080841304060a1414682670d061a544598743093e158c45a4155850a0a341c28683064a1d0c34a413d8702039a094cd5113d9049e55f824d14e1047e1608b5282270b0459940f58156028c056c2c116a102ae1608b088147070403240958782032406081230659024637c874c810f0804192406585822a0a022c065000e0112040cad31c5a2b0a032c0071aa1012632b825c802f005c25580070c723544022cac5056a2b6a017c20f009a012412e401783aa12dc00b80450ede00bc032810d012e00fc0eb406583ae13fc2aa803f062e025a01fc03f09e901762d180711cf9011625b86d703ae0dac25b80070daa32446828a1c802f060425b8017005e025c2e4803f04ba075a00bc4b706d6060400386d7143a09448408256800f002c003805d002e1ca41d88421079a1bac5d68109021e011200bc00b000e01741d883cd00ca04440e7830f0016001c08881cf0e52005a032c0070842002a02ec00b000e33c43b881288057280486689f0800f001c0158dc90015001e003800b0056019402e8053037627a42558555013a08a202ec00b0056017421781ce80bb0194005802b0b4e071c33f8de706fe089c255855500ba1bac0c188b71efe14b42508b2280bb001c005802b00ca071c0b281bb010a01746f384ab0aaa0dfc2d381b119fe344410e8e010a5e21746fe861b1be10196015877500150176005845d005500b6021802d075a0ea4521404b861a0c643a6402b800e00ac4f682bd13fd00ae003802b13d10106349846a805b01fc021402b8082002c01686eb005621742a7806480570174005802d0096001c029804102ca021404084b7081210541bf85a30dd6217447c853510da34443a6844f089a094c1418dff1c0e369c0158de080bb002c01685a300820ed424c876a80970104005802d0dd6071c4ee804b0a9e065c01a84b6809702ac005802d01290106005802d00822edc1e3800b005a01940298041176e012c20485a30dd6073c39481c30302028c260854d0a5621b44c2805d010e07ec048825281470104005802d039e168c0e1817b0e5201940298bb70096102425286eb02ca0dfc0518c1f130a119c3a8874f065a) (ReplayFast.packedGroup 6 0x152458f41bd839629ea0d7c1cb16b505ee0e58b8682ef1a2c23a8457183d05065698545159504e6418855e826b0ad454540a190c616d2033c409037900f6550854915290036098828c8013003401e80ed014214241d58599001608cc00487750b161d4433787ff0e9e1bc43338dc91b6215fc2da80fd10ae1c0440384af0272019a076cadd0a922ba201ec00b00121dd400680a10afe16dc42b880701da04d40e3842f215a199c0e5803d028208bc22b847514061dfc05a8ba4828300240058775026a42b4217857f001a03b40e382dd039600f433385b710ae201c6ae8701027308bc01684570ade11d47ef83d4807b42b42aa83fd0d921b4c73c8e7105360a646fb88750926224c32c8a27007a284209ac0ed001202842578007026a09245014135801a04d42aa800b00121dd42c5874f0de21d4433c866f0ba236c407684af000e15fc6ae870100cf168c20790d9039e06641d9817b0306019c17a84671fe904d600580a1001a002407684af000e037c3ba857f1bda04d46ae83ab0e8a1c0409c8df7054238ea09cc1cf0b56124c48990d881db16dc42b880710aa002c0048775001a02842bf8139032e164c0e3842f215a199c0e580ed0282290c60d8067016a21da0a0c00b00121dd48568667085e071c2bf8593032e019c0168457037a11d450780b5173503b6856855507fa39740768aeb0b4606f414f840f098e1d2209cc5b710ae201c00580090eea00342bf84af000e082406f8cf31bda15542c5807111c61d42004c00d014215fc0058009096e072409c8b2b0a92201209cc2330a6e16642da88550c2a22e2004c00d001212da016c22f08ce162c0cb8c67081e10442eb81ae801300b42bf80090016072409c8a9f0b1616642d98855037a050430a41398afe07241218a8d0afe090c2cc85b310aa3a2c39f81150a0606546ed81e3199214cc207841100be081c22b817702721a5a103c42700e105de2c584cd0afe16cc42b880708ae119434b85d70db61d4c17086670f5e409c23a41418822109c28d40ed974e0f845d4402d801a002400581c9014200b4573857f0b3216cc42d882f15ba20145468ae107c218bc0f183ff085500b6004800b039215fc12185990b6621541098a9e8013002c0e580a115d62d4c050800d005a002c0e48503001103ae5bb824d184d00262db88590f1a216c3c788570f7e162c2bf8b2b100a2a8c543892d0c5e0ea443a89b301d603a402886670ea6331c3748afd0e6e1cf43e88d61016e05dc0a4800880a318bc14d86c2805b002c0e5802c80872cac1f08b40805b02845a985b710b620bc42b87bf001a155400581c90b4602842bf8b2b100a2a8c5438aeb168218bc2cd83a910ea26cc0f78cf7040e0f8421580e502da2bf41ff879500a243647ae86551cb5003625582770b3212b40038409014215fc2da8855037a050413e8259008600b40cb8593215a0b7407685cd0019050620482770afe16642da8855037a12b4003800b04fa09640cb8593005a14dc6c084c10a9e13fc0388c671eda119c1368141121500b62bf840904ee16642da8855037a02842568043000e00b41408bae837b225474585a318a633240de81f6850315fc0f182cf1735078e2cc85b510aa3a2c2d18c531bb633240dec573037900b62bf8277095a102405083ab048635741a687010d1600b43bf8a9e805b16642da88551d1600b402180e503c6332213ec57f04ee16642da88570f7e12b4003800b038e049c25680070016071c2bf82770b3216d442b87bf048609f415a8ad084fb282c1268a3284ef02842568a0315d6001c12442598afe16642da88570f7e09641218b9b03de2d6212ccba3049a2d7a12ac6170c11092615a8ad48413082405980b516c908261048a04826b04d450680b9146908c61d58a8c8143002c2d287711e12174c118855508ba08cc25b81151c7612642488131026637dc7328ded0452028430e881e84672f945948545164108c6118800b0bb2164c25681ce8463002c2ec85930b4a1dc41da87690ba63c240e4845d000e08c4119824795c215145744233846615145a882b715a508ce59e82b7159508c600581c9000e037c2db88570f7e049c1578dbf056e29bc05989ea841b165c106422f832e220a116c539123d089e1c28900843f0ebc7a04029845e00a201dc0070075083e1db82e6841b15f447541fd873e09da0c2c0cb04b905663e28e2c827b1dbc28b80f50c2e159c3a686790e9222cc30441298b020e4401140f58c2e1d3a04fca87049a2b52006cc670bad002e107800d03fa08341cf859b027a03d456f8ae90afe027c2da8d7918c628b456b885501ca1a2c3808e8b036a05b40c2800b095e04a2005c00b019611bc33f8158830b2b9c3bb82cd05ba42b455f86f30309083e09e80f515d5003600681d0841b04f40068a8c83fb04f456d41af8bde23620c2c49711f9056618e825c82a71ffc2eb86c7192104f60c2839d01ea00340d7813d0b0215fc2be8a7b166a2cb427f8af302a6347a09ec0f5030a00340d78159027906ce1218b3282b30acc3bf8159095e27aa09ec0f5030a00340d7877f0b3616d442a889510c21e4c0d9839d100a347c15c862303fa04f457e824315f104f6159813d040f2b441218ad4827b0bac1b2859b0b6a215c3df8855001607e418f81471d0e0b045a98a83027a1e5a0fecb0d0486)) (q (ReplayFast.packedGroup 6 0xb1c55840c989fe0db4017806a8143073c043c009045e00540e581c9166e2a5c53d83ad0b020a9a01ecac913ee430453d4015802a00240438015014206c40a58139019200f40cf815505963aea0aac015001200f40e3813901422eb40a580c9016a04442bf82cb119e2c6457f815510ad00f609c80150142052c06480b50afe05dc5a98a870cd6430401e824c82ef04e4004801501422eb40a580c9016a04442bf8599119e430442b8a8314ea0556403866b02ee15da064ca030b3207bc4f281c7019227ca09cc01500122eb405081388297002465a80148273001c56a88cf10aa225404040c9859a27fa050c01500120ef407f89b50b4e07140e4814b095e3cac0648ff30d6e1c0438b85290a46149c25684a3130a1194459813902aa0e3c05085b70466175c86f875282ab2b445378ac315a62b1c1c8839b06ae1524112413994ee2b1458d8b0f072e152405085b6819315fc064813902aa16d42cc82cd16a5055642b87bf05fe0b8209cca6f15862b540c98391073615dc39f8599145a1a2c2da82ab10ae218412d87930f020cac00940c9963a29dc562859903dd028642b88610f7e1e4c12682ae810f0444156404386ce235201ec1390f85005600a8043152600f400389e705962a2a01ec0870142005454f804315260024550907b15160e3c01e893f1fe612b45488701152a0e6c1ab82248143021c1408008810f00540048043010e2a7c5498aa30b3215fc2da8855112a040c1668a8b06262a447168aa0810f2a8c2cc8a930afe28b42da870110aa218444a8793154238b46968a91151e03241078a8b058a2a22021c0090086169435b83dc8087005455185990086001c4f38a8b010e00540038a8b153e0b3c4f34087a18229ac0cb80b50afe1dd485685b50cce215c403847508e6115c0388a9907c212ac54a4043802a2a8c0048087002a2a2c00a859903de010a043caa31542028442a88951c5a09dc5484043839629aa00ac01503aa005414c8042802b010c181801500120c1c17a830b02aa0bd42bf830d1af2039435b8593077e169478082ab010e1c5c1c2826b06de185c670430d85ea15fc58c8aff158a0e94164807f155a039435b8087877e16940438f008617002400a857f0b3616d4430879306160c3457f83a500fe0394156430d802a00240aa82f486170e7c18582cd15a6347c560430b96a2347c57c42f58afe166c2da88610f26215c3df88551d160b840a682f503de2b142dc87db038235e40b683511586039468342f585ea29ba183c3070085005600483bf0b4a166c2bf83070b6a215c42d88590ee235f41ee802d0ba62dfc3df878f0f1a1da434586ad029a0d441708701002a0c2c1b480910cce1b0c3188a6d03de2a92185c30b03de29f478b8a72861729bc5618ac1088e2b2a183d07b00110c0e004828100850abe0a68a771b9e29d20a6cad3049a2a12021c14d03aa0534021859b0afe00241578b1d16a609d46bc885710c203943df8793059a2b541898263161a1aa457e8303150e032c75282d315790c0e42782d3015e3a9455e430186a233b456142ff849a0bd61668a7685cf0b340e98b0885c32b441268a8282f71a2c154414d80860534003817b05a32d4c50182cf15a905ee021814d0b3615fc2da806710a905362cd814d04ea215c3df817b001205342bf8277161a0e9403f80e5084105363ce88550012215c3df83b11a66098c44a8e8b0a66332408a81cb03ee15fc147814d049a2a0c5428709059229d46848a6c829b07dc380816d11ba0204537802515821f446b0814d02920062021cd71095e001c2cd857f0eea1ca40e790ad0cce0abc5018ad5016a16d442b880708ea11cc22b80710956010a157c0090afe0eb4153c34d196e01fa14fc36919a9048635182a880d70ec42eb86a30c82094c15482a700d6048413485ef04b90a6601681ce80cf019c25b4295876e3d02143c501198500f6256803c814315fc05040e784c6039a043c2ab21a61c4438b8733070a09ac28f86570c2e021a07bc0f7050d05561db8197020624fc18981548513164c85685cd01e90a1e1db819701963a6c487825c81ef0edc0cb826306260e2c10a80f701f616f2141c0cb0b290a063b7867081930edc13185950626032406080fb004e1f7449841318262165213ec69d1446199c26a85df01f60a9213bc103062509663ba8d0e845f16943b941b386c601520cec59921961d5a006c00d0b4a0ed43b487170e2217642b58f09033a23f41338046801b16941da87690e2e1c442e988fd0e9a1bfc303800c82f72b5412681cb150d002e1d5873f10290026004800b15bd00b62c985d8801705ec004800b036615ec2c0857d13ee29ec59685d9038e130459b8a97005a08bc29b8486849316042bd85d9170d08be21a82079d1610920d9c17b000e002400585a313ee2b240d98b3304861dfc59b8a97166a081c104d0b10f7e215c2e985190b6d06ce004817b000e2b244fb800b08ba2cdc0d78a7b0efe071c54b41af8b3243020bdc00915be00240d781b30af6002c300858102f6002a0d9c00b0392002454b8009166a06cc2a484ad163d06ce00581af00122cdc2d18c5502da18041ee85d3095a159c2aa84910f9106be00581c9001206cc2c081af036615f4257800916662cb424a90b3166a227458f880d1b5506ce25780090365081e0e38a7a83c7) (q (ReplayFast.packedGroup 6 0x2a0439f8193049a1ef462286eb160e0b941d38864802b2a740ca800b02b600343ba8cd5159e0e4c17b83b116622d3402c89fd0e52073c05a8593215a0b7433386790cde00bc1098b0706da0e9400a82e500d62d3c59d86ff0e7e024c12d880b10721e7c05c4213959e27f40ad800d0eea1bac61f40b989562c9202ccb4d032a1dd41c983b103962a0405c824d0f7a1f0c3e087911d1622543f787f904262c1c02c8c8f05ca2d3c39f85a10a661c241be80e519761d7a109c77507260abc3758b4f156e14cc0f580e5017e096c13d86670e9a1d44374858b1a26425a005cacf15ca002c54e815b03920ad44fe400b959e2d340ad800d02d22b941d4819504262c1c1aa82e508ba2d3c38485a1001622643e587fd0ebe14cc150833684271dd437582b1156d05a657b8279095e27f20adc15b162e2d3400684af13fa09e457b835d02d212fc5a783a113aa34b45a1880f0ff62eb458382e50e122e4a0b4cd710019056e58b800d095e205c4fe401585021dbc00a8b4281cf1dbc0ad40bb88061a4c153400d81ce00344fe81610ee22d3c05d816915ca084c3f88a9c84270ec44164169801a25dc4fe40bb9696003466c89fc801b039c0e480e716622a74124800d1501005619c883315ee152c59d400d8b0e2d345a58273159e00345a780150762040c76583130d5e1ad45838d1d15ee015430b83cb0e9e2d8c2b585ea802b2d3c1d68b4b0b420654572909f0d26084c15e8899113a1e643de8ab70f9e05b42998291002a2c1c1718af706d207e40b483cd0e5e0e040a380bb1d490b8e1ca889e802b0ebc375836705c62bdc175831d002a3f84133861685c72d3c39f83950f020b8c1a24273872e0adc12682c915ca1ef455b83b104e62d3c6848333160d09ce3b8830e82d309cc0b482f2801b18043b8858b053a343c0068b3b160e20cc5a142498396039e5a58b1704922d2c1b080e7162e04041608ae503d30ef479540e7962e07442c983e9028e032c16982c1156e2b9413180f701ce3a9458381e915ee0e341a986a905ca0c144084361962e2d2c1668ace860f0b34183434f8a5a14c42638f5105510d2634185f90ea50d1e58d82bf14010d0e1608ae886831d0c21d88fc8677098c1db84c286572d541b08abc863b07e482f8251025a18848148ea4862f0c5c56d8319908e27b218bc2c1058627ca187c2b71d8e2b92186c30d016a02cc537430d93ca02e44f5430b94e20b0c4f2430785ae27aa181c2c315b50ba61678ac484930b5c4fe412ba15a19e447385930a2e065c1dd80f5049204aa0b5c0bd02d61c9207ac76f0a2e03d42e182e885ff1bc437b878481231c4c21f874901210bd62028771083a0d8c05e86630e3210fc30b80910c06183a174c69f0f4909b666386fb0cc20c8413f8edc8413162c37d8ce082d7038c34c8735017a0f040cc86dd0dc6379c1c5826d09a60822095c7a50d3e0ba43ff87491dee413c410826c80b3145c3b980590aca05ac095812082b7145c35390a302b6159433c85470db10abe3b985650491020e1dc819904c6020a153c7cf113a30c214cc3651455092628b876f02b619e43a842459ae6120211cc6a7117d08de1e082a4845f0f04131895a844b0bac2dd814a842b08e4054826d0413141c02b42058aa237b2101c009080d07b642481ce83c70dcc03441bd85d605742408bf706ca179a0d6c7711a1d05f60c583db05d60d8c3758c3282ef040c15641598dd2162c30941558ede379c28b80bd01c6189430b414b85d60eec1b2814a82a7101413283bb05d606642dd8205040610fc453824482973e9c30b87191de904e634187430cea135c82c8784821b02fc154812104d6054a085c627020a0c4a044c0cb06ca07e4752881904ca195c044905e820f1e3432740c385d60d943d388a71ec1020e0618ef70cf6020a061c2630772065c75580c307160a940858836814308542c683890372043408386190bde210200dcb09092a28da00ac1f911be05a41934009802a019c5888139095e005459980671622021c004907b002a019c5888139002a2cdc00d80150142160453d857d165a13fc5798009038a2a5c0338b11166a07b469640a1802a019c58883a1166a02840be8b00814300540048b3300ce2c440818313010f0b34564401b802a2cdc004801500ce2c4459a808705062b241c780a1002a00240e28a97166a019c58883a103b2006c4078df91a3e2cb427f8af2810f005459a8067162229ec1c88087014302845804087801223fc0434139800e27dc1658ac8814305646e7401b90aa006c430408783a2019e00a8067166e00b400a8087000e2b244fb8067166e169459a8a7b04920822043c1cb002a019c1248a7b0012072454b859b166e169459a808716660ec42da88590f1a35f42e9877116fe2c04596876906a2111c2a2870115e61cec1b486311561019e00a8b35010e166409c800713ee2b248608a7b038e2a5c03388550142078c2db4139802a06f400a800903922a5c1d681150b32241c1478581025e16d403f8ac910aa215c1cb8e8b0f7e068c0d28cc9006606b2050c599002a42cc8438b2c810f021c0038009045e005405081c70272166401e4139802a2cda064c2370b6d028604380070eea002411780150142335454b8b37166a27dc1d682dd215a19bc33c8139160203243848b2d0afa03f209ccac90dd6) (ReplayFast.packedGroup 6 0x215442b88950f7e071c81681e314e1052e047819913da2bac5748599038e29c42c090c10b6a2afc42b800700761efc1488373034a16ac007c0af001d023e1d985ad15d224bc0048adf15c609fc2bf85970b5e215442185d305ea10745708ad9011e349204dc021002a2b6a010c09b0392008400a8aee813700844f78021002a052c577845d0135052e01080150382052c01d81f915fa0eac10882430b0229ca108cc8104222dc20fcc14b03f108462c08290838300840e08afd13de166456090c114e507e65778afb15fa29cc6d183ab0b0200241488af48383008400a814b838e2bba04dc2c315f1023e0b68ce4811b215c11640678ede152a010c021002a019c1e081c9038a29dc2c08b1b0136084c58c816d03822b140718b150b2e014c6ba885510ae210c40384a91622023428a80ef0ac22c4c2a58cc70cce0af423a8aad015e023a046c7010e16127c57f86ab029602320e0c1c90136055615b8b1881c712a4004406780ce00840aa81c701c60bd400385ad13e2139c2e987710aa210f471d821113d1038e0338155004216b42e9809b000e00ec49781c701c614fc2a88771083a21f43a6843d209212dc24c8a67082a08aa071c09b05862d42033c15500421dc403340bd84022942033c02102aa16b407180bd0d5607e41b181c1066a019a0fcc02102aa0f041e641c18c4a0f040cc8214835f0adc4f5419d85c22cca0b7ca83218a2b420aac021002a026c0b789f280a714fc58d4021802a008402981c9038a29da029c021002a06c475d80530b32071c4f28155001229ec53f857f150a21ec09490ca82ab368c1618a8282a715f4866405393e62c7458d8053094e05ba029c59900122c4406d857f0a7e432c43d40218042005402981c9095e166458c8495113a20342548275162101e60fa8afe80a7072458e4021802a0084004858100a6054c03c89fb13e636c44fc85391aba1c1c50040798b32002403c803b01674304566407982a60eac004858102aa14fc59a80b3119e0d3442d87b109e201e4381854b047505560a983ab0b3216043a28d5d0b661c3c383885b0f622cd405984f100f21c0c1a38d0f1615054e1d580090b02090c5a2819d01f9014e0048a03163a2d242cb90c115aa05543ba805305762af2010c4a702a600840aaca0305862d4a010c581075600840aa823b0e8a3574349819d007630e20cec70716a1055601083ab0b021bec2a58ea9062205543a28d5d0d261c1c62141558a7a07e2010c3ab0b3216040aa823b004105561d585990b02152c18881550e8a357486286930e0e29a20aac4a5218209020a9c199006a001c16880070b020eac0a981410e8a1a4c5684153875616642c08021035e06ea010d0c50e8a1a4c4ff40158042005456b41278a7e1c1c0ce40a385822be200ac021002a0b042578af880430054051827b044a12a40cf8199001209fc5718adf02a2215442b885910c222543df878d0f2600840938e8703822bac0a38ad907820bac0a985bb20b60c940a5815506a21ba4553909b15cd09fe29f8ae284f7028c5744225838a29c2051c01504f6028c153827e825314fc53f40a3854e0a841e08199095204a4051822505010abe1268acc8253002415781290b2e2c146ac81c085630b045a242af80120b048264129873a04a4160835716110a9e04d82a1878612bc3bb854b0952002411d81c5023e0a2c6ae82c10e0e2d12148d02d0b3214fc865428185820ae455c427f838a019213dc015058212bc5a840f58df6152c5148776802b03d44f680f51a9e00ec574853f000e005404d8844802b0f0c1398aeb002a2b7c2bf842884e7163c34384a7128103d615f80f513dd099e253800884cb06ec27f84e681eb0afc1ce83c301ea0c5c4ff40f5878603d4253800901b6139c5008a0313ee1c1c2bf812484bf16042bf8b848493331c2418480846329940fa8a4c83f31294563415f857e280a098c9ef05962b02047ccc70df6162c2d681f91d4a0e14192815f02ae176c27685cb12d604c4047844d068104b61b483cd07023a94096905e84330744065859305ba3a9468b40038df6331c1908667000609fa09ec56b0ae204f41c1416b91120aa207ac76f0122038c07a869f02d5084e080905082571dbc09541f386c60bac52c864d0c4213820f0c6730d0210fa0efc74f0ea217fc31f41638952002a09ec5110ed100be2c99085005d03d63b7891b0279024628b876f01ea063c38c8090826f1d0c2fd4013832a004a05bc77702c5004e1c883a10e7e004c4088e3f0b420e442c383a1002629040fe8637101e02dc09b8e8b003206da01cc385007105a62c5875305fe099c3ea4163a15a1ed416e40fb84c60efc189812301f6138c4388ef70896232a07cc26501f1056e22c868f0cd2097c17e413192d60d2432540b9897614ec37740b583be078440140ab875a08c2049ca6b02ea29d2035c70f1615016602c80ab163101661608162808f2b4c3838acc802b2ba43838ae2801b09343de83a1046a0862005c00d02b6002c00a8263076210bc3ba8dc70cfe16540988de719aa15ac50c80471a6e1e0c05f81f2802b2b940ad800d001610bc3ba8dc91502379c59d86e9002a0ecc0e483cd13fa0d4413c8af70fc60b9458386eb1271005621784af039d002e0068169159e0e4c006815b00162cc43ba801519fa07240e38b4f13fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc19f8325031a21bc67185e304a63f8c663413f86ca059c100868905521d4c81186b30896159c12a413b84da16c208bc2f70006044405882f70006018c01b8503055a0da40e483bd032204ec1988e050e4604fc787832317da045c25b86f31251018e17b800302220bdc00182ad00c505f61c2823680c71ddc1e5877705ee000c02a806304120e143e6406385ee000c0e4806282f705ec35e86bf1cd505ee73986c11cd9059e37c86f308960aa20abc0490e821eda058c2f7000602c43148776825b07fc66e881881630bdc00181910372072417b8003032202c41b482f7000600dc28183bd027638140968629027f02f41de81990e461bec1c583231e92055c018851f031a037c21985e282770da41758d53017e0aa413490350b0504b601b850305ee000c0588369038e01541de83310a0e3c3c06c8e0506461d0c3dc831e822f0ef40cc8f350c2e0c8a06fc64304ad02c61e582f7000602c402a83bd054a0e1410440b187960bdc0018063832200dc17b800300aa140c11d8551077a071c02582eb03e6326c61982870e5a08fc1fb89e880970cc47028c32806f012c0e4803b006e002400289fb0622037c058854b0dbe081201bc04b05ee000c09683110b1e1d3c3a8829f0df21bcc08886730ba2182c188854b0aa21b7c4fd8df708d211fc2418e5d1bda00dc08b8dd5013a114421c84151ce2399409d80630c7904b617b80030b4e0ef40cc807d136a038e2c7845f091e2ff42bc86b50d5e131c28986810ba101f617b81110005012e17b8003009601f40718009165e08e458a8b490afe03fc0bd8c6281771a9c154409b8c1e0a9203ec09b05ee000c02580ff0176038c4818b15168a0b34566831300fa08bc582868b0aee2d22071c4a9009502ee071804a81370714025c2f70006036c004804b03ad024e11e8a8480970ef4400865b020a32e419640418a0608ec2ac857f107604fc580402596a22c244198b3c803714e45964003804a006c0108015009604b412c836305d6140c02086fb198e0c8430184e10006059c34485cd0baa1c7a001c36305d60ebc00140418a060ebc1b18093039601041d48597047602ec42a822d02a229f2020c1cb0081024e175809302fa2154116809b035606f454389e510fe2a0a0d5cb3d13f221fc5a0417d9d161e5c2188a02825b012c0d6802481eb35d413a8b3481773a2c0da816d09b1012e012801b0042005402580bb0a061c8c0c58db10eea154411d80ed1cf608b442a88951c76088c14b8b0d0ab62c2a076c0ed153102ee07a81cb008202ec2c0812d0a7e2c2c4488b54825b0ea42cb85b3136621540ba8895161220a45864041953e2a845518a6b0a7e010207ac597012605f47458855045a03b404d80bb04ea0924094409b8b2e16042da4093953e2a84551853f1b3a20a2025c02508ba06ac012801b004200541da850303161dc407a813d0396154411d8e0d0126054442a8e8b0382100c04d8b7f16c604b4025876708462aaa0e0c50301ea08ec3b88551153e0adc545812d026608a454441ab802a07b4012417d880624344f84167837a12a40e740f58ee2152a033c1750ef5009600a8d710049011658d80451626019c07a8b1d162202462bf8290808b15f4419829115fe024458e4025804a006c0108015008a07420a5ca9308062bfa022c2450b26052c0b38b3d0afa08b429c84bb13ea215c4ff883d06f60fa4599814709ba0f840224167848a052c16085930a06105c589857d045a12ec4fa885706f627cc41e8b1107d2051c25684dd07c22c3a0a5c187152502ee5438a83017629d2094cb0111222cda076cb0311222d0204dc17515860adc584408f936605d45848aff059a2b0a012c0590041006e012801b011e1dd46d18db111822d1c36f8d0f160a4334275408f8042009400d808f01362d1447b8b49076a2dfc3b8813d211a0da40258b630a963c8c55a86df0aa2108a04dc03b09522cba047c021003600b656682b71689006e01680e3004a008400a8267039e13fc003808f003615f404d8a63056e28c204dc59b040e1b9a047c4ff001202262528232803702241d4859b13ea26cc2d9816d10aa136444a8a03213e357400d870914d102260448008805b0094010801504ce038c01640418b020102016c1cf09fe2a642be84ff1b0200b41d58041024a2f3c380870909c22ee2016c02d154500960478025095e036a047c009011e12a406d408f8012005425481d4807304a45c740258042023c07182b11629008656b801500422ba401c802515d602ac0e58a710b020a440718ae2804b00540108a8d0b3600e40e5802500122b7c571827510aa3a2c20181ad15b1009601284a501d9009653880150042026c56c8771065e35f42a5877d02fa009204dc581002a2a342cd85b310aa3a2c2018ae30113169419a402583c2009201cc03904062a34574830903da2baa01ccae9039e09240cb8a8d0b36163c1238ae11192215444a860103562bac3848ad906c600e410f4021802a023c0448adb013600245718a8d15d22b7c010839f0afe26cc148817515d6024456c409b89660226254800915b62b8c5468ae715be00842bf83d702ea059c1698ad9154e02240e8408f802a0752010c50304fe2ba200ac0150042023c0e48ada811f008456b809b0042023c0a5800915be2b8c4f68aeb15d215fc2cb853f0b5e) (ReplayFast.packedGroup 6 0x240948b2e803b165c07a400180220074000804103a20bdc00182eb076e065c79a82890eee0754024836500c62a9406c8ac480c7018c16282cd1571018e55682c9163101260cb829504d20bac41a8c710092048c20f40418022007400082f7000607540e880410a962f6c0314041801208ec0204063998e12040ae86fb024618d434486030fca0a92020c0f300de0104031406f95262a7c036c2cd1515018e047839f074a2bfa012c0e11689000617b8003076200740048011004a0bac1b18b7f143600040e5811900c616cc11d8103198e082431a80bd0d11018e0048a1b10aa215c3df802919da2cdc54381ef15a90006012836305d60074004801105ee000c10181cf0e5206f410f823b0aa209a42db88551086018c7b0820f0f4e05b438080dd01de09744fc82df00020fda031c5931a1e0d8c17583b109c21edc6708049206a28e41544025804a004400e800905ee000c2a5823b0096072c76380378232002450d80370b65012e2a5801105ee000c1018ec70131009600e800900221dc41e58a1b004a072c01b8275165e04a454b403790aa215c74588950f7e00a4018806b0252100c0fb80ea8063002459782af14fd00a654b8a6b049a2a2a012c01d001200440e7802505460992012c01d0022080c17b80030b6e215444a80a7005200946638bf70df6173432885c507d5009610180ed00fa15f41678025006100a600e802918be331a014c07d005200da018cbd1177243345e7401d895200c42a5801c8063007400881cf05ee000c0ea83b107961204062865b02ba331c37d861109fe2fdc3398485064e13f446182ef1c0a082c2a9804b122d007617b8003003a3b1c00e801103aa0f2c5bf402985aa0b1c568401d802207540148d0f003a00a41b182eb002208ec2a882f700060ec40e787290cb6087c1348031041e0a640b6806301ca28e405488c30e863e8c0bd8a9f06ea02945f4406385ee000c1d88299041e1ca410f82690022073c1b1823b0aa20aa481a88c309e601b40d483f713ce0dd450140318cb6163c09b8ce10f6e1be41fd4029803a004401481cf01320012014c011003a154411d818b0e460c4403181cf0cb60f2c17b8003076200a4084810f0d8a00c432b88c30e8209ac054831f028a185c25c806f012e0b6c205406f8dd208742a8823b03161c8c06f825700e6030c2db8857107a03b4035857d09b638e473b8e6308363b9a014c65b0b1e004417b800319720aa415286b50d5e0e1445686170d02230c1918889028e182425c807700de026c2db8857107a03b4035857d041a13747248e6f1c72382c7318419005101de03b840d0865018e2c7801105ee000c1d881cf0796196c0318109021e055a031c2a9054a1ad4357838500c5007617b8003002200740e785910cb6022a052c57d194d022e2d1845f0c09007617b800305520bdc001801d053e343c044868b094a155404e811b0149007617b800302661ca400e80610b46038a00ec2f70006004409981cf1972196c1b4812d11860074154813b12f201bc04585550b460d3a09dc4a5086504ce17b8003076204b42f28e05079617ea096c6f30df20bdc0b58002823316042bf8a7a822f167c42b40f380122d1458a80e1859a2b3206cc2d315a1030e6e98da90a1e372a02dc26300b502c615482a50c3e147a053cac303ea2b5203cc0791639029650189f913e215f42bb409b8496026a04cc5030e4601ac043c551047639ea035cf5300d62d52008c01105ee32d4001407d93e2280c71b8a0080eb053459a4063826e22b201bc0a715562af48668aba8063196c2f6402794da2ac41268aa480230bdc001811105ee000c0c88031006e140c17b80030022009c0318481038a0ef403a8f2b0f1101d617b8003004e00dc281801100c60cc4018815d0b1a01f403a86fd07e501f601b850307a5018e1f880c2806300c401b850305ee000c0138191077a38140cc83bd1e6a20742c982dd0512117c031402785ee000c013819080c30d946834057810e2c42013c0310a96009a025c6430c8e1742013c2f70006004402580bf02fe0d940bc8269025a009a025c031006e140c11d855106623c3c70182f700060ef4702881d0a0e004414f81d7009603846f680330aa208ec6fb8115043a06c414780f30f561e6c6cb81331ba9012e01882f70006004414f84a903ad004603e82f70006064417b80030022071c02583bd014a0dbc11382a4809700440e28031038e00dc28182f700060ef40cc85510476012c02b82eb1e6a0c4c144405786de214c7258dd502363c6a025c1c5038e196c65c9041114e375408d836f1e36392a008c05705ee000c7308057006200dc28182f700060ef40d8828f0a96154411d81d71bee04540c880f30f5a1f9c0088e05103a012a008c1911bee0ef40cc828f06520bac0bf829502f21d6479a8269004e00447e48e7b1c76018410d404b86de012a031c1990285015e17b8003022200c417b80031d8e0bdc00183bd1e5600c417b80030392343c01b81910b2e140c42985070662036408c84e71b2a16cc42a8895140607d44f8403180c602c401b850305ee000c08b81c70eee04440e28099077a066402b817d1e6a0e2c0b382691922030c344878906f2080412e803104a5045e03180b1006e140c17b8003022e1ddc73083bd0332015c0be881d1e6a0e2c0b3813b06ca)) (q (ReplayFast.packedGroup 6 0x6c40c0401380262c7401280091692000457e838d166e15fc1cf809f16a9004e01283ad00262c4407180378afe0a4458d4013802600045798009165e275459a4013804a013c000859b001215fc257801315ea224413a8aed10aa09dc04780371581004e012859b00120e340098b4504ea0b3442a81d3159a1cc45824013871a15fc0128013009201b42bf80250b363b7a036c891011e008c01b8300809300941c688910afe0eb4147859b022a09bc06580f71d562c24479866704ea01fc1a680fd10aa215c024885a8027004c07680c080270094448838d0afe0eb4147859b022a09bc13b8a75161223cc009404f809e2bac58e84af023d013e012809b095e045c027805f82262b7a027c0250afe02642bf80f3004a166c08a802111ca2b9c1c68275059a01fc1a680fd10aa215c42d86bd00931a3434886bf1d16023c2dc805f0045004e13a801300fe0d3407e885510ae216c35f86bd0d1a1a44745805f0b7100a604b80a4804b0024000802500da2a5c54d8a8f0b2e02ac13a88570f7e00a455181cb0ee229ac0248cf71532162c027402980da2a5c0048a9b0b2e09d442b87bf10aa225401280ab03ea2a4413b81cb005102ae01281cb00da2a340048a9b0b2e2a5c0008a8f004a29ac0558a9f11ee09d455188570f7e33dc33e8a988157009422e806d152e15fc0048a9b154602ac1488aa080db0724012c001001200940568a9715362a4c547859701de2a340788a9f04ea21843c986a9152203dc03640f1815a2a5c2bf8a9300122a6c01280f115460004547838d02562a84548839b013d03c60568001151e2a4c0048a9b13aa2a82077c0ad152612bc0c340ad838a0092032c0f3169100960e88001095e01941de80ff004a2bbc57c82cd1e562b02012c0ff077a009458880e314ee165c0f78ac51c0a2072012c009015a00940bb80ad018203b402b8b3281db165c004827510ae1efc126811a818329bc1668a82815b03fc0f44065895e03c40568065158a055456d4065815a00240168065015a165c02c8adf03de2afa056c119000203041e080ad01c62b6c53b85970b6a215442b87fb0f7e33dc58d8b1302024144075816d062a2bfc1d18e96815b04640048065015a0ac457140ad803a215c43087bf0f2633dc35480ad15b203ac570406580ca29c2056c38d01de02b2060c0ed01e6030408bcb1115b623dc58c40f380122b8c5a288f701bd0306076812102320302076c0f315d503062cb80c102020e8439f838d032600242da885510ae218444a87bf0f2606940d18e17015e0d6c17c8623101603b412d8117050a0ee40fd82ec824329ec5388a8711ee2a0a08dcacd15aa2754569411795c62b6c575805515b1043e571810995b62bac4ea8ae8805b00b45714103962629dc0d38ac481f314fc54240f58eee0dac18a806b19a103ce08f8b1c81e3000c00a8a8e809f03ec1df813d0ea21d3c027868303ce232a077c39d013d03b61d5873f0525017e39f805f032a14340b8870d0fd6116c07887a904c21d6c23c878107c607c417d85f481d7162c0ef813902d1038e0048b1481c31aec18b40bd8b5602f206fc009165d03762ce90a481b308cc660409b873e026a067c31b001503160cd833a80070bdc00140c1818203e2061c199117902f60cc84c4816b283c8608b58814f0e5405340a98afa165c3c58de8814f15f40a7859b022e16ca052c59b0afe0732011c5990045027e2cb853f1119017622f805c80470e84011409b875a0ea462d40999af20a6c631405180a218bc236842b0a1e10042e0873680333a2c0ca873f075a02d400c40978f7a023e74588950a163322008c353002101f6395851480e701544ea8c8680c723b42da406193aa01545ba405b99ee1efc42b85450aba1bba02ac1f50f8a1aa2025c5ff00b9011644486c5055500de1cf838f0b3616cc0118037046a215201bc38f0b360b9c2d9401999920064299401182ea07f2000c03700020bdc001800d0022011414181d0808b000417b8003001a00dc83d800105ee000c006826300221ddc10c403780020bdc001800d00aa0ec4131827c801b0bdc0018001002200340d981d4801b00440ea800105ee000c02a800d0796012a006c01103aa000417b8003002201541e582630762015414f805b039e033c669847a8003000417b80031bd6018c00480371aca0184000801105ee000c6d8804500e606f403e853f15422cd45aa800d150901f60048a9b165e29fc0068b4880e7000403180611b62002400882f700061c8c315807d03a100de01b8061037a01ca01bc06300120044030800105ee000c01b87230c5601f62408db1198e07543a481230241018600082f7000637ac0304077960229d41268ac280c3018c00480111436000418d82f7000608ec03b80450b6621544308e8b0f2601f45518b4915aa0e7c6b189b308060e3c072816d161a25f4030832a80fb000403182f700060044004823b00ee011450d831b074201f40478745024a21d462789b2811f0024020857f0b66049442a806b112a085c5a3407d80122a8454d83e5052101de03180090476004400080730eea09640e58099040501ce03180090022286c0008119006e16cc42b87bf006200a412c8045073e01d4148809f166d01be54d853d1529018e2538000808b00445498b15008a0eb458e4049952e29ac0f78a8a8083) (q (ReplayFast.packedGroup 6 0xe0018a8d003a073a016ca9711ea2a3a010c53f1541007601680030042019409a84a7014610bc01d83ab14ba00745d880911765007600e857f177627545e1401d87560a4400e40a3875600ec1f28291085e007615f801c80cb000c054402193ce000e0e78003005a065c05180650042001405ac035001100861d680211b462ba40488ade8043140c0108011021d028e01680a30f8e02d406680de816b00b40518065121a1f3c44e87c710f607546d18b3481470ea40168065014627ec066800881470334037ca01012227da032c02d019a019200dc0110b0215f45c54003800603340164003801201bc0018065014602ac3e3801b01bd02ae0108adf11ea29c2051c9f913f627bc05189e480df002400280cf00ca0eb4148806f15d2006e06787c7003627d2037c0cf00ca0eb4004800513f227b429c846b053621d2032c011166e2bac3e38a02805b00b454f80cb0b3201bc01d802d00ca02ac05a8b9a8157090c2c08a6a80cb01bc05580bb00c901be032802d01962a342818495113a20342db84a500dd032e01680a8815700b40548a8d048615f454c40a980222a8a032c011005a2a8c54688f7152d00b600081cf00ca032c05d802c80cb00b406580a900ca02ac1d6859b0b6a03f403f834d10aa1c0434581cf1d1633240b680e5000a012e0cb858f08be168c2528497215215e40df81dd05b2034c0258778819702a4184806515d102ae2be8ae08153029c032c02d00ca2434054887f0156032c74588550b6e36b482640cb8afa2cf2055c77f00c902a6032890d1d162154016877f0b0202ac05480bb0183004454340bb832e02b601a8004815315f405440ab80223a0c5aa40a980222d02032c9ed009e00b44ff82431b2a0dec0d7404f8022280a016c02d00ca029c56f8021001223d4027800516d9013e008804e814f004457540658f8e019443f8b3280cb1f1c0088b36805b27b40088a0313fe23dc4fb401d80ca295a008c001004e029c00e8131005a00442f940a780220074577402d804e00b2052c57f15e500b600e80150059028e29c80a6803b009c00e408f8012036c2cb825f16f6295c0318c92803b004400e81d6811b1efc046401d805a00741e78b5100222c6c16b8a00803b009c00e400f8f7e003c3e8401d811e007204fcb7306b2320a047c08f079e027c04b83cf00763a0c43087931a3e0e742f88318813f023c1e7801113e62c64174808f002227cc1e78b19002217c4181409b94de016c56540999506016c59e406980d2019a04bc30713fe0b2c56840958afa29f2047c027005901b6374835e80d329dc1ac8b1080cf0884529406599261f1c5de402d8022075200ec1d70023333c0328849002200540e74011805a24bc1e88011003a11741858a82805b01940f6401d80ce24bc00885ad0ba61dc422e801d001200ec016401d85ee067c0b283950b02140c11d8551003a380c42b814f010a1efc0348b2c80cf410c032c9270021003600689ee80bf165c1f64059a16233dc61b405794da02e455940518a06105c24d859716222bbc86181028053129c008402789520042012c11b1589004600080110026072c0048025168e2bd453f805b0cfa2ce2012c0270002004400981cb0232009400e88551d16100c5768a751616016c33e8b02804f00040088013039600942cd8009004e037c5a38af514fe016c0f78b3901d62b32013c029095e004400981cb0232007442c878d10ae1efc3b886eb01f62dfc03a819d004e0d4429f86310e7a1cec3748701031e184a014c4af0022004c0e58119003a215c3df87710dd600a4028802705920af455f4051895e004c00881cb0232007401487710dd6014457482bd1575014608c801d005221643c680010a7e014401082bd1551014602882bd14da03ac02d8ab280a329c4553805b06be0564570402990ae1efc0008af915062d440ce805b01d62cf2009c051004a166c004801301be2d2413a81d910a9004e01280291b1601042bf8067002500a60088025005209dc028c4af00a20024032405180a20044012805703960462028c4af004a166c2bf804f003a0ea442a885710b6216474588950f7e20bc3c7878d036a06dc02c8b5316aa056c0284029839600a2028c53f095e2d4c0018afd125a009407481730afe00440e581211ac21f443c380510129016643d88f716a1013e2bf8aeb11522ba2014c11900ae013c5aa8a8515a600a40a64057966e22a459a404f8a7e35d442a88951b122a1c0528ad4809306c40c58d8b00d61c8c708817500272c341488b0a8023004c008804902ee2b6a024c011004a06c40718b110b3612bc13a88551d16052c009805900a62c6c0008aef01d62c4c02d80a914ee051c0c24011809e00941cf80010b3600240088af315ea15fc0248af904ea0b3403f885515820394745831308062bb2024c011009e000400980250092017c1c78ac08023013c01280010026166c004838d00be01b45978b3300222c0407d805680db15fc0128001009e0e341cf859b00fe16d4072885510c23a2c3c985b912fa05b41a88d070629017e1cf859b01ce0c5405d80e51aed013e004804f15c612bc158404f8002009402f84af009e2be41668ac0809f013c56f82b31591013e1c6804e80bf0004024805f0146008202fc04900be0e340248025009f0e7c2bf809f06862d42024c013004a) (ReplayFast.packedGroup 6 0x3eea009c7f7196631cc517400f975a27ea003c3b7032e098c77b85e901ae0a14438804d0fba0112002c005094e000c0038115000a0cf404b800e800b003c0098001000e04540048005002a005c57d80551615005e009800f000e04540048005002a0e840018b350afe0b2c1a68ad30d1634ea00ac3a1000227540528290801f005c25380170026001c08a8009000a003c3ba82dd215a071c33c87750012004400a8021008215fc024401580061dd4265800900021bac00f86f107be0aa4072801515160b1c5444015802a1e8200fc6ff0dba021c00ac707008e0b1c55d400f800e004c58888cf10aa210c2bf81150012001400a800115de005c0018b1b11522a4c00f800f00060444086401f96fa037200bc017003e2c640148b51000e045400981970612001401a8007022a004c1848005075a000401b8b3c803f009400f8003002e0cf40098001038e00bc2cc801115de2bfc5628b1b0eee0c541b58393215a3554710889f090609c46f24025803e005c0018007022a0cf40098197059e010c0568024806f15f42a2804a804b2b4c561814102a62b2a00fc017004a071c0038115006e001401f8197000e000c19e804f006a007c1648a88803f0b2400f4053894a036200fc00700260eb4000801f0c92012e03f8ddb069a26cc07287010d1605b4025404f822a2b4c5528035159612945638555013a194c03d403f80060edc000833d005e164c1b3824f04a2047401f8379011602c201bc00100060cf40178013008600dc164804e806f004c0018d0915423a0c78185030b3200dc001404f95760c24544404395160c24569403780860d9c12783db1bea114412840258006001c00b833d05d1005e0098001000e000c00b8aef15f22bcc2bf81c7151e04bc1678ac0802b004403c80151621005e0038115001200140098025002e2d4458c83090053071c54f4025800e045400480050026000400880f5038e008444883091615008654b8aa1004236645484017800e04540048005002e00a40e380070012004416780248053000c062810b038e2c6c014888b1d0500a60088aad1636014c036846e802f001c08a8009000a004c00b8029059e2a2a014c003075a0c2401b8ad31a120b2455d401780060edc0038115001200140098263002e2a5c550857f1a32049a00bc003075a0c2401b81891669004e00880170026013c01440178022005c55188fb00222cdc2bf80070012017c2da88610f26005c551800115fa000c3548b0d009e2d4c04182cb15a9013e16b80068053004444780178362001c08a81d5000e00440018017067a2b546d182cf16a5005e0088007022a00240028b370afe166c2da88551d16100c5868003002e2b541658b1d059e2d4c3ba86eb058e2af200bc1b1022a07541db819704c63bdc062842118c2222436280d110e1005678188ce8027129c5a94007804e001c006400f9626275459f4007804e065c00780b5000a004400381c713ce280c1848a00800f065c00780b5000e0012007c00f0052003c0088013000e071c6d189e714060eb4037401384ce27ea003c007009d003e01382f7009e003c0e3801313f627e40dd89e7001215f40d083ad10ea26cc345812501ca05b4380804a802727e450089e70afa22a2007c04f05ee164c0cb80110eee0b7485685ff000e00ec4fd805d016d001e02d89f28007004c039800f094e000c00380aa8007000c0e38003038a004c0328003002a001c00881088027003c2cc8003000e004c04881c9002e028401d8099015629c42c085b510aa22540fa84e515b1028655f90c114e10266009800700060054538808d15c1005e00181c9002d0246003807315ce0b5c56d4073804e005e00389ec8027001c0018ae7038e000c0e280e0801f029c003c0170026003c00383ab000600540cc8073012202d404c88f50142160414884a71669026653f8a850522368c08c4091812223d404c80a19b46037a04cc5810522023459f409194fa2a142be829104ce29fa039c017001e001c1d58003002a066403980910b0223d41218b3316a200d41488b448123000c00a8007001e01cc0cc801115062a140908495006a22740f28a7e80e7007412185810129007604c8b50802f004c0078007000607246ca8017048601ca00bc3ab002d004e00787f3000e004c00e84a9058201ce25389fe803b12a44f94013875600440098017801201bc4fd400f8006071c00b8003001e04540038199003a001401a82bf1626129c2be82431631007600b800f000e0afc2538b19094a1254587801d1139005e0078073002d00de01b8b10802f0afc00b4073801e000c08a800901b6001c00a80910afe033c58880a100e5024608a800901b60eac14882bf1635016e4ea8a00801f000c0e38003038a016c007806584ce001202dc0070756009c00784a700dd003e4f982c113fd001e0088091000e2c740518ad50596009c501400780b600440328091150e000c0cc800715aa02a400890c1006a017a003c00303920194048801116aa2a1c2c08003002a066401d80071aea215c2d5800e80b700440328a87000600545a0805b16a902a60e48a0281470044139409180ca000c0318014811b023467b4063812200440098009150e2cdc501805f00c5024600885810afe2e1a032c003002207140af819f0362004475d4003804e000a00ec80d1255)))) (q (q (ReplayFast.packedGroup 5 0x29d454282e51c5a0d542a48899002629e200cc00f0a6e006c2cc8019007600a4004858f005602243088024805727ec8608d648013002405989fa805300640078537000a024c2c580230c2200e4012c4c1004206640c185a70af23e1c230871d128d008e0048a7e8033006c2cc8019001e001400185030a7e139c54288f521822cd400e8ad28037003c00bc0110a12129400b4019804e007a007c0270046166400780190b0216cc42a8857112a1efc3e880af0056431447a8081000600ec75581f50d0e2c0200cc00514ea2a146ce8e2c801f008c2cc801b003e00a42c083950b66215c3df87d11ac200cc0a4800f11ea166486285810b66215400c8ac9004a36b4566402595a61664383802f0085006600183b7000a098c00e8d330fe200b2007ca010b3216cc42a800500060a3c00c89e7004a0c344fb800f0b321c1c017c199000606442d5816d10f212e403e4029804600140018a850b6e215444a802914fe2eb40104029800a000c184855b14d61a2c6144023804600a40178005002200ec0a8806b00c62c345aa88591d520d5408340298046007c014802f8b02004450180c915a900a6002800300c6007634381cf03320edc1318eab0716035417881050841006e00d8599003a00a40178005012a006c00e80290b3200bc0028a75219a2a12014c029011a054442a889503ea2c0a014c0050b6e215444a81f514e9007600d859900520074017c03b000a16042d988570f7e358467b8085218a2b2a00ec02900360074017801f1b4600ec018402f800a2792014c0290a06006c2cc801d006e02344fc8b13218a00bc5654037803e0074281802f1b46001400d89e500631664002816f059e29ba017c005000600441318ea90b9e34fc05f8fe506ce244c1a540298786007a00dc4cf0035007e00281d68037007c011803b000a006c00880591405008e00280c0803f00140088a87011a2d0200ec0050516000c00b85990b66215442b88950f7e00a40fa801d071a0e8421480230e8a1c041a8868b005e007c03b8595015e1f44030401f86a2007a017c02903ea0014008801f16120b5c118808d140d007e2ab8002803b005c002828b0b3216cc42a889510ae1efc01481f500060074017801f099601da017c0050516005c2cc85b310ae1efc014801d10aa2254004802f00a21dd4375855100ea015c66d8e2903d6026a017c003076e001413184cb011e34642ad4029800a00ec018401f813e019a00ec017003e001414580170b3216cc42b87bf003a00a403a803d0136134416789e480530084012c7f10005008600281ce803f001414585990b66215c3df8068802f0014031401588be) (ReplayFast.packedGroup 4 0x244c05c85ab104e1d64011890b0c2218cc28f4007800e0b0c012403d801200ee16780128073002c1648026806b1d0c3c1400d894a1504006403184c60ec41c54021801200840028031004a0cf416580268063002415f8020805f129c0024015800a00540e38037005e00842538629108d00be253802e802b004400280150062117c1d980330332163c754868700e2017430384a5051a155406a80c70ec6030c1964015804e00140cc858f002a12e40198037006a007c011858503b6053c3e0883f001e014c26f403780020022019c001000500c600081d68007000c00440018002058a017c001130100b6000829c805700040b0402980022a72013c001159d00960008ae48047000459d402180022c5a00fc00115ed006e0008b4280330004583401780022d3a009c001169500460008a80801f00045a6400d80022c92005c001156d002600089fc800b0004005400384f200060008027000a003c2cc800300120032001c01f0022132c001400d801a43045604011800a160400785990012000c57c800d21820b5c5608aef025e1fc4547400580120014539400f80222bf4004c027001e00640098581002e166400d803b001202242cc803b005600840cc80b48037004429f806b1b762c2a009c00501f200ec0118a6f072603e401c80c10126)) (q (ReplayFast.packedGroup 3 0x22844448eb080030004007802d00360014001801f0012008c25380068013001405c837b0021001e0048013001e000c00f801b001a00a419c8019005a00142c4801d000e004200ec013001200140cf8601003a005c43f8024801b000c00f800f005a006c00281990766071c2d580110172008c253800d038623a405e402d800a12a4017802c807300ec013402d807a009a006c16d0026001400d845f0066163c0008601005a002439480170b3a003c3838039004a21fc4148029113616ac75e85790972003428a4039800a163c3008017007e071c1bd818b0052342401c403f801e00043948033003e001400d8011039e) (q (ReplayFast.packedGroup 2 0x1608a8006800704543ba81c7000a000c0098771005221fc00b4005800a1dd401c400584de00143438026800f00840eb4003804a000c00990ad000e009c3b880290592005c684800a800f42b43b88033003e009c1d880290726005c0078ccd0031000e0ea8025215a32440cb826300660ec401880350dc2) (ReplayFast.packedGroup 0 0x37005e001408a8001002a073c00280030055)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33464 : (runProg 6 (evenMask 217) (s33464,get4 s33464 0) p33464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h80 h83 h88 h94 h103 h104 h112 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have good : Claims4 f s33464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,(R (R (R Z4748 u12 12) u76 76) u124 124),Z924,Z924⟩,⟨Z1773,(R Z5370 u124 124),Z1773,Z1773⟩,⟨(R u113 Z2554 113),Z7276,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z164,Z3829,Z164,Z164⟩,⟨Z1131,(R (R (R Z4916 u12 12) u76 76) u112 112),Z1131,Z1131⟩,⟨(R u104 Z1963 104),(R Z5647 u124 124),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2777 126),Z7846,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4082 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1323,(R (R Z4993 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2188,Z6134,Z2188,Z2188⟩,Z2999⟩,⟨⟨Z556,Z4348,Z556,Z556⟩,⟨(R u93 Z1490 93),Z5158,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6630,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,Z4793,Z991,Z991⟩,⟨Z1828,Z5439,Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R Z7521 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3899 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z5806,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u103 Z2819 103)⟩,⟨⟨Z380,(R (R Z4106 u12 12) u76 76),Z380,Z380⟩,⟨(R Z1355 u94 94),(R (R Z5014 u12 12) u76 76),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2224,Z6270,Z2224,Z2224⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z693 u16 16),(R Z4412 u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5217 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),(R Z6730 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1007 24),(R Z4823 u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 Z1855 104),(R Z5502 u112 112),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2661,(R (R Z7629 u64 64) u83 83),Z2661,Z2661⟩⟩,⟨⟨Z276,Z4023,Z276,Z276⟩,⟨(R u24 Z1210 24),(R (R Z4953 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2110 109),Z5986,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u24 Z2853 24)⟩,⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R (R Z5041 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2250,(R Z6426 u83 83),Z2250,Z2250⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u80 Z759 80),(R Z4603 u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1595 93),Z5279,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),(R Z6838 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1065,Z4869,Z1065,Z1065⟩,⟨(R u109 Z1905 109),Z5550,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z7776,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z298,(R (R Z4063 u12 12) u76 76),Z298,Z298⟩,⟨(R u24 Z1227 24),(R (R Z4972 u12 12) u76 76),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2165,Z6062,Z2165,Z2165⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z506 u76 76),Z4252,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1431,Z5082,Z1431,Z1431⟩,⟨(R u45 Z2306 45),Z6546,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4720,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,Z5323,Z1723,Z1723⟩,⟨Z2522,(R Z6916 u64 64),Z2522,Z2522⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,Z4757,Z931,Z931⟩,⟨(R u103 Z1796 103),Z5404,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2558 113),Z7346,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z173,Z3861,Z173,Z173⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4921 u12 12) u76 76),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5694,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z2783⟩,⟨⟨(R u103 Z342 103),(R (R Z4086 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1330,(R (R Z4998 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,Z3006⟩,⟨⟨(R Z560 u76 76),Z4366,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5173 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6654,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3328⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨(R u24 Z995 24),Z4799,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1838,Z5464,Z1838,Z1838⟩,⟨(R u113 Z2615 113),(R Z7551 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3980,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R Z4939 u12 12) u76 76),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z5853 u112 112),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u104 Z386 104),(R (R (R Z4111 u12 12) u76 76) u124 124),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1360,(R (R (R Z5018 u12 12) u76 76) u124 124),Z1360,Z1360⟩,⟨Z2235,Z6362,Z2235,Z2235⟩,Z3054⟩,⟨⟨(R u80 Z708 80),Z4488,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),Z5228,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6772,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,(R Z4835 u124 124),Z1030,Z1030⟩,⟨Z1859,Z5517,Z1859,Z1859⟩,⟨Z2673,Z7716,Z2673,Z2673⟩⟩,⟨⟨Z285,Z4048,Z285,Z285⟩,⟨(R u24 Z1214 24),(R (R Z4957 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2122 109),Z6006,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u104 Z2869 104)⟩,⟨⟨Z465,Z4196,Z465,Z465⟩,⟨Z1409,(R (R Z5046 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2259,(R (R Z6446 u64 64) u83 83),Z2259,Z2259⟩,(R u126 Z3201 126)⟩,⟨⟨(R u80 Z811 80),Z4651,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u80 Z1642 80),Z5299,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2509 113),(R Z6847 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3780,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R Z4898 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R Z5567 u112 112),Z1924,Z1924⟩,⟨Z2737,(R Z7796 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z314,(R (R Z4067 u12 12) u76 76),Z314,Z314⟩,⟨(R u29 Z1266 29),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2175,Z6078,Z2175,Z2175⟩,Z2946⟩,⟨⟨Z510,Z4313,Z510,Z510⟩,⟨Z1450,Z5096,Z1450,Z1450⟩,⟨(R u109 Z2315 109),Z6562,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3260 u125 125)⟩,⟨⟨Z883,(R (R Z4735 u12 12) u76 76),Z883,Z883⟩,⟨Z1736,Z5330,Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z7017,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z4774,Z941,Z941⟩,⟨(R u103 Z1809 103),Z5418,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),(R Z7397 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z183,Z3868,Z183,Z183⟩,⟨(R u24 Z1151 24),(R (R Z4925 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5718,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z2792⟩,⟨⟨(R u103 Z346 103),(R (R Z4095 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1341,(R (R Z5003 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2210,(R Z6182 u83 83),Z2210,Z2210⟩,Z3037⟩,⟨⟨Z618,Z4384,Z618,Z618⟩,⟨(R u29 Z1503 29),Z5194,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z6678,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z4806,Z999,Z999⟩,⟨Z1847,(R Z5476 u112 112),Z1847,Z1847⟩,⟨Z2646,(R Z7582 u83 83),Z2646,Z2646⟩⟩,⟨⟨Z261,Z3992,Z261,Z261⟩,⟨(R u24 Z1202 24),(R (R Z4943 u12 12) u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z2069 104),(R Z5861 u124 124),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u103 Z2830 103)⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R Z4119 u12 12) u76 76),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1370,(R (R (R Z5024 u12 12) u76 76) u112 112),Z1370,Z1370⟩,⟨Z2239,Z6382,Z2239,Z2239⟩,Z3066⟩,⟨⟨Z724,Z4531,Z724,Z724⟩,⟨(R u93 Z1581 93),Z5238,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6800,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1037 u83 83) u88 88),Z4849,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u104 Z1863 104),Z5528,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2678 u124 124),(R Z7729 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z290,(R (R Z4054 u12 12) u76 76),Z290,Z290⟩,⟨(R u24 Z1218 24),(R (R Z4962 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2145,Z6022,Z2145,Z2145⟩,Z2877⟩,⟨⟨(R Z483 u12 12),Z4206,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,(R (R (R Z5051 u12 12) u76 76) u124 124),Z1413,Z1413⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z6514,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z4664 u124 124),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5309,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6863,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,(R (R Z4907 u12 12) u76 76),Z1101,Z1101⟩,⟨(R Z1946 u40 40),(R Z5577 u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2764,(R Z7822 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4072 u12 12) u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2179,Z6094,Z2179,Z2179⟩,(R u126 Z2978 126)⟩,⟨⟨Z525,Z4318,Z525,Z525⟩,⟨(R (R Z1465 u76 76) u124 124),Z5123,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),Z6574,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 Z3294 126)⟩,⟨⟨Z903,(R (R Z4739 u12 12) u76 76),Z903,Z903⟩,⟨Z1754,(R Z5337 u124 124),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z7046,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z4785,Z960,Z960⟩,⟨Z1821,Z5427,Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R (R Z7500 u64 64) u83 83),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z190,Z3882,Z190,Z190⟩,⟨(R u24 Z1157 24),(R (R Z4930 u12 12) u76 76),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5796,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z2815⟩,⟨⟨(R u24 Z356 24),(R (R Z4100 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1348,(R (R Z5008 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2219,Z6214,Z2219,Z2219⟩,Z3043⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4395,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z5207,Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z6690,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1003,Z4815,Z1003,Z1003⟩,⟨(R u104 Z1851 104),Z5495,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2652,(R Z7616 u83 83),Z2652,Z2652⟩⟩,⟨⟨Z267,Z4008,Z267,Z267⟩,⟨(R u24 Z1206 24),(R (R Z4948 u12 12) u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2083,Z5962,Z2083,Z2083⟩,Z2835⟩,⟨⟨(R u1 Z421 1),Z4132,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1383,(R (R Z5036 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2243,(R Z6406 u83 83),Z2243,Z2243⟩,(R Z3075 u64 64)⟩,⟨⟨(R u80 Z755 80),Z4539,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1591 93),Z5254,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6812 u83 83),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1041 u88 88),Z4859,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5537 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2687 49),(R Z7740 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z294,(R (R Z4059 u12 12) u76 76),Z294,Z294⟩,⟨(R u24 Z1222 24),(R (R Z4967 u12 12) u76 76),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,(R Z2888 u88 88)⟩,⟨⟨Z502,Z4218,Z502,Z502⟩,⟨Z1422,Z5059,Z1422,Z1422⟩,⟨(R u45 Z2298 45),Z6534,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3233 u64 64)⟩,⟨⟨Z830,(R Z4683 u124 124),Z830,Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5316,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6876,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3493⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨Z1114,(R (R Z4911 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u104 Z1954 104),Z5592,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2771 126),(R Z7829 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4076 u12 12) u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1310,(R (R Z4987 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2184,Z6114,Z2184,Z2184⟩,(R u126 Z2990 126)⟩,⟨⟨Z550,Z4334,Z550,Z550⟩,⟨(R u29 Z1475 29),Z5141,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6590,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3317⟩,⟨⟨Z920,(R (R Z4744 u12 12) u76 76),Z920,Z920⟩,⟨Z1761,Z5363,Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z7165,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,(R (R Z4750 u12 12) u76 76),Z926,Z926⟩,⟨(R Z1788 u39 39),Z5372,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),(R Z7277 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3830,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1140,(R (R Z4917 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u104 Z1966 104),Z5654,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2778 126),(R Z7848 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4083 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1327,(R (R Z4995 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,Z3000⟩,⟨⟨Z557,Z4354,Z557,Z557⟩,⟨(R u93 Z1491 93),Z5159,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6634,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z4795,Z992,Z992⟩,⟨Z1832,Z5448,Z1832,Z1832⟩,⟨(R u113 Z2604 113),(R Z7530 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3974 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,(R (R Z4936 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u103 Z2029 103),Z5839,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2820⟩,⟨⟨(R u80 Z381 80),(R (R Z4107 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1356 u94 94),(R (R Z5015 u12 12) u76 76),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2225,Z6274,Z2225,Z2225⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z694 u16 16),Z4418,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),Z5218,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6741,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1008 24),Z4825,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 Z1856 104),(R Z5503 u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2664,Z7690,Z2664,Z2664⟩⟩,⟨⟨Z281,Z4028,Z281,Z281⟩,⟨(R u24 Z1211 24),(R (R Z4954 u12 12) u76 76),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 Z2115 109),Z5990,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4180 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R (R (R Z5042 u12 12) u76 76) u112 112),Z1402,Z1402⟩,⟨Z2253,(R Z6430 u83 83),Z2253,Z2253⟩,(R u126 Z3195 126)⟩,⟨⟨Z776,(R Z4611 u124 124),Z776,Z776⟩,⟨Z1606,(R Z5282 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6839,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z4885,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z5552,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z7780,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z299,(R (R Z4064 u12 12) u76 76),Z299,Z299⟩,⟨Z1254,(R (R Z4973 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2166,Z6066,Z2166,Z2166⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z507 u76 76),Z4254,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1440,Z5084,Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z6550,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3243⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4728 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,Z5327,Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z6985,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z4764,Z932,Z932⟩,⟨(R u103 Z1797 103),(R Z5405 u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2575,Z7381,Z2575,Z2575⟩⟩,⟨⟨Z177,Z3863,Z177,Z177⟩,⟨(R Z1146 u94 94),(R (R Z4922 u12 12) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5697,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z2787⟩,⟨⟨Z343,(R (R Z4087 u12 12) u76 76),Z343,Z343⟩,⟨Z1333,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1333,Z1333⟩,⟨Z2199,Z6162,Z2199,Z2199⟩,Z3009⟩,⟨⟨(R Z561 u76 76),Z4368,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5177,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6658,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z996 24),Z4801,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1839 u40 40),Z5466,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2626 u83 83),(R Z7556 u64 64),(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨(R u65 Z233 65),Z3984,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),(R (R Z4940 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5856 u112 112),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u103 Z2827 103)⟩,⟨⟨(R u104 (R u80 Z388 80) 104),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1364,(R (R Z5020 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2236,Z6366,Z2236,Z2236⟩,Z3056⟩,⟨⟨(R u80 Z710 80),Z4515,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1568 29),Z5229,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6793 u83 83),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,Z4839,Z1031,Z1031⟩,⟨Z1860,Z5522,Z1860,Z1860⟩,⟨(R Z2675 u124 124),(R Z7717 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z287,(R (R Z4050 u12 12) u76 76),Z287,Z287⟩,⟨(R u24 Z1215 24),(R (R Z4959 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2133,Z6010,Z2133,Z2133⟩,Z2871⟩,⟨⟨Z466,Z4199,Z466,Z466⟩,⟨(R Z1410 u83 83),(R (R (R Z5047 u12 12) u76 76) u112 112),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R Z2266 u12 12),Z6494,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u80 Z817 80),(R Z4655 u112 112),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u80 Z1651 80),(R Z5300 u124 124),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2510 113),Z6849,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,(R Z5572 u112 112),Z1930,Z1930⟩,⟨Z2750,Z7818,Z2750,Z2750⟩⟩,⟨⟨Z317,(R (R Z4068 u12 12) u76 76),Z317,Z317⟩,⟨(R u93 Z1281 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2176,Z6082,Z2176,Z2176⟩,Z2950⟩,⟨⟨(R Z511 u76 76),Z4314,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5101,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2317 109),(R Z6565 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3261 u125 125)⟩,⟨⟨Z894,(R (R Z4736 u12 12) u76 76),Z894,Z894⟩,⟨Z1737,Z5334,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z7019,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z957,Z4780,Z957,Z957⟩,⟨Z1815,Z5420,Z1815,Z1815⟩,⟨(R u49 Z2579 49),(R Z7490 u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z186,Z3875,Z186,Z186⟩,⟨(R u24 Z1152 24),(R (R Z4926 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5722 u124 124),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z2796⟩,⟨⟨Z347,(R (R Z4096 u12 12) u76 76),Z347,Z347⟩,⟨Z1342,(R (R Z5005 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2211,Z6194,Z2211,Z2211⟩,Z3038⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4385,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5198,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6681,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1000 24),Z4809,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1848,Z5477,Z1848,Z1848⟩,⟨Z2648,(R Z7586 u83 83),Z2648,Z2648⟩⟩,⟨⟨Z262,Z3994,Z262,Z262⟩,⟨(R u24 Z1203 24),(R (R Z4945 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z2072 104),Z5875,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z2831⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R (R Z4120 u12 12) u76 76),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1376,(R (R Z5025 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2240,Z6386,Z2240,Z2240⟩,Z3067⟩,⟨⟨(R Z746 u16 16),(R Z4534 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5244 u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6805 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3399⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨(R (R Z1038 u83 83) u88 88),Z4852,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1864,Z5531,Z1864,Z1864⟩,⟨(R Z2679 u124 124),(R Z7732 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z291,(R (R Z4055 u12 12) u76 76),Z291,Z291⟩,⟨(R u24 Z1219 24),(R (R (R Z4963 u12 12) u76 76) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2150,(R Z6026 u64 64),Z2150,Z2150⟩,(R u104 Z2878 104)⟩,⟨⟨Z491,Z4207,Z491,Z491⟩,⟨Z1414,(R (R Z5053 u12 12) u76 76),Z1414,Z1414⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6518,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z4672,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5311 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6867,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3801,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1107 24),(R (R Z4908 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1947 u40 40),(R (R Z5578 u112 112) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u126 Z2768 126),Z7823,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z324 u39 39),(R (R Z4073 u12 12) u76 76),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1293 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2181,(R Z6098 u64 64),Z2181,Z2181⟩,(R u126 Z2979 126)⟩,⟨⟨Z530,Z4322,Z530,Z530⟩,⟨(R u29 Z1468 29),Z5127,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6578,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3299⟩,⟨⟨Z904,(R (R Z4740 u12 12) u76 76),Z904,Z904⟩,⟨Z1755,Z5339,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R Z7106 u64 64) u83 83),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z4787,Z962,Z962⟩,⟨Z1822,Z5430,Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z7515,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3883,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1158 24),(R (R Z4931 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2016 103),(R Z5797 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4102 u12 12) u76 76) u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1349,(R (R (R Z5009 u12 12) u76 76) u124 124),Z1349,Z1349⟩,⟨Z2220,Z6218,Z2220,Z2220⟩,Z3044⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4406,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z5208,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),Z6694,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,Z4816,Z1004,Z1004⟩,⟨Z1852,(R Z5496 u124 124),Z1852,Z1852⟩,⟨Z2653,(R (R Z7617 u64 64) u83 83),Z2653,Z2653⟩⟩,⟨⟨Z268,Z4012,Z268,Z268⟩,⟨(R u24 Z1207 24),(R (R (R Z4949 u12 12) u76 76) u124 124),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u45 Z2084 45),Z5966,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2840⟩,⟨⟨Z429,Z4134,Z429,Z429⟩,⟨Z1390,(R (R (R Z5037 u12 12) u76 76) u112 112),Z1390,Z1390⟩,⟨Z2245,(R Z6410 u83 83),Z2245,Z2245⟩,(R Z3077 u64 64)⟩,⟨⟨(R u80 Z756 80),Z4588,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1592 93),Z5259,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),(R (R Z6817 u64 64) u83 83),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,Z4861,Z1042,Z1042⟩,⟨(R u45 Z1880 45),Z5541,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2705,Z7748,Z2705,Z2705⟩⟩,⟨⟨Z295,(R (R Z4060 u12 12) u76 76),Z295,Z295⟩,⟨(R u24 Z1223 24),(R (R Z4968 u12 12) u76 76),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2157,Z6046,Z2157,Z2157⟩,(R u49 Z2907 49)⟩,⟨⟨Z503,Z4220,Z503,Z503⟩,⟨Z1424,Z5064,Z1424,Z1424⟩,⟨(R u45 Z2299 45),Z6541,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5318,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6894,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩⟩,⟨⟨⟨Z160,Z3821,Z160,Z160⟩,⟨Z1120,(R (R Z4912 u12 12) u76 76),Z1120,Z1120⟩,⟨Z1957,Z5639,Z1957,Z1957⟩,⟨Z2773,(R Z7832 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z332,(R (R Z4078 u12 12) u76 76),Z332,Z332⟩,⟨Z1311,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1311,Z1311⟩,⟨Z2185,(R Z6118 u83 83),Z2185,Z2185⟩,(R u126 Z2991 126)⟩,⟨⟨Z551,Z4335,Z551,Z551⟩,⟨(R u29 Z1476 29),(R Z5145 u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z6594,Z2329,Z2329⟩,Z3319⟩,⟨⟨Z921,(R (R Z4745 u12 12) u76 76),Z921,Z921⟩,⟨Z1762,Z5367,Z1762,Z1762⟩,⟨(R u113 Z2551 113),(R Z7169 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z927,Z4754,Z927,Z927⟩,⟨Z1789,Z5383,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z7285,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3854,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z4918 u12 12) u76 76) u124 124),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1969,Z5674,Z1969,Z1969⟩,Z2779⟩,⟨⟨Z340,(R (R Z4084 u12 12) u76 76),Z340,Z340⟩,⟨Z1328,(R (R Z4996 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2191,Z6146,Z2191,Z2191⟩,Z3004⟩,⟨⟨Z558,Z4356,Z558,Z558⟩,⟨(R u93 Z1493 93),(R Z5162 u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6638,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,(R Z4796 u124 124),Z993,Z993⟩,⟨Z1833,(R Z5449 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R Z7538 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3975 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1195 u83 83) u88 88),(R (R Z4937 u12 12) u76 76),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5842,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u103 Z2821 103)⟩,⟨⟨(R u104 Z383 104),(R (R Z4108 u12 12) u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1358 u94 94),(R (R (R Z5016 u12 12) u76 76) u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2230,Z6278,Z2230,Z2230⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z695 u16 16),Z4435,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),Z5221,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),(R Z6747 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,Z4826,Z1009,Z1009⟩,⟨(R u104 Z1857 104),Z5512,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2667,Z7698,Z2667,Z2667⟩⟩,⟨⟨Z282,(R Z4032 u112 112),Z282,Z282⟩,⟨(R u24 Z1212 24),(R (R Z4955 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2116 109),Z5994,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2867⟩,⟨⟨Z455,Z4188,Z455,Z455⟩,⟨(R Z1407 u83 83),(R (R Z5043 u12 12) u76 76),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2254,(R Z6434 u83 83),Z2254,Z2254⟩,(R u126 Z3196 126)⟩,⟨⟨(R u80 Z805 80),(R Z4612 u124 124),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5297,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6841,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z4888,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5553,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2731 u125 125),(R Z7781 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z300,(R (R Z4065 u12 12) u76 76),Z300,Z300⟩,⟨(R u29 Z1255 29),(R (R (R Z4974 u12 12) u76 76) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6074,Z2170,Z2170⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z508 u76 76),Z4258,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1441,Z5088,Z1441,Z1441⟩,⟨(R u109 Z2313 109),Z6554,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4733 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,Z5328,Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R Z6991 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,Z4767,Z933,Z933⟩,⟨(R u103 Z1798 103),Z5407,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2576 49),(R Z7382 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z179,Z3864,Z179,Z179⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z4923 u12 12) u76 76),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5698 u112 112),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z2789⟩,⟨⟨(R u103 Z344 103),(R (R Z4088 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1335,(R (R Z5001 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2205,(R Z6166 u64 64),Z2205,Z2205⟩,Z3011⟩,⟨⟨(R Z562 u76 76),Z4374,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),Z5179,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6662,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,Z4802,Z997,Z997⟩,⟨(R u104 Z1845 104),Z5469,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2628,Z7559,Z2628,Z2628⟩⟩,⟨⟨Z244,Z3986,Z244,Z244⟩,⟨(R (R Z1199 u83 83) u88 88),(R (R Z4941 u12 12) u76 76),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5857 u124 124),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z2828⟩,⟨⟨(R u80 Z390 80),(R (R Z4117 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1368,(R (R Z5022 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2237,Z6374,Z2237,Z2237⟩,Z3060⟩,⟨⟨(R u80 Z712 80),Z4516,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1569 29),(R Z5230 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),Z6795,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1035,Z4842,Z1035,Z1035⟩,⟨(R u104 Z1861 104),Z5526,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2676 u124 124),(R Z7722 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z288,(R (R Z4051 u12 12) u76 76),Z288,Z288⟩,⟨(R u24 Z1216 24),(R (R Z4960 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,(R u104 Z2872 104)⟩,⟨⟨Z476,Z4200,Z476,Z476⟩,⟨(R Z1411 u83 83),(R (R (R (R Z5048 u12 12) u76 76) u112 112) u124 124),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2270,Z6498,Z2270,Z2270⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4659,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5302,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2511 113),Z6850,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,(R (R Z4905 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1943,Z5573,Z1943,Z1943⟩,⟨Z2757,Z7819,Z2757,Z2757⟩⟩,⟨⟨Z321,(R (R Z4070 u12 12) u76 76),Z321,Z321⟩,⟨(R u93 Z1286 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2177,Z6086,Z2177,Z2177⟩,Z2961⟩,⟨⟨Z512,Z4315,Z512,Z512⟩,⟨(R (R Z1463 u76 76) u124 124),Z5109,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2318 109),(R Z6566 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3263 u125 125)⟩,⟨⟨Z900,(R (R Z4737 u12 12) u76 76),Z900,Z900⟩,⟨Z1749,(R Z5335 u112 112),Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R Z7021 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,Z4783,Z958,Z958⟩,⟨Z1818,Z5422,Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R Z7494 u83 83),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3880,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1154 24),(R (R Z4927 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5743 u112 112),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,Z2802⟩,⟨⟨Z353,(R (R Z4098 u12 12) u76 76),Z353,Z353⟩,⟨Z1343,(R (R Z5006 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2212,Z6198,Z2212,Z2212⟩,Z3041⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4387,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z5199,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6682,Z2382,Z2382⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1001 24),Z4812,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 Z1849 104),Z5488,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2650,(R (R Z7587 u64 64) u83 83),Z2650,Z2650⟩⟩,⟨⟨Z263,Z3996,Z263,Z263⟩,⟨(R u24 Z1204 24),(R (R Z4946 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 Z2075 104),Z5954,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u103 Z2832 103)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,⟨Z1380,(R (R (R Z5026 u12 12) u76 76) u124 124),Z1380,Z1380⟩,⟨Z2241,Z6390,Z2241,Z2241⟩,Z3072⟩,⟨⟨(R Z747 u16 16),(R Z4536 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),Z5252,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6807 u83 83),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3405⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R Z1039 u83 83),Z4855,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1868,Z5532,Z1868,Z1868⟩,⟨(R Z2680 u124 124),Z7734,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z292,(R (R Z4056 u12 12) u76 76),Z292,Z292⟩,⟨(R u24 Z1220 24),(R (R Z4965 u12 12) u76 76),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,(R u104 Z2880 104)⟩,⟨⟨Z492,Z4208,Z492,Z492⟩,⟨Z1417,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1417,Z1417⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R Z6529 u64 64),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,Z3211⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u112 112),(R Z4676 u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5313,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6868 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1108 24),(R (R Z4909 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1948 u40 40),(R Z5580 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2769 126),Z7825,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4074 u12 12) u76 76),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1304,(R (R Z4985 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2182,Z6102,Z2182,Z2182⟩,Z2982⟩,⟨⟨Z531,Z4332,Z531,Z531⟩,⟨(R u29 Z1471 29),(R Z5135 u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),Z6582,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 Z3305 126)⟩,⟨⟨Z906,(R (R Z4741 u12 12) u76 76),Z906,Z906⟩,⟨Z1759,Z5357,Z1759,Z1759⟩,⟨Z2548,Z7121,Z2548,Z2548⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z4788,Z989,Z989⟩,⟨Z1826,Z5434,Z1826,Z1826⟩,⟨(R u49 Z2591 49),Z7516,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3885,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1160,(R (R (R Z4932 u12 12) u76 76) u112 112),Z1160,Z1160⟩,⟨(R u103 Z2019 103),(R Z5799 u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2817⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4103 u12 12) u76 76) u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1353,(R (R Z5011 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2222,(R Z6242 u83 83),Z2222,Z2222⟩,Z3045⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4408,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z5213,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),(R Z6698 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,Z4817,Z1005,Z1005⟩,⟨Z1853,Z5498,Z1853,Z1853⟩,⟨Z2654,(R (R Z7622 u64 64) u83 83),Z2654,Z2654⟩⟩,⟨⟨Z269,Z4015,Z269,Z269⟩,⟨(R u24 Z1208 24),(R (R Z4951 u12 12) u76 76),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u45 Z2090 45),Z5974,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u24 Z2844 24)⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R (R Z5038 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2247,(R Z6414 u83 83),Z2247,Z2247⟩,(R Z3078 u64 64)⟩,⟨⟨(R u80 Z757 80),Z4595,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1593 93),(R Z5265 u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),Z6832,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),(R Z4865 u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1894 u39 39),Z5547,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2708 113),(R Z7753 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z296,(R (R Z4061 u12 12) u76 76),Z296,Z296⟩,⟨(R u24 Z1224 24),(R (R Z4969 u12 12) u76 76),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2158,(R Z6050 u83 83),Z2158,Z2158⟩,(R u113 Z2921 113)⟩,⟨⟨Z504,Z4239,Z504,Z504⟩,⟨Z1426,(R Z5068 u112 112),Z1426,Z1426⟩,⟨(R u45 Z2302 45),Z6542,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4696 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5321,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6900 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3496⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1127,(R (R Z4914 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1960,(R Z5640 u124 124),Z1960,Z1960⟩,⟨(R u126 Z2774 126),Z7835,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4079 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1321,(R (R Z4990 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2186,Z6126,Z2186,Z2186⟩,Z2992⟩,⟨⟨Z554,Z4336,Z554,Z554⟩,⟨(R u29 Z1483 29),Z5150,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),(R Z6598 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3320⟩,⟨⟨Z922,(R (R (R Z4746 u12 12) u76 76) u112 112),Z922,Z922⟩,⟨Z1763,(R Z5368 u112 112),Z1763,Z1763⟩,⟨(R u113 Z2552 113),(R Z7220 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z928,Z4756,Z928,Z928⟩,⟨(R Z1791 u39 39),Z5386,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),(R Z7289 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3860,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4920 u12 12) u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1975,(R Z5677 u124 124),Z1975,Z1975⟩,(R u126 Z2780 126)⟩,⟨⟨(R u103 Z341 103),(R (R Z4085 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1329,(R (R (R Z4997 u12 12) u76 76) u112 112),Z1329,Z1329⟩,⟨Z2197,Z6150,Z2197,Z2197⟩,Z3005⟩,⟨⟨(R Z559 u76 76),(R Z4358 u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),Z5164,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R Z6651 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z994 24),Z4798,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1834,Z5453,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z7546,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3976 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R Z4938 u12 12) u76 76),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5849,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z2822⟩,⟨⟨(R u80 Z384 80),(R (R (R Z4110 u12 12) u76 76) u124 124),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1359 u94 94),(R (R Z5017 u12 12) u76 76),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2231,(R Z6350 u83 83),Z2231,Z2231⟩,(R Z3050 u124 124)⟩,⟨⟨Z696,Z4455,Z696,Z696⟩,⟨(R u29 Z1566 29),Z5225,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),(R Z6763 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,Z4827,Z1029,Z1029⟩,⟨Z1858,Z5515,Z1858,Z1858⟩,⟨Z2670,Z7712,Z2670,Z2670⟩⟩,⟨⟨Z283,Z4036,Z283,Z283⟩,⟨(R u24 Z1213 24),(R (R Z4956 u12 12) u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2121 109),Z6002,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2868⟩,⟨⟨Z459,Z4195,Z459,Z459⟩,⟨(R Z1408 u83 83),(R (R (R Z5044 u12 12) u76 76) u124 124),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2256,(R Z6438 u83 83),Z2256,Z2256⟩,(R u126 Z3198 126)⟩,⟨⟨(R u80 Z806 80),Z4618,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1638 80),(R Z5298 u112 112),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),Z6842,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z4890,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5555,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,Z7789,Z2734,Z2734⟩⟩,⟨⟨Z308,(R (R Z4066 u12 12) u76 76),Z308,Z308⟩,⟨(R u29 Z1260 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2174,Z6075,Z2174,Z2174⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z509 u76 76),Z4266,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1444,Z5093,Z1444,Z1444⟩,⟨(R u109 Z2314 109),Z6558,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4734 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5329,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6994,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z4770,Z934,Z934⟩,⟨(R u103 Z1808 103),(R Z5408 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),Z7390,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z180,Z3866,Z180,Z180⟩,⟨Z1148,(R (R Z4924 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5701 u112 112),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z2791⟩,⟨⟨(R u103 Z345 103),(R (R Z4094 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1337,(R (R Z5002 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2209,Z6178,Z2209,Z2209⟩,Z3018⟩,⟨⟨(R Z563 u76 76),Z4378,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1502 29),(R Z5180 u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6674,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,Z4804,Z998,Z998⟩,⟨Z1846,Z5475,Z1846,Z1846⟩,⟨Z2645,(R Z7581 u83 83),Z2645,Z2645⟩⟩,⟨⟨Z247,Z3990,Z247,Z247⟩,⟨(R Z1200 u83 83),(R (R Z4942 u12 12) u76 76),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5859,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u104 Z392 104),(R (R Z4118 u12 12) u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1369,(R (R Z5023 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2238,Z6378,Z2238,Z2238⟩,Z3062⟩,⟨⟨(R Z722 u94 94),Z4527,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u93 Z1580 93),Z5231,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6799,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1036 u83 83) u88 88),(R Z4846 u124 124),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R u104 Z1862 104),(R Z5527 u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2677,Z7725,Z2677,Z2677⟩⟩,⟨⟨Z289,(R (R Z4052 u12 12) u76 76),Z289,Z289⟩,⟨(R u24 Z1217 24),(R (R (R Z4961 u12 12) u76 76) u112 112),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2144,Z6018,Z2144,Z2144⟩,(R u104 Z2874 104)⟩,⟨⟨Z478,Z4203,Z478,Z478⟩,⟨(R Z1412 u83 83),(R (R (R Z5050 u12 12) u76 76) u112 112),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6510,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),(R Z4663 u124 124),(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5307 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6855 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z4906 u12 12) u76 76),Z1095,Z1095⟩,⟨(R Z1945 u40 40),Z5576,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 Z2762 126),Z7821,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4071 u12 12) u76 76),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1287 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2178,Z6090,Z2178,Z2178⟩,Z2962⟩,⟨⟨Z524,Z4316,Z524,Z524⟩,⟨(R (R Z1464 u76 76) u124 124),Z5111,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6567 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u126 Z3292 126)⟩,⟨⟨Z901,(R (R Z4738 u12 12) u76 76),Z901,Z901⟩,⟨Z1753,Z5336,Z1753,Z1753⟩,⟨(R u49 Z2530 49),Z7029,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z959,Z4784,Z959,Z959⟩,⟨Z1820,Z5425,Z1820,Z1820⟩,⟨(R u49 Z2588 49),(R Z7495 u83 83),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3881,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1155 24),(R (R Z4928 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5757,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R Z2810 u39 39)⟩,⟨⟨Z354,(R (R Z4099 u12 12) u76 76),Z354,Z354⟩,⟨Z1347,(R (R (R Z5007 u12 12) u76 76) u112 112),Z1347,Z1347⟩,⟨Z2217,Z6210,Z2217,Z2217⟩,Z3042⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4388,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5204,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6683,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1002 24),Z4814,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 Z1850 104),Z5493,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2651,(R Z7612 u83 83),Z2651,Z2651⟩⟩,⟨⟨Z265,Z3999,Z265,Z265⟩,⟨(R u24 Z1205 24),(R (R (R Z4947 u12 12) u76 76) u112 112),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u104 Z2082 104) u112 112),Z5958,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u1 Z408 1),Z4130,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,(R (R Z5028 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2242,(R Z6398 u64 64),Z2242,Z2242⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z748 u16 16),Z4538,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5253 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6811 u83 83),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1040 u83 83) u88 88),(R Z4856 u124 124),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1871,Z5536,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z7735,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,(R (R Z4058 u12 12) u76 76),Z293,Z293⟩,⟨(R u24 Z1221 24),(R (R Z4966 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2152,Z6034,Z2152,Z2152⟩,(R u104 Z2883 104)⟩,⟨⟨Z495,Z4216,Z495,Z495⟩,⟨Z1420,Z5057,Z1420,Z1420⟩,⟨(R u45 Z2297 45),Z6533,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u112 112),Z4680,(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5314,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6873 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3491⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3816,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u24 Z1111 24),(R (R Z4910 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1950 u40 40),(R Z5581 u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2770,Z7828,Z2770,Z2770⟩⟩,⟨⟨Z329,(R (R Z4075 u12 12) u76 76),Z329,Z329⟩,⟨Z1307,(R (R (R Z4986 u12 12) u76 76) u112 112),Z1307,Z1307⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z536 u12 12),Z4333,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1472 29),Z5137,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),Z6586,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨Z907,(R (R Z4742 u12 12) u76 76),Z907,Z907⟩,⟨Z1760,(R Z5360 u124 124),Z1760,Z1760⟩,⟨(R u113 Z2549 113),(R Z7157 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z990 24),Z4789,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1827,Z5436,Z1827,Z1827⟩,⟨(R u113 Z2602 113),Z7520,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3886,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1165,(R (R Z4933 u12 12) u76 76),Z1165,Z1165⟩,⟨(R u103 Z2021 103),(R Z5804 u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2818⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R (R Z4104 u12 12) u76 76) u112 112),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1354 u94 94),(R (R Z5012 u12 12) u76 76),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2223,Z6254,Z2223,Z2223⟩,(R Z3046 u124 124)⟩,⟨⟨Z671,(R Z4410 u124 124),Z671,Z671⟩,⟨(R u29 Z1556 29),Z5216,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),Z6724,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1006 24),Z4822,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1854,(R Z5499 u112 112),Z1854,Z1854⟩,⟨Z2660,(R Z7625 u83 83),Z2660,Z2660⟩⟩,⟨⟨Z270,Z4016,Z270,Z270⟩,⟨(R u24 Z1209 24),(R (R Z4952 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2107,(R Z5978 u83 83),Z2107,Z2107⟩,(R u24 Z2847 24)⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R (R (R Z5039 u12 12) u76 76) u124 124),Z1393,Z1393⟩,⟨Z2248,(R Z6422 u83 83),Z2248,Z2248⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 Z758 80),Z4596,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1594 93),Z5278,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),Z6833,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),Z4867,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5548 u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2713 113),Z7761,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z297,(R (R Z4062 u12 12) u76 76),Z297,Z297⟩,⟨(R u24 Z1226 24),(R (R Z4970 u12 12) u76 76),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2159,Z6058,Z2159,Z2159⟩,(R u113 Z2927 113)⟩,⟨⟨Z505,(R Z4244 u124 124),Z505,Z505⟩,⟨Z1428,Z5069,Z1428,Z1428⟩,⟨(R u45 Z2303 45),Z6543,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4712 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R Z5322 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6910,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3825,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1128,(R (R Z4915 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u104 Z1962 104),Z5642,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2775 126),Z7844,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z334,(R (R Z4080 u12 12) u76 76),Z334,Z334⟩,⟨Z1322,(R (R Z4991 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2187,Z6130,Z2187,Z2187⟩,(R Z2996 u124 124)⟩,⟨⟨Z555,Z4343,Z555,Z555⟩,⟨(R u93 Z1489 93),Z5153,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z6599 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3321⟩,⟨⟨Z923,(R (R Z4747 u12 12) u76 76),Z923,Z923⟩,⟨Z1765,Z5369,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R (R Z7226 u64 64) u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33464 ok33464)
