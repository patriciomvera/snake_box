import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s31348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 1153012772662542374) (lf 57349)) (node (lf 6509797401) (lf 1080962874132160564) (lf 6509797401) (lf 6509797401)) (node (lf 1613893) (lf 524328) (lf 1613893) (lf 1613893)) (node (lf 17114603743) (lf 1130533261996294212) (lf 17114603743) (lf 17114603743))) (node (node (lf 40134925950983) (lf 3359031) (lf 1153051255569743952) (lf 40134925950983)) (node (lf 90673421238057828838834188) (lf 1144052854756982908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 7527091336166825705524) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 8707538817509052563464) (lf 16040927463) (lf 16040927463))) (node (node (lf 82814444134824463330082835) (lf 3490145) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916265447589) (lf 774704902110019612) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632900) (lf 112163608428616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735727) (lf 972854491232206860) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870385950048390) (lf 810737553593761820) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 100059853537310) (lf 516139) (lf 516139)) (node (lf 123709622509721) (lf 138004279689228) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310192311) (lf 828744800177422358) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597575) (lf 3326217) (lf 1062950674377605176) (lf 1597575)) (node (lf 29140078370853) (lf 524323) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 15033172008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589668568) (lf 16846225488) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 900803497552822404) (lf 3506497) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 25841409253391) (lf 10200793112) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 8265060178308352278580) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957033566408) (lf 9445561702846107680776) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 83418980840616371656237060) (lf 3457393) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638441930791) (lf 954848888547180572) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470204565) (lf 9298239989218691383372) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 7969732108252646506510) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48929945329673) (lf 107213926793246) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056363) (lf 963880277192015902) (lf 2056363) (lf 2056363)) (node (lf 778315) (lf 1062934734143586324) (lf 778315) (lf 778315)) (node (lf 114852675792889672121417788) (lf 8707610890496253411364) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074084997) (lf 3326231) (lf 1098986069003206724) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 1080976073842098252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 11543248940) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 138005219967094) (lf 1892547) (lf 1892547))) (node (node (lf 13758472331) (lf 3408201) (lf 13758472331) (lf 13758472331)) (node (lf 1433773) (lf 1008889885857677336) (lf 1433773) (lf 1433773)) (node (lf 16040845511) (lf 8265042165009354391606) (lf 16040845511) (lf 16040845511)) (node (lf 110016824881924623630630988) (lf 1099005861554978824) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 123155772080156) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 9372081019704308629600) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 7231862348601457147924) (lf 16577880243) (lf 16577880243))) (node (node (lf 828746454143238280) (lf 548894) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091061) (lf 1144031961552699422) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 127554355945508) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186097745982) (lf 9076680879959936892964) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4764852231) (lf 3227943) (lf 8707836089169320017990) (lf 4764852231)) (node (lf 1400875) (lf 1135030264486920288) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 8264961095818015064110) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 1153059509691744372) (lf 15638241477) (lf 15638241477))) (node (node (lf 1215997190170861578) (lf 3408215) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 31339638579237) (lf 139648178307096) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513271053890756680) (lf 1135023662652096576) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9298240007368016167084) (lf 7969732107153134878732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84022336846697872777953286) (lf 107212584501272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558553) (lf 1008900880973791262) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076770979996205891734) (lf 137997836746760) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041811574325428) (lf 1108013061615042580) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 990878240020267148) (lf 1008900885470511148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 819754091852234792) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 138001057972280) (lf 15101304989) (lf 15101304989)) (node (lf 70926889525345) (lf 1062977066414997540) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 1153049059096789030) (lf 155655)) (node (lf 1297089471254331416) (lf 900819991971561526) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 97926090784102505085681668) (lf 954873077803057192) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 138001997496390) (lf 1843297) (lf 1843297))) (node (node (lf 9740205143286557491204) (lf 3277113) (lf 9076861052532334362712) (lf 9740205143286557491204)) (node (lf 15906218155) (lf 702645109048705048) (lf 15906218155) (lf 15906218155)) (node (lf 15772246155) (lf 9371765743541136310324) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 8707601867903835865096) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3228003) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 94568469331996) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 8265105225299742343240) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718439) (lf 8707836057283482812428) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759301653) (lf 918823944650850332) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 1008906378532012062) (lf 1548467) (lf 1548467)) (node (lf 119311307448473) (lf 828747553117241358) (lf 119311307448473) (lf 119311307448473)) (node (lf 1112522164304265398) (lf 1062977065475473430) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7158066364012550996100) (lf 3260685) (lf 1099005864776204344) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 138549404860480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 1144046255204073512) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 827459) (lf 127557845606488) (lf 827459) (lf 827459))) (node (node (lf 11476770955) (lf 3195205) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 1008889885857480728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 123157382692916) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 9445615746041636225032) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626131) (lf 3277173) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 1144000075715313692) (lf 65424633159703) (lf 65424633159703)) (node (lf 9002984002601856041108) (lf 8855446078252865290324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248952559) (lf 1044926382544830478) (lf 17248952559) (lf 17248952559))) (node (node (lf 5973155865) (lf 10939269150) (lf 5973155865) (lf 5973155865)) (node (lf 4362575925) (lf 963882476215304222) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 127553751924758) (lf 1810643) (lf 1810643)) (node (lf 141304224653501) (lf 7969822192339821985828) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 9002983993249698086980) (lf 13221601413)) (node (lf 127005875298439) (lf 1135019267223158860) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120453641) (lf 9298059827641410191404) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 1130534364192292972) (lf 1925283) (lf 1925283))) (node (node (lf 11611119757) (lf 3391821) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 109961363914776) (lf 1466419) (lf 1466419)) (node (lf 122059348295822) (lf 117659958689846) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104127639725) (lf 9076861008551869251592) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230218758660702340) (lf 3506557) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 9298239962830412316700) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 139654889193596) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 1044925283435839508) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972878684850651272) (lf 98966985670696) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1135011022027194524) (lf 1144037459110920222) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6510321741) (lf 1153059504323035172) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 1044943976207532068) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 1108013064970485830) (lf 9597689991)) (node (lf 15772000427) (lf 16107044931) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 918829986595995694) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 9445363544462503018504) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222791) (lf 3178841) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286629) (lf 810733698323562524) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916691) (lf 1144031961552699456) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007367613317292) (lf 9445471633052583362572) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615582834835) (lf 89620398735384) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638497305) (lf 95661806960670) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348821) (lf 1062934733338279944) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 6789140491931134230550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080563215) (lf 11543273516) (lf 2080563215) (lf 2080563215)) (node (lf 4362575929) (lf 1008905279020367912) (lf 4362575929) (lf 4362575929)) (node (lf 16980353229) (lf 1130533261190987832) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002353) (lf 1153049058962571300) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 9445840942515679576102) (lf 1106053)) (node (lf 319523) (lf 112155286855744) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 963882476215304232) (lf 117111747322053) (lf 117111747322053)) (node (lf 8657838161) (lf 1062958374113345606) (lf 8657838161) (lf 8657838161))) (node (node (lf 9740205152083657170948) (lf 3440955) (lf 1108015266275442796) (lf 9740205152083657170948)) (node (lf 15906218149) (lf 9297861658262689251352) (lf 15906218149) (lf 15906218149)) (node (lf 42336231399437) (lf 1008905279020466228) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 1044926382142177288) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801122323) (lf 3244397) (lf 46732801122323) (lf 46732801122323)) (node (lf 6936804533563976614036) (lf 810733699129049116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 138551887888456) (lf 134704470319301) (lf 134704470319301)) (node (lf 1974385) (lf 9076861010750892507148) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 1008913529384468508) (lf 5972893719) (lf 5972893719)) (node (lf 1564851) (lf 112155286831134) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638552) (lf 1062934733740933134) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2072827) (lf 9445795897723312766998) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 9076897063737167347768) (lf 2483101701)) (node (lf 1026919682631049378) (lf 963880282359513160) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430052551) (lf 810742495222071340) (lf 14430052551) (lf 14430052551)) (node (lf 106994141370981130044981282) (lf 1130534362850115672) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932939) (lf 3342661) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040452267) (lf 9297933715856727310360) (lf 16040452267) (lf 16040452267)) (node (lf 1062970472097464516) (lf 138550545711156) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478797) (lf 127552476282888) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339658901) (lf 3228023) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957911) (lf 8265060165114212745244) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 123159664394326) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248952553) (lf 9076861011850404134926) (lf 17248952553) (lf 17248952553))) (node (node (lf 119307280507029) (lf 112161125400606) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 1135019264605519902) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 9002839860469435924516) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7231862348606289805445) (lf 3244321) (lf 1108013064836268100) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 14227767363) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 8855446056262632734764) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 1108015258960576620) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3178833) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282405043) (lf 8265096191712208519192) (lf 12282405043) (lf 12282405043)) (node (lf 1071978770662473870) (lf 131953610063926) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104396091597) (lf 6051171644292049518604) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47830433718291) (lf 3408255) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076626847213796245654) (lf 112155286634526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 698140414741495816) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461525) (lf 7305793440084505690132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286299) (lf 112163272884264) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 17046683678) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 127554490163238) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 127554355331108) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3440941) (lf 1062968266563715152) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 1135039060579942512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972888033719779464) (lf 1144009971319963694) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9003074085041038983332) (lf 7231790284410349322248) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745222791) (lf 3359067) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 1008892084880654364) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 1144037459110920256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110621361578709332567834670) (lf 7231952416195958210572) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 118209782161559) (lf 10939990040) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 819754091852234782) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 1107970729612066824) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798700558169410289718) (lf 7969732112650693017622) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 86441664369572064459407374) (lf 1008901984982138926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 918834384642424872) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 1130512371275055172) (lf 6510338135) (lf 6510338135)) (node (lf 1157564759124345056) (lf 9445831934216913190948) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 9076680890955053170744) (lf 1597573)) (node (lf 1368227) (lf 123156241842240) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 14227767336) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942040) (lf 1130538759688732742) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10268778629) (lf 3350935) (lf 9076897092324469669996) (lf 10268778629)) (node (lf 103915460010125) (lf 83567178924056) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1144013269854847028) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033582820) (lf 828737103596027912) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 46732801187861) (lf 3309935) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 819740898383806492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 8855446073854818779212) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577380161132323242064) (lf 6789140487533087719438) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1677893641) (lf 10469531676) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 131948912050206) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 137998642053140) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 7305658340891777351716) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3195157) (lf 9445624786226239815748) (lf 4630683653)) (node (lf 1368103) (lf 13423370312) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 918828887084367916) (lf 14430036103) (lf 14430036103)) (node (lf 1876163) (lf 138004683096174) (lf 1876163) (lf 1876163))) (node (node (lf 9887797121270128132100) (lf 3260743) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040583343) (lf 7379508360984463310872) (lf 16040583343) (lf 16040583343)) (node (lf 8707854107422429315212) (lf 1080963973643763766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 1044953869933281288) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505339063) (lf 8265096193911231774748) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 9298240000213807661152) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577896691) (lf 6789077440436839301140) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094446217) (lf 123158389325854) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 14227767326) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 90165322481691) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 882795692287361060) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 9445795923012080205892) (lf 2617319431)) (node (lf 31338833174537) (lf 15033720928) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101460473106039095304) (lf 138550008840236) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7852564517) (lf 1108016360619688046) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603750411) (lf 3375445) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 123155503644696) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 13690830912) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 6789140486433576091660) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836371475) (lf 3539327) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 327710) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 882790748243132424) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 891794095449096212) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1946329101) (lf 94568939257900) (lf 1946329101) (lf 1946329101)) (node (lf 8523341879) (lf 1080958476085461032) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 1071947981182058534) (lf 8389369885) (lf 8389369885)) (node (lf 70927023841345) (lf 1107975676206120996) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 135255500439632) (lf 13355901063)) (node (lf 11068316684945203691532) (lf 16913031292) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663051) (lf 123156980039726) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1044916486537379848) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155209) (lf 3318163) (lf 1155209) (lf 1155209)) (node (lf 93091568025198314593222676) (lf 85766202261532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610181) (lf 16912449600) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194347) (lf 9076626823570268815372) (lf 16175194347) (lf 16175194347))) (node (node (lf 963853893275631750) (lf 1134990677303123992) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416630936) (lf 1008905279020367902) (lf 12416630936) (lf 12416630936)) (node (lf 12691792317210304249880) (lf 1130511268005314572) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140204310421687) (lf 6789149499130388987926) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 4362330137) (lf 107214463828020) (lf 4362330137) (lf 4362330137)) (node (lf 1614019) (lf 112155286831144) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 1130522266879852612) (lf 6376054815) (lf 6376054815)) (node (lf 141304291786976) (lf 8707691956389057855526) (lf 141304291786976) (lf 141304291786976)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 1044953871946547238) (lf 90117)) (node (lf 6510092317) (lf 12080930868) (lf 6510092317) (lf 6510092317)) (node (lf 46734412161093) (lf 138546787123240) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827031) (lf 1071964473856475204) (lf 1827031) (lf 1827031))) (node (node (lf 22541666164741) (lf 3408183) (lf 1153055653616320592) (lf 22541666164741)) (node (lf 11068532865973856010252) (lf 1144052856904466556) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13758980235) (lf 8855256909476329340980) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 9445408580458776805384) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 7527046286976412385308) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762089264516544363790356) (lf 9371864833728054919240) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194287) (lf 127552744718348) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253401) (lf 89620667170844) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 900819985864507422) (lf 417835) (lf 417835)) (node (lf 119311441666201) (lf 1062934733606715404) (lf 119311441666201) (lf 119311441666201)) (node (lf 1144050111280365782) (lf 9002839852772854530070) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1204363) (lf 3178765) (lf 1107986671322398776) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 1335360) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 1135030259721961512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589652184) (lf 129752774836304) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1006739467) (lf 3522881) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 1134990677302820888) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 8265096207105371308084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 1044942874816839688) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 1008892084880932892) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 138552156323916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194349) (lf 1044925283033186318) (lf 16175194349) (lf 16175194349))) (node (node (lf 48932092846101) (lf 95668450738206) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056347) (lf 1008916274136809502) (lf 2056347) (lf 2056347)) (node (lf 680011) (lf 1071941933398343700) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 9445480653445977653284) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 1153029265336959044) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 13691543628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 1135001672419377196) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 140753058881664) (lf 1892515) (lf 1892515))) (node (node (lf 10537246853) (lf 3457353) (lf 10537246853) (lf 10537246853)) (node (lf 1974447) (lf 10201071640) (lf 1974447) (lf 1974447)) (node (lf 14966907023) (lf 109963377180726) (lf 14966907023) (lf 14966907023)) (node (lf 110016382146554406048989228) (lf 1108013060809736200) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418983) (lf 9298167905236374257692) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511405016791359471638) (lf 138554572243056) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9224480056519836713138) (lf 7305649324896429572116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972861642219094152) (lf 1597470) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 1080987063388209182) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956932425629850) (lf 138004279885860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358953199) (lf 9445615761434799013924) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617434119) (lf 3260711) (lf 9002983994349209714758) (lf 2617434119)) (node (lf 3154485291) (lf 1144037461594194016) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 100067235512366) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 1153059509825962102) (lf 15638241445) (lf 15638241445))) (node (node (lf 1215997190170861574) (lf 3424599) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 64325255864371) (lf 85764591566876) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716473473078755400) (lf 1080981565829988416) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8855504637150434525356) (lf 1044925282898968588) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517438318590189256710) (lf 89620398538776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772715033) (lf 1080958476085461022) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002144061472918) (lf 972862740790706184) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 9076861015148939018260) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873428) (lf 1008913530458210348) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 98960341893160) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 127555698122808) (lf 14832804045) (lf 14832804045)) (node (lf 70926889525313) (lf 1071984265669754916) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 9076861025044543668262) (lf 155659)) (node (lf 1297089473536049176) (lf 12214362166) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 97926681079912863791333380) (lf 13422362664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338129) (lf 1130522267014070342) (lf 6510338129) (lf 6510338129))) (node (node (lf 9740205152082650513412) (lf 3309881) (lf 9445795934007196483672) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 7379400274593406222360) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 918833285130879028) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 9445471630853560107016) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3309923) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 8264925057125391384604) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 117661166649416) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040911023) (lf 1099005861823414284) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346069) (lf 918841536836894748) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548459) (lf 12214255646) (lf 1548459) (lf 1548459)) (node (lf 123709622395033) (lf 85221681266702) (lf 123709622395033) (lf 123709622395033)) (node (lf 1144050110474928310) (lf 1099005862494502934) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1089541) (lf 3326221) (lf 1153049060304748600) (lf 1089541)) (node (lf 99517413499013) (lf 138546787147840) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 16912449576) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 827427) (lf 138004280311896) (lf 827427) (lf 827427))) (node (node (lf 11476787339) (lf 3227973) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 10200875032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 9298167918430513791028) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1044943974328483848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670547) (lf 3309941) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 7527172387765978988572) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 123159530176596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347177) (lf 1062977064938602510) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48932092846089) (lf 13086752798) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 1008918473160097822) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 138004279771158) (lf 1810635) (lf 1810635)) (node (lf 141304224522429) (lf 1044936279626022948) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 1062977068562481220) (lf 11074183301)) (node (lf 819750800901554310) (lf 1135019269370642508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 7896125292435443646508) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990851) (lf 1099008061853302892) (lf 1990851) (lf 1990851))) (node (node (lf 13758603405) (lf 3440973) (lf 13758603405) (lf 13758603405)) (node (lf 3691421747) (lf 8265060162915189489688) (lf 3691421747) (lf 3691421747)) (node (lf 130855441318030) (lf 123157516910646) (lf 130855441318030) (lf 130855441318030)) (node (lf 130307900154029) (lf 9445795890026731372552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 138548935098396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 129752774959212) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724936101522781798484) (lf 828743700665794580) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 100066497314856) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 16107044894) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 828753601303609382) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106302) (lf 8707755005684329529380) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134560903) (lf 3506473) (lf 1153049061244272710) (lf 10134560903)) (node (lf 11745452171) (lf 16107724912) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 1008901980485582894) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 1044913188002447368) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171591) (lf 3211609) (lf 1171591) (lf 1171591)) (node (lf 31339638464533) (lf 819740897712521244) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 1080987063388209216) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 7231871351402665394188) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879251) (lf 107212584779800) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953443865) (lf 918829986595848222) (lf 35737953443865) (lf 35737953443865)) (node (lf 48934106603593) (lf 1130533257969762312) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386390102) (lf 7231862349700968775702) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 4228112399) (lf 1135001675037114412) (lf 4228112399) (lf 4228112399)) (node (lf 8657575997) (lf 12080021544) (lf 8657575997) (lf 8657575997)) (node (lf 14832738461) (lf 1071957876786708536) (lf 14832738461) (lf 14832738461)) (node (lf 141304359002337) (lf 9076861023945032040484) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 882806687403638840) (lf 1138821)) (node (lf 352291) (lf 112163272884288) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 1008918473160097832) (lf 112713432342661) (lf 112713432342661)) (node (lf 106390194929471084095537232) (lf 1130533262130511942) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 10268778631) (lf 3473723) (lf 1153051262549229676) (lf 10268778631)) (node (lf 12684992653) (lf 83565568311320) (lf 12684992653) (lf 12684992653)) (node (lf 59928551710733) (lf 1080962874132135988) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190542357) (lf 3211631) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 7379508363183486566428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 139651399532616) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946257) (lf 6051198666989325418510) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301641) (lf 1080949679992627228) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 116553870213150) (lf 1564843) (lf 1564843)) (node (lf 977398781112287384) (lf 882790749048438804) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2089211) (lf 9076897045045469675542) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630585349) (lf 3260687) (lf 1044943978355015748) (lf 4630585349)) (node (lf 1026915284114751620) (lf 13422362659) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 8264952087519248678956) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 1153059507812696152) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3162439) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 7379481339386699038744) (lf 12819226791) (lf 12819226791)) (node (lf 990904631520952460) (lf 139650057355316) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792478765) (lf 1062924286098538504) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525703317) (lf 3252619) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669491) (lf 8855355975473992138780) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 139652339056726) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837160) (lf 9445795893325266255886) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101715094462601) (lf 112163272884254) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 1144026463994478622) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 828752495148040219) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 9076626836764408348708) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3277089) (lf 1153049061110054980) (lf 1105927)) (node (lf 8486322024707295297670) (lf 14362001475) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 123156845821996) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 1130538762238869612) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 3211601) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 116558433779736) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1008916274136809536) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 6051198665889813790732) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 30238650343447) (lf 3441023) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 116553870016542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 738675560167014408) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 882786896194338836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269907) (lf 123156241842216) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 1144052852273938462) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 138004279902246) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 1062939679261327396) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 1098997064119550032) (lf 11208351879)) (node (lf 1417261) (lf 1144046259834699888) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 7822338317239982850094) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455))) (node (node (lf 9597722761) (lf 3391835) (lf 9597722761) (lf 9597722761)) (node (lf 93089501971846011145191444) (lf 1080949679992324124) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 16107044928) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666995246) (lf 828739302619283468) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145171) (lf 10201096216) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717040857240) (lf 98960341893150) (lf 101717040857240) (lf 101717040857240)) (node (lf 48933972287513) (lf 1153006725885853704) (lf 48933972287513) (lf 48933972287513)) (node (lf 13798732086115580952630) (lf 1044925283570057238) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 2080612377) (lf 1144009973803499566) (lf 2080612377) (lf 2080612377)) (node (lf 581699) (lf 963870381587218472) (lf 581699) (lf 581699)) (node (lf 8523620447) (lf 107762542051396) (lf 8523620447) (lf 8523620447)) (node (lf 141304291885296) (lf 9445840941416167948324) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 891813886658396216) (lf 1138823)) (node (lf 1400995) (lf 123158389325888) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 1080981565829988392) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958095064) (lf 1153059506604736582) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13490004101) (lf 3375425) (lf 9445831973799331790956) (lf 13490004101)) (node (lf 130303739076749) (lf 900803493189894168) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 8265042163909842763828) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461640) (lf 7969822176946659196936) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 8264961085922410414108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 123158993305676) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657395039200723024) (lf 7231862345302922264590) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 3825410069) (lf 13087506460) (lf 3825410069) (lf 3825410069)) (node (lf 1466523) (lf 524318) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 972862741596012564) (lf 761931) (lf 761931)) (node (lf 70926889558125) (lf 747687703466000420) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 972885277557784644) (lf 4630814725)) (node (lf 30239724216359) (lf 954875282128011340) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503777927) (lf 954857684640202796) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 134155989114996) (lf 1876131) (lf 1876131))) (node (node (lf 9887797121271134789636) (lf 3293511) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16040452239) (lf 8264952076524132401176) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097415308) (lf 12214337590) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722466349) (lf 8707836055084459556872) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 116558702215196) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 9372026976508780085344) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1044917586854330388) (lf 16443662547) (lf 16443662547))) (node (node (lf 119307280490633) (lf 131948912074782) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 1135023662652096542) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 90170356006948) (lf 2056403) (lf 2056403)) (node (lf 70927023792239) (lf 7969876235535350530084) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 127556637032518) (lf 4764803079)) (node (lf 31338833158153) (lf 15033172035) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125765) (lf 810743594733699118) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 1130538762373087342) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879698046982) (lf 3391829) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308920467) (lf 9298167903037351002136) (lf 16308920467) (lf 16308920467)) (node (lf 1513262256791060552) (lf 1135019264605519936) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 130307497500845) (lf 7231862344203410636812) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832446984211) (lf 734172511369134104) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772813353) (lf 94562295316510) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571270) (lf 1130511267736879112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513849524) (lf 1044943975133790228) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 85837127663780156267462668) (lf 107213926957100) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 1135001672419213352) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 1130534359494672422) (lf 15101305045) (lf 15101305045)) (node (lf 70927023743073) (lf 1153011673150914596) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 140753058660432) (lf 13356032135)) (node (lf 11068532865973856059428) (lf 17046986878) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7181279307) (lf 9298167915131978907694) (lf 7181279307) (lf 7181279307)) (node (lf 7986798663) (lf 9445399573259522048008) (lf 7986798663) (lf 7986798663))) (node (node (lf 9530605704) (lf 3375457) (lf 9530605704) (lf 9530605704)) (node (lf 101716973740197) (lf 918820090991149084) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 17046683712) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735783) (lf 7969876222341210996748) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963870386017198226) (lf 107212852936732) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416614552) (lf 1080962874132037662) (lf 12416614552) (lf 12416614552)) (node (lf 123709622509781) (lf 1130512367516958732) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805995245751) (lf 7231871356900223533078) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6509813785) (lf 918833290969448500) (lf 6509813785) (lf 6509813785)) (node (lf 1630403) (lf 116553870213160) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 127556503429188) (lf 8523603999) (lf 8523603999)) (node (lf 141304157569248) (lf 9445561719338782097446) (lf 141304157569248) (lf 141304157569248)))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 1062977066549215270) (lf 155653)) (node (lf 6510092313) (lf 12080144436) (lf 6510092313) (lf 6510092313)) (node (lf 55531042086981) (lf 139646432968744) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587351) (lf 1130534361507938372) (lf 17114587351) (lf 17114587351))) (node (node (lf 40134926082057) (lf 3424567) (lf 1153049062452232280) (lf 40134926082057)) (node (lf 11611234469) (lf 702645106767003672) (lf 11611234469) (lf 11611234469)) (node (lf 1925323) (lf 100067638165556) (lf 1925323) (lf 1925323)) (node (lf 15638257863) (lf 738665111048454152) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3162467) (lf 12013707411) (lf 12013707411)) (node (lf 134702859493557) (lf 8264916049926136627228) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632852) (lf 8265096218100487585864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718443) (lf 1098955282677628940) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677910037) (lf 85766403784732) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558540946620442) (lf 918834384642424862) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622493385) (lf 1130533258238197772) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280365750) (lf 9076680872263355498518) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1335435) (lf 3195149) (lf 1062977067757174840) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 548928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 1144037459110920232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 138005219033168) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 3547567) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 83567179005976) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 116560312827956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 8707745983091911983112) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 3539313) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 1080949679992602652) (lf 65424767508519) (lf 65424767508519)) (node (lf 8117540287063797563540) (lf 139651667968076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 9002749776382260445198) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410057) (lf 107214061027358) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150015983770) (lf 13422362654) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 104576584825608356753915930) (lf 1153059503249293332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719085) (lf 7305739405685070168100) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 1044953873959813188) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 13690830915) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 7527172396562072010796) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 140754334580864) (lf 1990891) (lf 1990891))) (node (node (lf 11610988677) (lf 3490121) (lf 11610988677) (lf 11610988677)) (node (lf 1974445) (lf 1134990677303099416) (lf 1974445) (lf 1974445)) (node (lf 16040648847) (lf 7822338321638029361206) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091627) (lf 1153049057083523080) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 9371954881531346681884) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 139654083887216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 738671708118220820) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667668) (lf 138549404860446) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091053) (lf 15033171998) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1062939682415673380) (lf 1810525) (lf 1810525)) (node (lf 141304358887647) (lf 891802891542118436) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 1062977068696698950) (lf 4764917767)) (node (lf 11745468587) (lf 1144037463741677664) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 9371765740242601426990) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 1044912088490803208) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222795) (lf 3490135) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 774704900767727644) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 14362001472) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 8707601870102859120652) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84023517546404981246148614) (lf 774708756306296856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542185) (lf 11543085086) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798001593970114710) (lf 127553751810056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260759) (lf 9445831925420820168724) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 990895282651873420) (lf 1080971124496269356) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 900818886352863272) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 138004280049720) (lf 16980353237) (lf 16980353237)) (node (lf 70926889394241) (lf 1099005863434027044) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 286739) (lf 3326211) (lf 9445795906519405789222) (lf 286739)) (node (lf 1297089473536032792) (lf 109962102112320) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 97926681115941660810297348) (lf 1135017065582231592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510288977) (lf 127556637646918) (lf 6510288977) (lf 6510288977))) (node (node (lf 79791760605869319544422404) (lf 3359035) (lf 9445831962804215513176) (lf 79791760605869319544422404)) (node (lf 12684992677) (lf 8264843990133075312664) (lf 12684992677) (lf 12684992677)) (node (lf 44535388921925) (lf 954862082686713908) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 6789149491433807593480) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 95667980976156) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311307530437) (lf 123158724870216) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114718383) (lf 1108013061078171660) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910025) (lf 954848888547205148) (lf 1677910025) (lf 1677910025)) (node (lf 1548443) (lf 1135007169977434142) (lf 1548443) (lf 1548443)) (node (lf 1008925627905638600) (lf 127553751859214) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1024123) (lf 1153049058023047190) (lf 1024123) (lf 1024123)))) (node (node (node (lf 872488965) (lf 3162383) (lf 9076861034940148318264) (lf 872488965)) (node (lf 125906229502117) (lf 138551552344128) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 17046683688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942183) (lf 1062968269717995608) (lf 942183) (lf 942183))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 8264916047727113371672) (lf 11745452199) (lf 11745452199)) (node (lf 130306960629957) (lf 9371954894725486215220) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 8707754990291166740488) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 3162487) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 8265042150715703230492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 138552693194836) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175177961) (lf 1099005861957632014) (lf 16175177961) (lf 16175177961))) (node (node (lf 84122774184073) (lf 109955994902558) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 1080976068271767582) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 1062934734277804054) (lf 2056413) (lf 2056413)) (node (lf 139104664527037) (lf 8707691955289546227748) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 1071984267817238596) (lf 13221666949)) (node (lf 1035927981531652258) (lf 1080980466318344259) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852101) (lf 8265060173910305767468) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990819) (lf 1108015258624950299) (lf 1990819) (lf 1990819))) (node (node (lf 13758734477) (lf 3457357) (lf 13758734477) (lf 13758734477)) (node (lf 7717953587) (lf 112160387203096) (lf 7717953587) (lf 7717953587)) (node (lf 130856783528078) (lf 9298167919530025418806) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104396091621) (lf 9445804897225986129928) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925158) (lf 139648446742556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 698136016694919176) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 7969822183543728963604) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 237595) (lf 10939269160) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 1135039055815114782) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 1130512369261789222) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099733975230) (lf 9445624768634053771300) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 9076861042636729712710) (lf 11208302727)) (node (lf 15772016811) (lf 1135039058432458864) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 1080959575597252654) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 9445372551661757775880) (lf 16443547813) (lf 16443547813))) (node (node (lf 1433743) (lf 3277145) (lf 1433743) (lf 1433743)) (node (lf 64325255864357) (lf 85766202179612) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 15033172032) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 9076545758776975998988) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615582834823) (lf 918823944382414872) (lf 100615582834823) (lf 100615582834823)) (node (lf 11511025036863824265240) (lf 1008901980485435422) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106603545) (lf 1071941932593037320) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798732086116386390070) (lf 7305649325995941199894) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 6375596047) (lf 1135014320024813612) (lf 6375596047) (lf 6375596047)) (node (lf 8657575993) (lf 100059853537320) (lf 8657575993) (lf 8657575993)) (node (lf 16980353181) (lf 1130534360702631992) (lf 16980353181) (lf 16980353181)) (node (lf 141304358904033) (lf 9445795905419894161444) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1044942878038065208) (lf 1204357)) (node (lf 417827) (lf 116559171977280) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 1135019264605519912) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490649) (lf 1130534361642156102) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13490004103) (lf 3506491) (lf 1153055660595740788) (lf 13490004103)) (node (lf 15906349229) (lf 774702701744472088) (lf 15906349229) (lf 15906349229)) (node (lf 51132727140421) (lf 12080119860) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404873) (lf 9445480638052814864392) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46732801155093) (lf 3244399) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 8264952078723155656732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510599237781) (lf 8265096220299510841420) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084186193) (lf 6051207674188580175886) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 48929945346057) (lf 1080971123422527516) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 117653516058654) (lf 1564827) (lf 1564827)) (node (lf 1008925627905540248) (lf 891797948303196180) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056435) (lf 6789149506826970382372) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3326223) (lf 8707755023276515573828) (lf 1409392645)) (node (lf 1026919682161262724) (lf 13423108168) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512007) (lf 9297969755648862617644) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 129757942603884) (lf 1925349) (lf 1925349))) (node (node (lf 9887652997285959254020) (lf 3211591) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419407) (lf 95667712540696) (lf 11745419407) (lf 11745419407)) (node (lf 1062962225558880396) (lf 918834384642506806) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 59930564993069) (lf 1098953083654373384) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99516071190661) (lf 3309943) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091751) (lf 112160655638556) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 9372081014206750490710) (lf 65426915254295) (lf 65426915254295)) (node (lf 1990771) (lf 9076897040647423164430) (lf 1990771) (lf 1990771))) (node (node (lf 119307280507017) (lf 116553870237726) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 1008922871206674462) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 828752501791981604) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 9445561718239270469668) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 9003074065242245660740) (lf 1006706695)) (node (lf 31338833174565) (lf 1080987066810892384) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101460473106039095364) (lf 9298167914032467279916) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315693637) (lf 1153059509154873452) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 3244369) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 117657945423896) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 13422362688) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 6051207673089068548108) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47830836387863) (lf 3473791) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 123151745089566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 747682759421771784) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664330421) (lf 1044942875622146068) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269899) (lf 1335336) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 918828887084204072) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 1062940781927301158) (lf 8389369933) (lf 8389369933)) (node (lf 70927023841393) (lf 1071946878650286116) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13355835527) (lf 3506477) (lf 129757942218832) (lf 13355835527)) (node (lf 24741897609229) (lf 16912769148) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258696) (lf 8265060175009817395246) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986864231) (lf 666607517010395144) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171597) (lf 3440987) (lf 1171597) (lf 1171597)) (node (lf 93091568025198314593337380) (lf 10469228572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 1135039055815114816) (lf 48933972369477) (lf 48933972369477)) (node (lf 13503584176538450182190) (lf 1044936278015410188) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 118209782145159) (lf 13087473688) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416630964) (lf 918833285130780702) (lf 12416630964) (lf 12416630964)) (node (lf 12691760790363645214744) (lf 1153059502443986952) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 113039213249465437307715638) (lf 9002749780780306956310) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 4362330141) (lf 819754099167117364) (lf 4362330141) (lf 4362330141)) (node (lf 614467) (lf 1080963973643681832) (lf 614467) (lf 614467)) (node (lf 6510338079) (lf 138001863278660) (lf 6510338079) (lf 6510338079)) (node (lf 141304291885280) (lf 828753596270444582) (lf 141304291885280) (lf 141304291885280))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 1044943977549709368) (lf 1204359)) (node (lf 1466531) (lf 131952334995520) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 14362001448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942040) (lf 138003205521488) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187370117) (lf 3408193) (lf 9445840980998586548332) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 918817891967811608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 109963242962996) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541542600) (lf 1044936277746974728) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980840616371656237074) (lf 3375473) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1499191) (lf 100066027552796) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 9298167931624653324364) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657395039200706640) (lf 7305649321597894688782) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 5972893717) (lf 10939072542) (lf 5972893717) (lf 5972893717)) (node (lf 2056371) (lf 139646432968734) (lf 2056371) (lf 2056371)) (node (lf 761883) (lf 127553751908372) (lf 761883) (lf 761883)) (node (lf 114852675792889672658419772) (lf 7969741127546529169444) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 127556502814788) (lf 9463472261)) (node (lf 56628003282983) (lf 954875284275494988) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 1008900880973955116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 138005085749364) (lf 1925351) (lf 1925351))) (node (node (lf 10537246859) (lf 3342663) (lf 10537246859) (lf 10537246859)) (node (lf 131403384938639) (lf 98966247473176) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681671) (lf 1135007169977516086) (lf 16040681671) (lf 16040681671)) (node (lf 68726792429613) (lf 1062977064535949320) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 117658213859356) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 138553498501216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 9445408587055846572052) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007061) (lf 131954482479134) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058221) (lf 14362001438) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 90168208523300) (lf 1728667) (lf 1728667)) (node (lf 115457138711704186634747966) (lf 1044942876695887908) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 1098987168514834502) (lf 1543626759)) (node (lf 1333096278779019300) (lf 15033983072) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 128106595147973) (lf 8264952088618760306734) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1108019659154571380) (lf 15906709733) (lf 15906709733))) (node (node (lf 1215988393071165446) (lf 3424597) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8929043885775664726162) (lf 131951596797976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513271052884082760) (lf 1080980466318344256) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 139104127393965) (lf 7305649320498383061004) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836371463) (lf 878287699444989976) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772813337) (lf 918828887084204062) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191327264458147414166) (lf 891797947497889800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1103514964915290292) (lf 127553281589268) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 103914386137229) (lf 918828892922937388) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341871) (lf 95661806960680) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 1153059504457252902) (lf 15101305037) (lf 15101305037)) (node (lf 70927023743041) (lf 1044953871812329508) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 1099008059235991632) (lf 7305658333200028598407)) (node (lf 11068532857727317475340) (lf 17046683715) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5167996939) (lf 9371954891426951331886) (lf 5167996939) (lf 5167996939)) (node (lf 7986798631) (lf 6789077433839769534472) (lf 7986798631) (lf 7986798631))) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 1008892084880736284) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610133) (lf 1144052852273938496) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194343) (lf 1044942875085275148) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026202252887867526) (lf 89620666974236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 12080021534) (lf 499755) (lf 499755)) (node (lf 119311441764505) (lf 85221547048972) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204310323415) (lf 1044926383081701398) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6510092319) (lf 954862087988478004) (lf 6510092319) (lf 6510092319)) (node (lf 1663171) (lf 123151745286184) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 138004280148036) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 9445615762534310641702) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3260675) (lf 1099005863568244774) (lf 90119)) (node (lf 1297071879068287000) (lf 100066497396790) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 46734412128261) (lf 918844280247222312) (lf 46734412128261) (lf 46734412128261)) (node (lf 2089183) (lf 1153059506470518852) (lf 2089183) (lf 2089183))) (node (node (lf 9740061028098481635332) (lf 3178809) (lf 9003074076237361938520) (lf 9740061028098481635332)) (node (lf 11611234445) (lf 702645107438092312) (lf 11611234445) (lf 11611234445)) (node (lf 1663115) (lf 9297978767246163886132) (lf 1663115) (lf 1663115)) (node (lf 15638257831) (lf 1044925282630533128) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 3195235) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 8855211860285916020764) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974708232082422267924) (lf 116561655005256) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040943791) (lf 1152998479011381260) (lf 16040943791) (lf 16040943791))) (node (node (lf 13745439023113) (lf 107212853215260) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 963870381587218462) (lf 1564861) (lf 1564861)) (node (lf 123709622493337) (lf 1153059502712422412) (lf 123709622493337) (lf 123709622493337)) (node (lf 1144050111280234678) (lf 9445615753738217619478) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1335443) (lf 3244301) (lf 1071984267011932216) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 1597504) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1135039055815114792) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 140754333728848) (lf 942181) (lf 942181))) (node (node (lf 5033287691) (lf 3178821) (lf 5033287691) (lf 5033287691)) (node (lf 11142112669538808283150) (lf 918817891967893528) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114897932) (lf 8855446060660679245876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 9002893888271801679880) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 3178869) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 10469507100) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 9371909876321398472788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194345) (lf 9076536752677232869390) (lf 16175194345) (lf 16175194345))) (node (node (lf 5972893705) (lf 100066497314846) (lf 5972893705) (lf 5972893705)) (node (lf 1548349) (lf 954875276826345502) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 137998776270870) (lf 1827037) (lf 1827037)) (node (lf 141304224719037) (lf 828752496758816804) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 8707836088069808390212) (lf 11074117765)) (node (lf 100617059360903) (lf 13691805772) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852103) (lf 109962706092076) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925315) (lf 1071986464089030764) (lf 1925315) (lf 1925315))) (node (node (lf 13758472325) (lf 3375437) (lf 13758472325) (lf 13758472325)) (node (lf 16107552940) (lf 7822320290746845429784) (lf 16107552940) (lf 16107552940)) (node (lf 130856783528134) (lf 8265060179407863906358) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507057873101) (lf 9003074032256896827400) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7822230220957885309074) (lf 3473789) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505322663) (lf 131951865233436) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 9372081028500401651824) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329415253) (lf 7969732111551181389844) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 972878684850667656) (lf 138551552344094) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091037) (lf 1135030259721961502) (lf 16980091037) (lf 16980091037)) (node (lf 6510321749) (lf 1071946881670430756) (lf 6510321749) (lf 6510321749)) (node (lf 141304358887615) (lf 7969885242734605287460) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 1099005865715728454) (lf 4765048839)) (node (lf 11611234443) (lf 16107462768) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 900815587818078254) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 9076428662987640897544) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171595) (lf 3539287) (lf 1171595) (lf 1171595)) (node (lf 64324987412517) (lf 783712100156686364) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 1135024762163740736) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 9076536751577721241612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84023517546408279848181766) (lf 774702703288090648) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953542169) (lf 1135001672419213342) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 138004279656456) (lf 1777753) (lf 1777753)) (node (lf 69826975162455) (lf 6125057705276382412822) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8117414155484147122316) (lf 11544059948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139650796011694) (lf 954862082686615592) (lf 139650796011694) (lf 139650796011694)) (node (lf 14832803997) (lf 1062950677531951160) (lf 14832803997) (lf 14832803997)) (node (lf 70926084087873) (lf 1108013062688784420) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 9076897053841562697766) (lf 77978150488493595035746308)) (node (lf 303139) (lf 112161125400640) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 954875276826345512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8657838169) (lf 138004280164422) (lf 8657838169) (lf 8657838169))) (node (node (lf 9740205152083657170950) (lf 3391803) (lf 1099008067020685420) (lf 9740205152083657170950)) (node (lf 11611185293) (lf 85772107743256) (lf 11611185293) (lf 11611185293)) (node (lf 59928551710789) (lf 963869282075672628) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 747672310303211528) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 6715425576528734748700) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 131954818023496) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762366017710) (lf 1153049057351958540) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825410071) (lf 1008895937198424092) (lf 3825410071) (lf 3825410071)) (node (lf 2056381) (lf 109955995140126) (lf 2056381) (lf 2056381)) (node (lf 8265118743802991411352) (lf 138004279705614) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1040507) (lf 9076861016248450646038) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409359877) (lf 3211535) (lf 9445795916415010439224) (lf 1409359877)) (node (lf 810742502000967812) (lf 139648916504640) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736550504384708614) (lf 1144052852273938472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 843843) (lf 1071975468972752984) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 94568200896536) (lf 11745452175) (lf 11745452175)) (node (lf 130305886822541) (lf 131953475846196) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722712141) (lf 9002902895471056437256) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 86321931657349) (lf 3211639) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 109961632350236) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 139652204838996) (lf 1761367) (lf 1761367)) (node (lf 17248952557) (lf 1153049057486176270) (lf 17248952557) (lf 17248952557))) (node (node (lf 101715094462613) (lf 109955995164702) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 13690830878) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 1153059503383511062) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 8781478931584518651940) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3178785) (lf 1099005865581510724) (lf 13221798021)) (node (lf 1035923583015338118) (lf 14228414548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 8265096202707324796972) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 1108015261108060268) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049477) (lf 3490125) (lf 95118293049477) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 7896161310237346398232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130856783495310) (lf 9371954895824997842998) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507057823949) (lf 9445840926023005159432) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 4295295006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 698139315229851656) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 1044936278552281108) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 253979) (lf 109962102112296) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 16912449566) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 137999850012710) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 972867685371740196) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 127557845057616) (lf 13355786375)) (node (lf 15771984011) (lf 1135039055815114819) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874296258756) (lf 11677466670) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15369543845) (lf 6789068426640514777096) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222795) (lf 3342681) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 918820090991067164) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 1135030259721961536) (lf 16309182611) (lf 16309182611)) (node (lf 13503584177088541573222) (lf 9445480640251838119948) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 118207768879239) (lf 1008895936929988632) (lf 118207768879239) (lf 118207768879239)) (node (lf 11511056563710617518104) (lf 11677319198) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 53332287348809) (lf 1098963530357309448) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386258998) (lf 738672807629848598) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 34636696838159) (lf 95668450885678) (lf 34636696838159) (lf 34636696838159)) (node (lf 11806492703664705601592) (lf 900819985864507432) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1826911) (lf 1153059505665212472) (lf 1826911) (lf 1826911)) (node (lf 141304224686305) (lf 9445804912619148918820) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 8707746009480191049784) (lf 1335429)) (node (lf 1351843) (lf 116561319460928) (lf 1351843) (lf 1351843)) (node (lf 125907571875973) (lf 1008922871206674472) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345474265) (lf 1130537660177088582) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110511187370119) (lf 3522875) (lf 9076870070726705397868) (lf 110511187370119)) (node (lf 15906218125) (lf 819738698689265688) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162629) (lf 1135006070465888308) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461640) (lf 7231952413996934955016) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46731190509573) (lf 3285391) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 98966515908636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 116561923440716) (lf 134704738771141) (lf 134704738771141)) (node (lf 1657395039200723052) (lf 6125057700878335901710) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 48932092846103) (lf 10940022812) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056383) (lf 123151745286174) (lf 2056383) (lf 2056383)) (node (lf 1008925627771322520) (lf 85222083919892) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 2056427) (lf 7231871364596804927524) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3424531) (lf 9002902928456405270596) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 13422362691) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 819749694476828716) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 138004548878444) (lf 1990885) (lf 1990885))) (node (node (lf 9887797112474035109892) (lf 3227975) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16040452263) (lf 6715425574329711493144) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472097464460) (lf 1008906378532094006) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 1152996279988125704) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108257235077) (lf 3342711) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091735) (lf 9298077833243826683932) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 131956428636256) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913395) (lf 6051207677487115059220) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007063) (lf 123156241842206) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094009373) (lf 1080980466318344222) (lf 4094009373) (lf 4094009373)) (node (lf 1826971) (lf 828752499644497956) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 7305793448880598712356) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 9076861041537218084932) (lf 1543577607)) (node (lf 22542605918217) (lf 1080987068958376032) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460469257547055112) (lf 131952938975276) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7852564549) (lf 1099009161364930670) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3342673) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 8855446045267516456984) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 1008918473160097856) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 6125057699778824273932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447000599) (lf 3506559) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 131948911853598) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 828747552714588168) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980628) (lf 9445615752638705991700) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1286173) (lf 548904) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 1008900880973791272) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1130533259983028262) (lf 6241755165) (lf 6241755165)) (node (lf 70927023841377) (lf 1098968476817162276) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 134155988795472) (lf 11208417415)) (node (lf 59926403915789) (lf 16912449603) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296242312) (lf 8855446057362144362542) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449927751) (lf 7969660047360073564168) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171593) (lf 3490139) (lf 1171593) (lf 1171593)) (node (lf 93091568025198314593337364) (lf 1134992876326076444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 1144046255204073536) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735787) (lf 8707691942095406694412) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 819738705199775878) (lf 1134996726496591896) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717040857240) (lf 954862082686615582) (lf 101717040857240) (lf 101717040857240)) (node (lf 12691792317210438467608) (lf 882790748511567884) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204310421719) (lf 9076536757075279380502) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6509813789) (lf 98966985769012) (lf 6509813789) (lf 6509813789)) (node (lf 680003) (lf 12214255656) (lf 680003) (lf 680003)) (node (lf 8523604055) (lf 972885279906660420) (lf 8523604055) (lf 8523604055)) (node (lf 1157564759124345056) (lf 1044936279760240678) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 127555697508408) (lf 1335431)) (node (lf 1351717) (lf 131954482479168) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1080987063388209192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140752589668572) (lf 15570526288) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13490135177) (lf 3473729) (lf 9076897093423981297774) (lf 13490135177)) (node (lf 1433647) (lf 1008889885857398808) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 7822338320538517733428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957033582792) (lf 8707691939896383438856) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 83418980840614172431630340) (lf 3408241) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 918820090991345692) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 131955086458956) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 738668409583337486) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759285257) (lf 94568939094046) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 918844280247222302) (lf 1400987) (lf 1400987)) (node (lf 778323) (lf 138004279754772) (lf 778323) (lf 778323)) (node (lf 114852675792889672658288700) (lf 1044926384021225508) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 1062957271447371844) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 1008918477656555596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 1080958476085624876) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 135255500742774) (lf 1990887) (lf 1990887))) (node (node (lf 11610988683) (lf 3375433) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 100065759117336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13624729743) (lf 1144014369366474806) (lf 13624729743) (lf 13624729743)) (node (lf 68726792233005) (lf 1071984263790706696) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 8855446047466539712540) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 139653010145376) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 6125057704176870785044) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007049) (lf 1335326) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058205) (lf 1135024762163740702) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 137999715794980) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186634616894) (lf 9002893903664964468772) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 1044953874094030918) (lf 2617368583)) (node (lf 1333096278779002888) (lf 1135030262339436640) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 110514274869385) (lf 819750793988456494) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1153055653616320539) (lf 16443580645) (lf 16443580645))) (node (node (lf 1215997189164187654) (lf 3359063) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1482805) (lf 138548666662936) (lf 1482805) (lf 1482805)) (node (lf 1513271053890756684) (lf 14227767360) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 9298240007368016167116) (lf 738667310071709708) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47832447049751) (lf 89620398456856) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558569) (lf 954857684640038942) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571222) (lf 1130512367248523272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298262528114529304756) (lf 1071984264596013076) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 846763051944411276) (lf 918841537910636588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341855) (lf 1008901980485435432) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 1130512370469748792) (lf 16980386013) (lf 16980386013)) (node (lf 70927023611969) (lf 9002983975657512042532) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1122313) (lf 3424565) (lf 1108015258624950352) (lf 1122313)) (node (lf 11068532865973856059404) (lf 17047249022) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679563) (lf 819754092523339828) (lf 1679563) (lf 1679563)) (node (lf 6912794663) (lf 1044917586049024008) (lf 6912794663) (lf 6912794663))) (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 10469310492) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 8265060189303468556360) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114734831) (lf 9445615748240659480588) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870386017198214) (lf 774708756574732316) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516147) (lf 1135006070465789982) (lf 516147) (lf 516147)) (node (lf 123709622509769) (lf 127553751842828) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323383) (lf 8707610882799672016918) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 4362313753) (lf 1008905283517022260) (lf 4362313753) (lf 4362313753)) (node (lf 1728707) (lf 131948912050216) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 1062957274601717828) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 127554489548838) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p31348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8647e78fc500b63e9c0d5808f1042226445e91e31fb247947b791e7869209428f2cfc51f9e0fcc2998428a3c70fcc33d85310859478615b9110a3bf0c741bc51dd8022008433585170845476e14982870749450e122914310cd476628d830b029143268648244a3af23e44324163830606fc0dc8fcf1e8a14cc07f8162a2eb1a243e191750c8a1c3a8b6c0771f3601e47e2867f00d63a142258053034e45b28eac33f1fb1474e0d3808ea3a319143ab51cf87e2195c27c840ca287226445e91648ac70fec22f91428ac315842d88562a39b1ce4335864ea397002c06e51c98cd6145c8a250b187f242c28e3c031005a3b7a0b1c3f3085a058c18d88b8a38b19ec29d842ca38723e440f51c1836a46fe03580a086a71a3c037843c86a30d441c88352a37b01740f48162a377139c29451b98cbe1a728dbc861236b24cc41851b38c9618fc8d8c54f087946be008817890c7084407f81890646090c0b288630637245c41f431786360e2418b51ad8c0610c42ad51ab8bb617f430d50db80f6436a8d4c1330bce149a8d3c5ff0c3d4696318876b120e24f449750e98c0e1bfc3e44c3587ca43a2618cc2f192e0ee46184c2f875e0ea41d58c3482ff05fc3f287df185d05fe61187d9184905ee0bf801d02f5468e1b2919ea343085c023822ea33f2af41b58c94a33b11fc26447618e922cea3adc5db0b0a186a374c7610c6e1d6a372c6e90c6a1b928cdc5df0fde187a8ccc27f232f251c439c92310e5465633782368a27144c2e151938e721d628c8c7390cd61d628c7c623224d463619c83330749462e1f0834aa313040c0bc51818c66255631a870e85570aac3c7895490df46044375187820605228c2c6030b85460e3c987910fe91e2e39c875c8f0f1e1c31f878aa303250c4a8517f8bba449a8bec5a70b56131a311c3f90bb6177421246218c46169c310517b8bc2449a8bcc959112f0e144528896a2ef0cb44a98885927222128bac6890f861e128b9c3f90cd610942f38521214907960e881e4a2e3086c1338028a2df1f0c3fc516da2ca452c047514d80b645328b5c325048545a600f864ea2cf19fc8b2c3f30855458e15c87c70e1d45860dc837a844b00c4112515f87e6019c216515d90b224a648b8928a2b70b441d2515986320dea405c865101622ec217515784220634194808722ab090c2a4c905102d042e085854909e1454e2ff84c8844b083c224825700b2089442bc08b10ae454649e8818a29f44cc468514d87e610ac045914b9166452649d8816a28f251446ec93911b945161fc84692287010c21151418c9e1e5439f85c2a27f119c34b513d809a108a86bc6810d3108a610790d7045144ee2c287faa2730f3c1f75137875e1e7289ac3f1081544ce49d88b2a26316bc2e084b2a25f0c945f7512d841e08923cec78d0f393ce60cc818d034a3ce2895c06900de132239dc7950e752b460ce84fb15a144a614483a4a24f17fc30d473b8e76170a443c36d10ba24ec44347558eaa1eca892c103028910462f184110965166e3c986050f021f32253c3b90d7e1e82251c4a30b36129a891c5c70ae2184a856c5d50d6e42b2890d12119e233ac3ea8ceea243448469d87d91a7144863ee87e31a811ed62f487b4829b1e443d987b50e7219943274147828e00540a64803809a107a400c00f1006200288fc3e50fa14476330841ca233086488c511b887a05c456451198676094288bc3e30f95445628d8590a227153421e45118a2214742e1511184321a1c127510f8cbe1a62886c2d90749442e2f184b6a2130b441a651078f762b82882c10302f91f463c987d09113245c444510387f2085c0278028a203139c2e1411f8bc6170a004c0090002047a87fc80b125543f6337804f0841434e47c88ae823f047c8698574a1f724f442b50f98e721e22082c105074943de0ea80ac85670acc15683a491db245c47650f585de3292879c5dd21e311fc25950ef80460602876c69104a104f60818176826f0f0c0f1412b827a04ac0144127824e04dc01441e38bce078a875c70d099943a63c986070e1a1f3a129c2190d26094a873c8ab104f24cc41350e5922e20ea488c9331221438e2ee84b2a1a7434c41c50e18bbe0f0486fc7910f69437649e88a8a1b71a4c12850d9922224cc45548df929e237a472c94310dd238e48188e4901f203c471492183a2248286bc8af11f2216a86ac8a921a724f447548478bd6211a490c5ed12411f2e3c987ca92430f1c0f2471992421c62350c87f1272251234fc69f0c661a824a6c91f0e3924864a6894f123920464088920a17b0edc85e50d1a15224fa867c355219b0e6415f50cb843608741d250c990ba24ec45350c78f220f1436e87b6a16b1e3485a50c5a1760fba861c3af0756312243ec94310f943061fe83ff0b8515062728540a15742ac38e50bf8d7209fa85ec5d90d721e82132c2d104ca0ef41d250bb9282227285cc3bf0262429285bc1e503c20efc0a450b58bb21e7a859c139039142c63358422920b24ec42e48a392b20fbc40ac81511451ffe3ff89050c6125563e0895510f3248c43c4877929e21da857c4e70a4d42b638c87a12157247c4a0c9431281212e4a7884aa153253c4a650a7929a253c44d484783a2034c1e181e49027204c42341e383a204cc0f150a583a2078a851c6ab073e170a850c485098d) (ReplayFast.packedGroup 6 0x241c40b863101121cdc019802f1fae3ee47a2852106161d7235ac05b0c5b47ec8f743039fa60c0c7e781a722d63e6c33f805b0d6a3f648f18531117622cc47c893b123224d440b808900663ee433086990e221cc43938fdb1faa1a943dd862d04761bc235ad16b1f3619fc358821100b60fcc35a8089005e3d14882842d116a22ec49e88f9120e246439a878518ae00cc34c86611f71315e3dc87110e4e3f5435286ee8d6b0fcc40c8821127a226448388bd0e6a47cc21646b1834e0c7402d86af1ede0cfc7ec91e3116624ec40b8089006600bc7dc8f450cc206bc34c87310e4e3f6c7ea9117220d1abe02d83f30a6610b445988b91276245c40b883f23a50c0e908818306f248440c191fb22d63e6c02d9215243218e431d86350cc2197c7dc921d1fb23f5c39b8f9b0cfe08441f98fd30816103424e84ff1dbe3d1418186312436241a181cfd31b7e36ec35286af0d6a1ac47ea87270606350c62b83c50f610c0e022916306f60b441818355074a040c0548028a43345ac7cd805b24324876454921b927a485a90ccfd30d321c9c7ea86a522d63e6c90892151fb21a742338fb923f619fc108805b07e610342799217127a241c318873723ca3f5c18581991e89485e45a9166a42b0cfc909c18d1edd48468fd916b1f36016c8f7d1eb01111cd631b87350d3218c439391eea2d7016c1f982190d0e44641288f6f063a0cf47ec91c50a7622cc45c893b122e205c41f916b1f9e06548e9c089000a05928b5c05b23f60634044442b9f8a016c1f982591f360864343824f23c20ad414f8fd51e3e19dc21588b3116e24ec49988171062037c00181a501110d167e883452422474a048c21100b2023e33e916a8003023c0008090a4231cb4342920f8cba1a62906c45d0d2d482e19e8250a40f0fc4019840ca40343a47ea8fdb0f76344a8e9c3451fa248047cd8fc50cfe016c1f9865d24163e9c2ab802b006600bc8e391fb1f723d147e791f107f212bc21284f3240e44148e9842ca20b14bc2998f6f035e4412903c05b063a0cfc29c8f6f10ce14cc0ca8899240d482e7e2867f00b60fcc8aa8f6f0aae00bc8fd8f451f9e040c0d5808f1042207c44c88f9117a219421685390a5e0c740c052019fa20d148ffc68723f319748f3c72d0d31461e1fc91e68aaf19fc8a6448fa3a21b7a1b7c78906923dba1a2cfd11fa6123c8fc8fcf068a3e6c02c836f1f4e155c40c893d115247fc605845d1f720fc4019840d0816473c27d911b09e612747eb8f451fb23b7c1858329008a3dbc0d79186a2370fc488d45578d0a0fec6df8dbb011e022c0ca81a1005600cc8e38f6f1e8a3ee422e86610846108421e84e70a3e12ac2ab85c2a3ff01641088819103e24f447c88a910ca090c317867d0cf23f647ea876f08ba3ee488dc033081a473c27d878b1fae0c2c7a2476f8e4e1a7a1b7c76f23f23f3c02c81ab011e206449e88a9103e23e4432888b06de3dbc88d83251fb21564900511b83560164108824314160db4661867d05be11747ec878b1f710dbe8fc8fcf00b206ac0478819127a22a440f88f9102e24ec41e888b10422264477832306dd1dbe8fc8fcf00b206ac0478819127a22a440f88f910ca222c1088685063a1dbc121836d1ede18bc33e82df1fb2446c3c591fea41315647b74345a3f23f3c3428219068a3e9c88c8f6f04a2015c0ca831d067a023c7ec8821102e14d444c893b11de20f40b3857703fa30021a2c3451fa5481e4778574868b08641a290daa40b09b41d252018d0a0fec21e878908ba1ce47dc92031fad0d168fc8fcf0356086434283fb063a1dbc7b78341068a48047dc845d223548060d58033240202448a8d1511151446e1fd911aa40306ac6df8dbb07e200cc206840b09f60244279849d1e8a207c76f810311f20114445802906da02a416f83a50ee707740a5476f863a47e47e781ab00ae023c40c8821103e205c49e889911f224ec45488ef111620f41b7c36f06da0b7c900462d8ee618b43b752038066473a900c0571f9e06ac1ab807f24023ee41f8878b1fb214d42bb81fd02cd48060a7845d038e2b223c5c033081a473c2798fd70cbe1e2a8ffc45d1f7147e62308c0aa3cb1cd439b8fd70cbe1d72247cfd31fa23f1424791e4a3ef47ec8a651e7809a47e26dec7310d3114e6108867f048514de3439118891f016c8fd808b1042226445e83f323ee3e6c2478fd9238a3dbc29b868722323e9c02d91fb0116207c47c888b034a14e26dcc4f30a3210347dc4539863a0dbc6058aab0b1630840fe8b588a6f47dc8ff8f9a891f47dc7cd848f0cee47847ea448f80b647ec045881f11f2222c410889923ee3e6c8f38f6f117a47fc19e8fa703260c741b78819127a22a42b383f31b7a36e421685390a6e302c55584670b12162c7dc8c191842102c2e3848f0b4a23cc4a188fd07da184a8ffc68723fb086412851e78d0e08648f351f780b647dc8fdc02b006600bc7a28fb90a320fe433091f988ce108a8aac21103260c8c8aa808ea3ef47ac04551f587e6084433f8243085a0c748f9c52f0f1147967e28fcf23ca3e6c02d81a723d947c67e28fcf00b63f648f191d3916624ec40b91d299a73f6c7e786210c1e0fb466951ef8d4a3f528f6c08f23d720848f4c899117a459a8f2cfcf1f8a086434391e5223209447b7833d0a66158460e51e58d0e)) (q (ReplayFast.packedGroup 6 0x245c0f4883f02cd485e9088fb9006e1a1c1f9869d0cba3f4c24e840b114e24ec4598626a42b22a449e8067242d484e04f8aaaa4231a1c8e9c46b23a5483649d883c88571a14328842aa20b22ec8828770a3eb146428d91f51f71246648c829f0de547ae8f5808ca41311fc266408f8422023a8ebc325064648247ec51b1832606ac7b791291f9d469635286c294671a142308a330d3e1cd63938fd486670ccc19c91da8de3084438887271faa19e415286a50e6a0914378831d0f721e1289dc6990d3e19842384a33a3ca3ee41f883fb08c218a48dc843d0d3a1a7c7ec8fd70a5e197439886750e6e3f4c7ed86a50f7628cc8d251298d0a0fec23091b0a2273c7c883c2b5222143fe3208643005124d634391e68f17475c45d462f83560164108868304860db4317867905be3f543c587271f7224b6330920c8eeb154c2e146b189fe3f5a314c3fb0d0611848894627a3c23f541a2c67722c9020e7e880830ca20d14342842ba3ca1a647dc872d0caa3f4a1a2c6291fb20d142158f9b04b23e9c02c86510c4a01fc7e286b123f21cb431f86410c8618f4340869f0c4e43fa315c60f0aed189e7ea82591f4e1ac4396869f1fb20164328862708ce3ee432b8fd7125a3f6c3dd862b22763f547ec8fdb0f761dd4894462b8c56189c312831d0eea3dbc1988337228636fc6dd829f054a3c7c49a83a5052a0b1a49ac289015609c2358cfd900b2194431386251b7e3f4c32986551fae3ee4358863f0ed63f3c8f18531117622cc47c893b126a205c3b88fd900b20c7419491071ede02240178f45061606bc1bb516b8bbe449a3b5c3f908ce145c34f875d223a1d5c39883c10f691ac634c869d0e621c9c2338fdb1faa3f3c3dd91e30a6222ec882876a8c530d142158f9b04b23e9c02c86510c521894341892b0d3a3f4c32986551fae3ee4233845d1f9e3f1435890f90a5e10b41ba837911660c2c0c1893b1e8a205c017808888570d1432882190d0e094434e831d24223f642158fa722323dbc8b58fb90caa47e47e9516b88ce11747e786b51f8910ae343916b1f9e118421552118d0e08641a2825112560cf47e98fa70caa10ac8fbd1e51f7147d632b8fd6a3e3016c8f1436f8e7a0e921a2c36f0d0a0d121a3c343068e0e921b7c6251f8a0d1434191f723e10d161a2865123cd0d167e986551f7247947e986551f720fe43298fd70ca236ec7e283450c7e1a0c8f884670a2e461c211911d0eae1d747a280490bd20f0476f81e703b22cba1a2c05b1fa619547dc86531fae19443148625068a3f3c89f8821113222f48f18fd90e720dba89fc1a700010dbe31486251042207c44c88f9117a219421691f50a5e14cc1b78f9a868b016c1fc91fb08ce44fc28b808b084644744108049113222f4216852f0b1a177425b85b30e62187a041cfd101060d128a8c19500ae454235ac1950cf61aba041c0830cba1ad434291e6a3e7226449b46b5810624ac7ec865d00fe3f1402d867b23f2190431e86871f3609647d3872d0d3e1ad487fcfcf08e2478c45d88b311f224ec432881721fe0dd41bc8183011200ac01791c71e8a12bc09c8424a1ff3f3c108831d048a0a7c1638297238e47ca35ac2591f4e43fc35a513b865244a67b781b706f11ad688386b4a1ff1cb434f84671f7247ec1088fd90cf6016c1f9865d1b7e36ec18e86b521fe0a7c1f0824510be219c49e8899115222f420591c509163dbc3718331052a44a23d6c6df0dc61eb489447758cf60fcc8e2853b11761dd4882c8f9126943fe0c18dbf1b760b1c1bd829505120b441d28337242524b63d2913b0ead24ae32e868323cd1db601984f9239e1d2c181d0ff115d077649d892c8107020c3428fd306063f3c8f28fb9006644147ec81dd1f36016412c8fa70eda484434c865f1fae1cdc27c91cf115e22a447c893d125620643a6808905be060c1bb521184b23e9c7ec867d00b200cc1f88fd30e221cc43938fdb1faa441c3dd86a501122064410893d113222a448d840b0de212741528edf01ea3c7a3b6cfd90cfa08441f88fcf063a480434c86350cbe3f5c39b91cf115e23e44858865126a18c4122876d0d4a0a7c3dc870f1fa948067ec8fcf0e621c9c7ed91171faa1eec310860f1a7d07760418303220a3f648f28fb91f9e1a141fd8fd304320944127916b063a0f847d39119065e3dbc29a81dca20b47947dc80331f9e44147cd805904b23e9c88d88a9127a20648f9c1a701114416342821904a2441412751e58d0a11748e9c6610d3907760ca80571b7e36ec1f880330112206440b893d127622a441e91cf081610340b28fd7093a13cc27d80fd1dbe3d14022830b0052052c05481dd074945ae10c824f03560ad478f805522d6315a882cfcf067a0d247d38f6f0356015c882916b8cc2197c7dc8fd722a300cc8e79151011144163428c5785861a62181c0830d0a0fec6df8461087a1a7c2a68fd90e621c9c90040839f8a016c7e9842b1f4e45ac7cd83030c7e18cc34086831faa1a9462b8083220e44140d38fcea20f060c1bc51059fa61a047ea86a50d063f6431986410c7e19fc10883f3063a459c45a88bb127a23e448388a910ca18c412282a51e3e0c147dc840b093a03d476f43058e6e3f5c6df84670a2e1a7c8f28757223a1cc418287b498af3f6433f821100b60fcc35a8fcf23c622d4459893d1276) (ReplayFast.packedGroup 6 0x2244108899117a23bc8f18345085a3f647ea8cd30f0e3f5c3e184fd1fb6183c2bc462d9f8a102c7cd8e8500a63dbc03e862d0d6918ae7e7868322761cc43158fda8d6b3a147e2867f07e63f3c299842d116624ec40b8183011203d48e3462d830618b2358c6610cbe1ac47dc440b9d0a081c029801f00ee102c03b8f6f107a3f3c1038fc50d6a0de248cc97506891ad618e833d0d6a3f6241ec0771ede063410391fb00ee3dbc7e2805307e602244108899117a47147ec833d06f1102e7b786871d0a3f14205913b1ede3a142058fcf0306246241cd0c90111102e0c1868723f6022441090c9113214bc29d88bd1fb20d1419e8fd50f121e1c12686370e021a62103c20700da025463342079f4e3f140298e85107a081c7e788391f3609642058f6f22da3f3a205c533081520e67e28e85107a081c7e780771ede14cc03986871f4e06ac89d872715aa180c26742079f4e014c10380771f3647ec0d2825923d5081e8fd8fa700a63dbc41c82071f3520e60c99104840f3e9c7b7819323f60fcc0298011003a01cc78f81e901122064410881b107224f444c8933115222f44288db9238a0d140a28fd91faa075c103820907da18247ed872722dd444e32e86a70e3e1b8a6dcd1f51b7120e634383f300a62064410893d113222a445e91c51fb220e42338fb9219214bc88984f3081a44663129164a193208444c88bd08530fcc21448398d0e46e441c483d9f8a014c41e80771f363e9c7428259030647b2205c3f3081520f67e2883d038d246638890f50a661a1c1f991e70e4e3f4c7ea86770d4a1abc216831d1176093447c8918907b014c7d38e851ede43247cd80731e3e1a1c0c1801f23f6022440b893b105a20f40f4911900e63c7c029831d22a3472c0b05119849a0a7c07151139e8a444c7eb865709fe1032889c65f0e721d743ab878905a20f04188440b84b2102a882c259011a152456350f58cc2197c7dc91511fad432612c867f22a9102e33f840b158f0c8c29c4575916624ec474857495673f3c7dc8f4509f63e9c7eb83170a5243d208dc1e9177902b60338ab30a71020e0418e851fa2046c0564a8b8432436a519d1b701bd24d604787370ee247cc433411b8d0a119408d91291f9e24d47d391b9036647947eb80a11f7213e401f85291a0d24d634283fb08ca10f408d85591fb244a47e78a3723ca1a747dc865f1fae13e439b8d07126a46ec41dc1ad0141046e34283fb08ca10f42978f6f158e46e48f2869d1f72194408d80a1007e00f47a28a331f9e062c545411b9f720fc47eb8183037e06e47e78f4509f203fc01c840d114e22b449d8917107a20ec8de811b1e3e03cc76f4ac788ca319c34284650432093c296c2c30d3d14a629485a90a592ace8f48866926b00ac021803f1f723d1432b82ef09fe1034181874c90733d147d38fd7062e0bbc55c40ad9f8a020c7428fd1015a20e45638f6f0a6e3e6c559846d08d63f3c7dc867f00ce060c1f9819d1e8a040c49a842d116a24f445480f91dbe00dc8e791051fad2ace5638f6f0a6e3e6c39ac69f0cfe2acc39a4ac7958e11b40c88fce958f060c050803f030a3d1249ac52f0a6247540be48399fa2020c7428fc5015a24d42358fb908da3f3c07c8edf006e20e429b8f9b0cfe03dc5598fd50d021c9c34c865f1fae2b1c8e748399fa2020c7428fc5015a24d42358fb901f23b7c01b809f08da3f3c1f98f6f00ca14cc864867f085a22d449e88a91072473c7eb811b1e8a4416185837a823700dc07f84fb03b2046a864cfc51f9e3dbc2998fd11f3608643438251067a158456a4cd38a5e14c47ec868321f12b1e78f8061243924d649a8f6f03660284021803f007a2b1a49ac9351f3619fc0338cd31dbe43240508043007e2b1e7dc8a8b9e8a3b7c6dd910503b23f3c54584fb03c2179c56351059e8a3b7c6dd81d9151607842f385e10b2d43261f981bf037202647e78f450a6603fc01a81d9085a22d449e8839023613cc27e84fb1fae3ee432f842387f2108a669c03d01e6028478f816383d2058a49ac3f304321a1c88c825123723dbc18e833d1fae01947ec87370cf614ec88291c4815b3e9c05689350306028401f819b1e8924d623681a91f9d102e3c5842c815b3f1405686250ca2102c2358fb90caa3f4c49a8f9b0e5a435c7ea8ab380ce03e407b8edf1e3e028c152916512eb037c313d1b5116d102e34e868718cd02b67d380f9081602b47b740e58bce0782056cfc50c4e03947cd846b1f7211b47e78edf1b76027c07b8f1f12e2484c4ba86810d063f547ec82a5064a14c455a80ad157d25d67e2867f00ce084401b8975053e0b0c34c8ac30cbe3f5c8e7835f219125d678f8ab5054a3f5439386990c6a19743878fd30c0e12748ce8acc82e71a0c34c40e588da3f3c7e28dbb04321a1c128824f06923f6429880ad813e026c56a897502e600a4072826b015a16e42d9855a8c4f1a7c3138f9b0e4e1cc47ea80f705863c7c66982a5036a2aca313cedf242e0184889440b81f23b7c7d38fc507e6053c03286271f3619fc1918c6708da11ac7e78fb90a6600dc21688b5127a22a420591cf093a3f5c7e9865f0e5a1a6434183510ac23322633c69f1f363e9c07b82c30e4e1cc478f8fd51fb60a941f68c668c4f3f1403280f91dbe08643438251063a485c2368fcf0a66189c88388b91e3e))) (q (q (ReplayFast.packedGroup 6 0x93c14f83fb087a14bc34f869d0e221c0c32e8fd51fa619d435286f3122a24cc4988770801b0034215400b8016037a006c1891f4e3f44330865d1fa63ee41828083087e1a141fd806f087a180c0068f9b0d3e1c9c07c80f705861cc47ea8edf1e3e13347ed849d054a11fc1f68c6888570c147e886850e6a020a0c4c00d1f363e9c742825900b20c147e8818900f201d47b7842b0cc23ee4019851d1fb219f48ab451d81063f443308fb908a23f3c32e8fd30cbe3f5c31b8fa71ede00347cd83231e3e096402c83050d0a36fc2a687890f061ee41f1834b071214747ea87c31fb61ec43cd81e9179d14761088679054a1a94121885d0de910ae7d38e85060a062403c8f6f001a3e6c19180751e3e096402c82111fa21a14041843f0d2e1c44393872d1faa3f4c33c82a50d4a222c1214189801a3e6c7d38e8504b201641088fd1060a1a141fd8083087e10f429791d703123f5c2158fd90c5215647e78f6f08a23ee4330840b0e221c9c398872d1faa3f6c7e986790d4a1e6c329824310c6217c7a2893d009a243c210848b0d8110ae12c80590cfa24d20c4c305010610fc7e8868507f610f43018fa7001a3e6c8eb852f1d0a096402c82111b7e36ec32f86970e221c9c398872d1faa3f6c7e986790d4a090c433889912361bcc37782a50f763c7c7ec84bf0c5215642a98fcf1ede170c22888631f723d1428e913c801b0c14041843f1fa21a141fd807b087a180c10c800d24223ee434f869d049e197c3818fd703123f3c27c8ab3007e02840d680ed1ede3c7c26681e90b7216ac2918bb883133f44041843f060a1a1434e865f1fae0fec21e8fa7225222bc7b78f45062e0bbc0c484ff157a15f4652400d9d0a00347e783051fa2020c22891f6801b3f44182807b1f4e46c43428083087e0fec21e852f0c5244a47ec8f6f064e015c21591e123ca1a7c8dc8fd51f721cb47eb83f11fa61cdc33a86a50ee224bc49b893d1132241c4208631001a059219cc7270d350c1619c80531f8a0fcc7e883051d0a01ac03680691ede3e6c78f82110cfe207c34086831faa3f64152853b0652202a40fc0831fa20c1474288ef1f8a474c7dc84431f9e06fc8ef881e92270ca47ec48ef86720c14742806d1f3601ac7b78fa70646207e7e28339060a3a140368f9b0cfe08440348f1f00a6020c21f8fd10d3e1c44393872d1faa3f4c15286a511160912182c33900a63f14041843f1fa2112c2228fcf1f7247741038fd71e8a207c34386831f363f6447783051f4d23be0cf82ef0a59202e4058244899f4784265c4cb0b66133a443c65709fe1d32296c259064a221c04743399f8a0fcc041843f1fa20ce44778fcf0896110c2968e851f723e6c02191d300ce19fc0508683030606cc0dc8fd91ede3d1429880ff0652059441f8917117210ba477c083087e3f4434f87270e5a3f547e983051f72111474281bf115e028407b80f905863d140158f1f1dbe444403080a303b212747cd80b7054a208c446c0df0ed724ec41643059fa2020c21f869f0e4e3f543968fd30d4a19dc3988fdb0e220fcc6df83f90cc21a7431f86870d061dac7cd8fd91fae08443dd83050ca61bc631889090dde24cc48a43399f8a020c21f8fd11f4e0ce47cd86f11f9e112c2218e851f721a7c8e987270d0603dc1618fd51fb2480478f8325054a318a378c339010610fc7e886f11d0a1a7c3988727111922be0dd88a9807e0282446cfd51fb63e6c7d380f705863c7c15283ed18dd1bc67e280831fa211147dc82070de1222e379885d90ce226448d42078cc2081a378cfc506723e6c7e88fa704b247ec0338f45033e207c3418fd90de2023a40fcfc51fa2020c2228fb90cc21cd621f869c8de3217449d8817010d18be3f686010c3d038e0f480e28c5b002c0b0462b81da093a296c0831fa2112c2218e8524223ee219ccfd1010610fc2969110840f14648c34163929e22341c240839fa2020c0b1820700ea3c7c0378e8500f23dbc03d8f9b0d0a014c19c8fcf23ca3ee431584370c5a3f64194853521ea1a6439887271fb63f543dd8cc9222e34ca316c3f10c5a1cb47e98655223622bc454893d11f2217c489890b0de118b687a86988c5736fc34e869f237219743988fd71fa63f6c3cd84f91a22341c2f287ae86731a146df84610d3e1a7439887270c6e3f6c7ea83311fb20ca43dd8cc3222e344a198c54d0f121e0c30383390f9d081e03c806f00f63a140298f9b1f4e09647b781930646081c312867d0cf23f647ea872706623f3c2058fb90066023440c881f127a23e44548865111618ba205c68512590cc63428dbf08c2153434b86370cbe19743c187891fae3f4c1f187c306963f6c1c4879b0f623442103c25922a9058e04180531fa23f141f98207066201ac03680691ede3e6c78f867f02c6102c7e78533085a22e448b883f03d206448ef8166881711b439a43319fa2020c103840b1f363f14316862b00e2014c1988378907b18f434c4331863a0cdc198867f0422450c78f8dbf1b760a7c1528fd50e4e0b1c8ed80fa8c573a147b7818d08163dbc7cd8053107a18aa357c5ff0c3118ae7e2867f07e63f3c299842d116624ec4748e850d5e0ca43158fd8907b3a148fd840b1f8a3e6c02991ee8d6b1ce43c1462d83063f142058f9b0cfe3a1410383f300a618b40db816f02da06bc7e78f45005e) (ReplayFast.packedGroup 6 0x2e240ec856f1dc13f4e1b887590da21b741638fd187c2433a7bbc3511f3e3eac7bb8b8b1f9f07a47b94f6983d23da27bbc323064a3dda7e5c49922693ece88c91349f533c742208f1a922f245c00a806b02f2026448b4fa790c209127d2ced709323e5a7b7cf6f1f9134ce2268fbc922f245c035800d1f4e248c05091c1036622a47d48fa50c1a111c68485311f660d246998f949f733ee44ba4fc58d1610f27dcd14f09c13e9e48b806b1f563e6e0d980a08f171e2c29c4f6f88823ef27a3c48b0932126c7db8fcb1e8b199c2104f3f8e86193a78fc5b10b72132276fc2c30d353a1605e80289b7f028c0ec8035016e083442988289b7717841df81e49b7317840f0493992723f72699c975116e235427087110d3d34b689385ff120d245e035891719ff24cc64dc4cb158f0adc546c68d049d245e03580f9014206b48e08357001a245c26588a91166078454683390cc2197432f84bb062e14a45608ac70c1a3d1c7708fdf03b20bbc5894ac7965a33fc64d8d0502323b4c24c8f4095832b047e384411f752b0622684471f6d2a367ee860d12722cb47a481d91dc528ce79f81d91dad245e213843d124619cc3458f231f3e3b8c48b8fe300be028c4a7c2a5146609124a1c6090b2924f62ff919c92772b0454f81f5151924e62238fc892671a4c21e49238d0a10f248bcf9f1f920c9419e8fe69153449c2ff88a88f5b19943d6490b80ae455a3b6c4510ed924263c690ac9207074485b452d80b214b2480c797214523e61dc90be91ef06f48ec43398d020ce247ac3f9239923ce0338ac691e31ca48b144a78f1a129a3aac7910ea91e8e3c687a28447083c1114227841e089a0edc1cd03b510261f88408881f0fc420741f1839e07c2122c211048908fe108823e885b0fcc2164241842209023dec78f0f791efe3c787be914b1e3485e479f8f1a1e7a217c3f3085d1e863c687a08f831e3c3e0484d914a2132424c8a51091223e481888e919f240c48048999206233a406c899101920d644c883490572264415482191322082404c8f9101122ee47c88ba919b248c46648c39246230a434c92310d1040649c810090ff24e443f487b928621ea403c943100d23264a188c89123253c4484881929e2202167c917059d214e48b885291ab24cc46a485192662142412c93d10491ff649d87fc8c63242c3184893921218c22d2c8f50b49224647885a4911f23dc2d2487b91e616921c2c891070920de4498384900f223c1c242cf90f60b3a080c8370201003e403800e900b201400747fd8ffa003a404c809001d2036406800e99a7191437040e583a203921a2c061068931a62bd91aa98cf01e48d9453980ce14e21a9c3fb06a5318e22591f087ff085c8ca410b87fe042a559c79321d125d603391668f6b1e443da480387f2200a49bc3f9223904360e9810c8e871e543a14271843609c23e4c7930f911f363c987cc8f9f1e4c3e7424f8432093a126c2190499077e0e881de83c307440f041e783a2079a11bc217046d08d610b82348463085c1184233842e08ca125c2190495107e1fc841e884b0fe421246ab8f2e1aaa3d9c7910f651ec63c887b08f5f1e443d7443d87f610f216ec21d05b913c61ff84f0845f085c11747b78f221eda49ac3bb216910861fc8420883b0fe420e434980ee0d220c4c60703110cf6347833c8a6f01dc29b493180e6441a2cdc3e30b35094e03d8252925f0fe487e491b8bd2431a48ac06100ce3c5a489c21114660902487c39907260d32486c273058d0bfe17f83a4920f16ac26648ef80da18ae10c862a907f20fc48b883290d716941c2886b11ed236e23183fb0a9a0d4a462c6a70dbd22ce2d388a98b561322132c3e104c9225602180a090d7240c44a486783d2028c06e486380da0282418c8b7126620c406e485d83b202da420c47f096d20b602184692381207e35390a0869308641a490ec901716e42b24775853e037a37ac47f098d094610c8251049e0cbc15946f3916624ec40b80888663086419846f19286236a33ac3f30ce91bbe08385c28a27147c28946c184220a94120440d87e21032121c2110485116610c84588d6303bc01446758a6610b228ec519037a164a22cc33b21b50cc6348920a860b452441641898e1a447a041c0ff03160592006cfd1060a00341988e8523ca020c21f806f0ca61a148dc81890a523f3c34e8f450d6219747e98fd70d3e36fc3988fdb0f3634b43d785df0c1e34aa0c4c18901060034198830506ae109c2b38459118a240c435825e83133f44041843f060a1a1400683311d0a1a7403786531e8a1ac48dc91e503123dbc894867483133f44041843f060a1a1400683311d0a1a7403786531e8a1ac48dc91e50cea06240318fd1010610fc182868506623a1434e865d1fa647947dc83f10c6e19448dc8fd70d3e01bc28e8629122519d62948c188ca706e44544331831208440068fd1060a1a14041843f1b7e46e48f2869f0d3a3f5c7dc87110ca218dc32e87270e620fc42288fd31faa3f6c7e786790d4a0cc47ec87370f761bc22aac5550ee914760c48211001a3f4418286851b7e1c9c3988fd5066219e43528fd904861cdc433863111322432287c0792251130e28785c28857130c2e1433d87f601e42ac843c83133e6c0068fd1060a1a14041843f23723f5c03d821904a20cf47ec8737063a)) (q (ReplayFast.packedGroup 6 0x14cc4a1c60d032215da406c975117223b445b88d50c1a136c24c880d033a4624769480da312203242ec0390146126442e49399daa183424c84da901b183426d8579093213ec76944e187e611ac236843f1f76183427087111272025407c8edb014603740f48f6b231205e47a080fd101924e60c185790aee14cc2988f6b1f8206b43418f4109fa443c7df483382a2189c235846508da10fc0068fc71f6e027c04a80f91fb23b7405184991066462444a48339dba00dc7a18f7109f602dc87384088c4f189c79147fd87c60e92313c7fd0c4e05444a1846f1f3e10fc7e48a9b087e0fcc4ba88bd116e46d449c805f1f9e03740518832927306fc02f821112712a6e54d897511720c6c45b91b500be3eac7b98fcf031e0c8c8a84a9b92ea22f41f9805f042206d449c494388d23f723fec7fd1e45245e47688b88ffb3e7c0a886270ace11bc21f800d0422017c7e48975116e22e445e88d511da0fcc30687fd1272245c7b9493980d603e477180a302f2462407e8f49101b00d440647af8bbe1eba48bc1910a6615da44ac5671eda07a40c888a9153d20d67f0849b1dc51ff60c180430c1a136c2bb8579091614cc2798f73084a06b43358f4909fa3f92313cf9f1e4605442318fdd00be054421f800d0ffa133c07c86271dc63f3c05184990c1a037441a84da90570c2c291462780de03e402f82110c4e3b8a3fec15108be3ef23b7c4db016e20ac46b4627893200dc05183f10ede189c27984fb10463d2405b803f03ae44923b7c3f10146126431388a70811189e3fe80fd02f1133e04f8150885f1774258415182a201b467f412d825a04320b0c657081905460a88f770edd05467918f9f001a189c0b08151085e03e42678ac900ba25d445b91b5112a03740518ee2912b05840aa8d0a899f017476e81e901462a6c06e818503221dac7a18fc711a200fc7a3894309b510be48b8f7282a30584313891700de0284015803d007e3dcc02e842f03d22e844d78151135a028c0c28ed2885f07a454d41618c4e00340b0842f1e2e01b449988951f5110be48b81611e2a24e4313800d00c63c8c7bb8f1d1f5219fc3308b2b09162b042ca869f1e4e1824388853b085e453c26f416182c201b44998d0500da133a682c16100da24cc313800d112a3dba5cfc38706a9201640280de9657010c33084208b1f3f4c8d3416182c22cac3b741619656003448b8627127205847d5858f1ee52e1e2d9861e8b1f163c419c0f91dc5163e0f4805d1ede028c06e883310a6165428e86091e9206140ec820882c33dbc02180a1003a3e7c7b9805d064603e47e78ee3031e028c06e88330636058407f8f490a32163c0a285e112052cae313891700de0d4c4918fc5087a19cc7b9805d014200f47cf8ee301463f8c1528fe701be0ca48da8fa695831a0c34e49398c4e00345958939158219845c34835906a235a5c3c00d170e24e2595cac1008601bc0504a9783d22a5a313c0f90c4d1dbe3b784ca96270b4c0864aeb8e4a1a5a417c6830d69209e16b810c8c4f060c48b800d15d6189c0dd81bf105e2c4c4138ed11e363c4c24c81d9116607848788b2a904f245c5758627037606fc0068183105e2c4c6828b9f001a06ec69984cb104e125c772865d06712e7e006891715d6189c0dd8183037e20bc5898d330932209e00681bb173e209a699c82700ba3b6c7a08fb7014603fc01a81e907e626b2682cee3001a2bac3138917030606ec0df882f1626209c7de8499173f22cc87881e9173d209e76a8f6d1ed63cdc05180370932018405b8823104e44cc4558fb2962701bc1a9892312663c8c1a88f7300ba3ef47e78ba11706056c77183f1014600dc4d6c0dd135a2012417c82f1e463ddc7d4482f9626341402e8d3308823b6c7a080a3006a07640f480dd105e20cc4128853016e134c1044d3380ba3edc76e8f71006e126405181e9016e208c3b580dc9a0b3db42208f6a962701bc49189331dc63e7c051821100be3dcc7de83f1006e3d247e780ff01ba20168da88048c4f2bac3138f23001a2b0485a48678b66186a313c00d1a663ddc5758ac1122e132c4598f1f115242b432f80930a4647847ef805f16263f1c433862712e92c4e5898f6b1eea183427c8d049e4b01b45634d3395d63c940068ac1122e22a46994f25801a2bac560891700de3f140068d2d1a673dcc7ee8b1383d218345d14ac1958201bc4918d331fb92bae0218aeb1faa3b4485b81bb037e47247898f191e4a0c5c0ec82ef162603940f085eb083d42de7ea8aeb1e4642d679089171e2a3ddc78e8533001a18344548d089fab3f5433090ad9eee2e1a851c421083e19ac2934f719dba07647a14f379daa076479b48679dc2219c7b84c9b80da326a7efcf671f323e7430685331a113f6e33388409fb318347e34fd78a4242c27eac91715d63f3c5d24fd38e621a7a7bbc06f12452bae7bb806f15d6132c34091d29eef2bac49180430cc2108c21085e309961a0434b871f10812e1e19c84ca95d7245c0068aeb00de01b45c38f2295d73c8c48b800d15d6326c5c3c939037e3eac0dd81831f920fcc0308f731dc63e7c7a4832301fe07a405180350422058418d800e95d7010c48b843d06a624cc7e2863f0c66108c21085e308fe133425b85b10bfe3ddc0df86531f3e3d2407285271fa63dcc0f48aeb06523f9a575cb8715d6) (ReplayFast.packedGroup 6 0x64c0c3902d060e3d8a3b7c0351d9200b4575906d1a0a3cc402a80891032205c412876b0ede4242180c28d060208ba3b7c0351d92028c02a876f1fd6095c805807b0eea44423b7c0351d9200b4331823304e602e42458d330ede415a699c45d0841341601a8ec9005a4244498900b04ae016412c8feb011240b43318819046a437418490990d0a1a748f2846120ae473c8444ba18d26093a575c0351d921bce33b805b005a1bcc8b24ad1806a3b24224907e916f01545684735806a3b245758feb04ae402c84889311e62015412d902d0a6e3e3c01890970e6a198482b818d17420a7c83f844f01c60c140444735806a3b244988f3100aa14dc7c78687212e06340f48ba1053e22dc8fe831d00ba205c39a8088974314dc7c780351d920634498911100f62e848364cff8a6e3e3c4988687212e394c727825100f641b45968ba19e6200d4764805520fe11245684b2d806a063476448b7a12e24c4798807b20da00d476485371f1e0a7c83f8449068a22dc8da80e295d74244147883085330a641478233234218cc31a82fb04a20acc00d824d04e20cd41d24ad18de60d1214cc30105312a6e24c8c06935f00e41758226935b018c19182429287169c2af48b5819a12d242ec16b0219214e0358f9a9063198c119462d89ce461206dc5e31081017602e876b241a18b406d48238b62186a3b7c49920fd19d627d840c85330a6411742658d022baa06ec6870cc647f4127823504ca08ca05ac66f046900d683f8675211202d480580f71e6200d403680dd1ec603e4788876f20ae110442e909120da208c888850f0ed60a7c0718f8e8edf02d48059211212119d601a843f016a402c036844d2122415c214d1110d0e198476f40b78cde08ca01ac03501ee02d464d900a806b19d407b8f3120fe02d480580dd1ec600d4051806d016e183484484631266153c7c7805d01fe07a44d789ac816f03747b181d901ee3cc483f80b5201600d405180af00da1dbc245849920ae010c22f841f126603946348b2c816b03747b180f71e62250c214908901f241fc788819d03b2183401a80b520da22d44188f8f016e07a44148853041122d607b8f31128641fc07c8f110852422406e8f63033a07643068035016a41b40358831016e20a44768577212214bc49140b781ba3d8c07c8f11006a03dc79880a303b241fc42e80b720ae122c5959090816b028c02f8975116a22dc7dc8825236a1c4405a80df04e62a3614f82c691d30a3c1194409881214cc2ba442991d210a2519c041045d10a6214907e928741fc21f80f712864224223844d212241b482b806f124619845958339129f180c9044943887e10a68488fd3213a03747b180f71e6203e47888611085240b40cd83ed1b7e122c24c8b2b20ad10a607b8f3101f23c44051805f037e1a7c3938379212e0c7433c894e81bb00fc214908903760374836806f08c6028206ec429211200fc07b8f3100c203e483f8f11128628cc8058f2501ba0d1484b4a338852422483f894301ee3cc407c8f1100c200fc06e8974928711048488939840e415a06ec0a3116e46d406e81e91f1e4704474c46d212110a607b8f31007e10a47c781ad127241b4030806b01f241fc788860d088e028c8df88e920163c9484b8345116e46d406f829f22224242474c44711d2126482b846b212124e603580a1106311948484429a0fe424430680f71e6207a40a7856701f23c44051842920da01bc23289230c06157c2d485b9224e12dc5d18b2b089a415a214c05d088e14cc4188428922f48542064883915a43940ec81208d5304c41df85eb214919d607c8f108c57439c05c44bb9032205c87d8905044e44b4120824307620b9413183d5100e220c19644b5896a16ac25d45158d2618aa15ec2bd1519130e28a84c28813019433a40e181c2326c20440e181c205442328f2285170a2c35484ce922b00dc24c84dd11a6234486e91331f6523ae1688310912b1a44127426d84da193a41fc5b10b7213320b3c0e3107e059a419c5b70b821322290c52108490386070840900da2b1c21384ca89c318f436f44cf815209c2071c05d01c503860a880e1099e3f242368fc6899f118c2328fdc81c300340a884090ace01b426780f90c1a03847e4846b09c22252070c06d087e119422f86931dc63ef412780a3006e126414f84db0ede23440ec876b1e9203848c48fce89c346247db8fc7001a3f647a188a909c22b42313c5db224d15e6340865d0e3e1a62270c8b31e3e1492204c1510c4e11942708f171e3a245433f815108ca3c742368f21087e00342048f150a66250c48b842c881300340a8846d1e4218342358f1b08ca3c7421f806b106603e47688037093210240ce8578881301ac20484fb0af3462478944098af2435420448e992ea453c26d4833830606b44198f1289c30544313846509c23e64030800d08da3e7421f88e91ece14cc2148917128523a60a884e10c4e11b47ce846b1f2e0034306809f087e01ac07c8ed71f4a028c01b918914661dba419c03909f615e447588e921ba44cc88c840c89c3189c2708832901b1c9c86b44e182a210fc0068975117223b445b88d5236a22d441288bd00be084423684e1101a03e477080a3006e126405b80dd03ee136a406c00d02a2084402f843f12ea22f445b91b511aa22e447684e1013e025407c880d1272)))) (q (q (q (ReplayFast.packedGroup 6 0x81c8448ad120da19fc225851f10d622f48a6882104ae022406e8fea8a3f029c33080af009a108c210851f096e1984053804d08fe1082568c661014e0134699847f014e1984026845d0846147c69980af096d19d6393840a805f00bc2288674935b011c11949198f8e0f9a053cf63014e4242446c66f1119029e01a8ec9135a246483680e3201633fc7f58257005e3cc402a8ad1014e022a4d6c0e3201600d47648cff1fd6095c0178f3100aa029c6df808c814f000439380a700021c9c40b913310324374071900b135a25d483649ad935a4224230869e935b00d4764802f135a19443308b2c99ff000462bc66310192cb633a9056954f012c39a4a9b806a3b2401984f30a363b5c206473d8e7a0b72435c0351d92015422e843f10d51dce022877280bb07a402e462b809619b41878234865f012420f42998cde013c21240e380023cc414c80e30e4e4242071c001056e1a34127807b20da093401a8ec91ca6393c54d86350e1e0f8c84880e30cc619847f5905704b600c4816832f058e09cc8ed907f1e221264051862b0a912a6e84889ada1ae000214cc001056e1a34798909123c21c9c03d906d01c60a6440c90fb21ae24360008727006a3b2432886631fd600c4486912c81c700d4764843f088a038c34d4299806a3b2402a89171e220a647f5803101150a6600082b70d1a00d47648e531c9e0a3c023824f04660a6403b866f205a3e3c82b819300660232083c10709e124e632286350eb9245e0168055011522de1848234911b013c211486ba2ca41b22a5c54b0a8e170a000c0012121218628c88028eeb01347eb476f806a3b24229844f12724222215c4bf08551cd63318677860e08d206fc2ed0ee9000e32d9134800300047888735212e00d4764907f0ede4224229867700021cd400191e501bd1dbe6df876e8eeb1964113476f8e6a000400180df0cc23c4401a8ec9005a3b74769906c81bf41fc78880351d92415c25a844f1535000e06f8feb20fe10fc01a8ec900023c4401680030e6a425c045881921ba15243b790568a93196c7e540df9b7e152406f8663058a1a623b7c45d0cef41b425dc677097515260008f110e6a00d476486730d0a41b425dc02d22990d1624086aa860b1a1434d40df8cc600d476480011e2200b484b82330022037c8058dbf0edd088e168834e81bf198c119804b1ec6013c82b8231006a3b240008f11005a037c8168dbf0612223484c906d0cae13fc48b40dfa12e19e47b1905700023c440018735006a3b241ab819f01be205c48289ad1f1e088c83f84b50de612648368aa70a1e0722111c0350eea3b2206fc0351d9200b43ba808c814f10fc34f4003806a3b2402c8055201624c47984001a0fe1cd484b80351d92029c816830520161a1c4988f3100aa088c25d90890356000440c881721ba44cc3b5834520da01ec888829f01be000c2a49099239e415c330845d1dbd152632f8c56897700d476489311e6201543438735212e0cdc82b80330116205c899834520da118476a43378cc2119c34e4223806a088c7644305a05a1cd484b80351d92016433c80f51e620a94120886110ca46d48e180df000607bc043844f08a6067c82b9089040e3d8a149c32317dd088e2248d04814f41fc6df9097006a3b247298e4f014e0a3c1498feb0062088c8058687126214dc1288f311f1e41b459688b6844700d4764907f1b7e029c1478feb006209cc39a909700b219e404580351d9201640188819102e43ec482822304860b7c18e837486031a1422e91b8814f029c180830519fe15248054305806a3b24015803104663faa180cdbf014e1cd484b80351d92394c72786330cc63fac0188edd20da094425d900a84a301ec12840e38cc2415a053c735006a3b2405383011fd600c476e906d0a92402c498853700f63cc47c79111066e015414f808d060a038a2a4c735212e00d476484bb83de03d479841ef8cf20164152808b0a920902053c3a7070e0e241ab8735212e00d47648e4d1ca200440158049008e011482b8feb1ec6196c76e906d0d0a2464053900b00b219e40468819097643ec0a7822706aa0b7c1ba40a78cb6083c1f880351d9239347288931222247f429b8f31053e0c747c7805501fe023440c881721ba43ec400920d00ba44d42068227014e02940b285f903de125427b82e510d53b7639a9097006a3b2433b914c9dab302c39ad097006a3b2439a802b212236fc76a8f110092011c02290571fd63d8c12b825b0cb6402c8168687126214dc7988f8f00aa2cb404488b7103241b486e840d0cea13fc844909908c246e276bc45121113b56848802b002200d4764876f2016095c7f5804f0096198c82b8f63111a41b40cc86f2911b246401a8ec900b222340444ed38d0a118434e4919806a3b240c381a11f1e143c844488d8d0a206c46a907f0932137438886988edf00d4764893122223cc414f80550146246483683370112223440b4337806a3b2419b80351d9214dc287902d0356422239ad0970e6a3c443b78ed1a12236fe5688d05a0da00d476491e515d7415c3bac44f20fd1dbe01a8ec90ede424406e8feb04ae096c805902d0a6e0cde0c68f8e81bb00d47648e531c9e198c11a8233077a1dd47c780dd201609648168285066d037603b80dc866f1dd47c781831ca6393c17d83a5066e0de23bac0351d92) (ReplayFast.packedGroup 6 0x19a4118432b87ae073c1c28837110a21e419542a784760a9a7b8c2e503b53dbe2f091a69edb177431744a5894a16843094f6b844209ec1c182f49ecf19b433487b69e633cc417c4f638dd6109c2684f4984c609fa7a3c6bf0baa1e8a7a1c3c721bd3d062ea84a69e6f0f1c0f14f3190fe21c217bc3ef06fe0bda793c70301da133221dc43b09953c862fe861e9e3b1fbc8d34f1b8dd61f0278bc8dd0a093b562438ed49e2b091c8c54f1387a61efa788c3b50e921e7a575caeb17493b961e180c903be048c09782a30b56024c01491711dc703dc87b4ee18bba186a76bc0c51dad3b7e1b283ee9dbb1bb43e04ed7817e00a276ac0e721ed22f606686dd11793b462d984b69d93188430d86010fe5394e24685009ca3199c211488f911e2522726d0c50f3d36fe0de91269a670fbc85d87a085d30ba424f4d0d8fda1882682c6010fd6187267fc66b08412e0e12682530e12132a5a4c68d049924661e1891895d72bac66a83c315352cb654d8cd495d7243466a8919153707d45974a978fde188248cc5e10545243668681fd19a90cae19581e9054d23b6064892091c7177c8d348bd90ce12da422c581224d20762ed87738b0e449a38cc6ed0e311b4e36990de8edf252446786128e331c643e04735a32e09ea2bbc13f2149155e35f8b48863f02cc18f451f8ed21efa18fc40309ea0c7c25144f58762173c05984ab8232076a1bbd0d10f7d0c86343824c863f2334422430f91c6255a174c89912910af63368230854703240f242a18a4601347a242418a361ba211fc04b045d0836331823082c308c411786330022093a071c5e103c9036602c844b0cfe02348a5842c814f0104119403588ca3dda000c0a70002131483680d91fd6000405380dd201619fc76880351d9200c4071914c820313fc0b040e3814e000401a8ec901ba402c12b80d91fd5037603982bc81b3000462b9090814f00d476480e32016029c06c82570956012c7f540d9806a3b2406e90570066029c79880550002147c045881921ba036408081bd2112473c84c909102ef197c4064101a122038c80580351d923cc402a851f01ba415c019808b102e24140808243063a036440c90fb014e2a9c7f583770cb60b7c113410181b2147c01a8ec91e62015406e90570066022c40c90fb014e18948488aa71fd6089c16f8377006a3b2406e90570066147c79880550116206487d80e3201642443398817120a000418e823f053e1c9c486869881b3147c01a8ec91e62015406e90570066022c40b8905103243ec86e83f1014e043c071900b042239347298e4f1ca240b42ab80d9063a0d441a682d7048614e411f8a97029e0b24168862520da0a84151840d21220fec03c84f30a1e05248448773009613d47888feb0146089c174810081b324640bb80a71232040c0a7902d0a3e00d47648f3100aa037482b80330116206486e80e32016060c0d89089239e426439a830f153622f454b8321063e036428f80351d923cc402a80dd20ae00cc04580a70206038c805881d11da19fc836807920fe18342bb852f03010366071900b01ba415c28f80351d923cc402a80330116206486e91cf21321cd420684f51036214440b890507e2029c08782111c9a394412082a10ede082410680d907d2040254bc0a70a3e00d47648f3100aa037482b80330116206486e81b12112473c84c873515360c3c0818557102e2414071900b1ca6393c29c906d07f601e407d8773808a1dcc0a590cb1d092466816851f006a3b24798805501ba415c019808b102e2414071900b1f1e23cc191906d21222bac81680e320163e3c19180351d92064c54b8f308aaf40b401a8ec91e62038c8058919034a2cb42ab8f8f06462a5a2abc51f006a3b2406e90570066038c8058b830aae41b25c1c919006a3b2481681a5165a029c081851f1e62015406e90570066022c40e88ed00f205f4297854f21121dbc2bb4b2d806a3b2448c851f1e62015406e90570066022c40b8905014e038c8058001063a0d441f083e3048614e4081867320da424403c872702f21c3c21886350d2d2466816851f006a3b24798805501ba415c019808b102e2414071900b12323e3c1a888f3064641b48488aeb83d2071c2308b829233060c816851f006a3b24798805501ba415c019808b1036214440b89051032437405380e32016000408181b12112473c84c8735061e2a6c3b788bd041a0fb484e82b90e5224643e3831d048619cc848870f0cbe2b46322875c917b029c0eb88bd02952466000820d07da427415c891882ef029c081851f006a3b24798805501ba415c019808b102e44cc071900b02ee05ec03c852f20da19fc216430f8e6a147c01a8ec91e62015406e90570066022c40c90fb014e0b7c18748bd806a3b2406e90570066147c79880550116206486e913521f6029c02580451fd63c44059912c90d7011407d476f8c1a41fa39ac0dd20ae029c32d862b1fd504061c2810110010c3e113830f1fd5147e01a8ec915d60376053804d095603748448207212113060b1886d04fd12ae05380e3201600d4764825704b23fac816873521210376053909120fe1dbc06e8035227e3b2206ed091102e44cc06e8f11014e0134071900b0002394c727866120fe1dbc4ba906d08ba34cc21184ab0982144a06ed0911e6200d4764802d014e0134071900b00aa)) (q (ReplayFast.packedGroup 6 0x37fc24c806f07f613340e9838d073616f40ea8625005200fc0208da11b8a38d419c865f1c960c6429582f109fe327a312c63b067238d2121c06f0086234c22f863b084103fe0ec8da08147028c06b85c10b6e133406b85c10b6e0adc86a84c8814700b402a80a30b8216bc05784b71baa08441218dad0c4a096471a82571bce371455386631b4243a407f880507e60fc470888b71bfd18966ea80550146244c7238625122f11242278e111c6a19d46ff4625814601546ea89131c8e00b448b8819102e437489989751c22189471a48b78b5e16f4497804f0cde0a6422d8307916e08d418385268c4b1a2c393892d0d3237fc3288fca84873754016805521da43d448b8819102e437489989751c2218944828243063a4222312c6250cfa38d4727833d08ba3f2c6ff50f58892114c7088e350a1e38b2844c8172266074c4ba8e1100f242240c04913854a19e448950ed9baa035c2e085b71c6a095c6e28663101a1332874c2a521cf203472350db83ee2e42864c5c10b6e436a721c5c10b6e1c8c8648e43056a436e86a84c69c8716bc2db872f2192187c39682c501ee359470f85c103a216bc6bf8e431ba2184486d82571b8219a4119804f009612cc6fd8d9d0932076459850db83a226a65fe8afd03ea2d524afc5d907761e824adc1d112be260c4ad8205131d257e4af896992d207cc4d4495f83fe257a86ac07b1741433e439889ea1931c8c2e085b7099912ee22484ba8d37197434d50c39bf6430c70650c78c7218ec01450c3888638a285fc3fb098d001e24c80069a1f0454687491588ca1a72469c1d303aa0fe40218028817311046fd4007888200dc26e891511a6001c41280b8a17b17042db90b78af2131a85ac6870d3142b67018da31bd604047ea8e569b47371c6f58aa71b45067e0cf82eb15714276560855ea13330f458081f716b5425e32e86e30c7a1a5a848c5c10b6e131a844c43101c520ae0e981d10b5e16f40a2882b028541fe0f48a84a0db074c2a78178a05b016c12d81ab011926060ec8980936f26dc0fa8a189fcf074c0ea90fe8edb195c3b64d038f76340a7ecc44101c53f5e31e86e69be7074c1ca839b02f206040db834c81b314c406c4d778b8216dc1fd84c88eab1d5424d84971aed1d566be849d1be515d62f283c10ea90dce298857523c504fe09f813306e53f5618482309f9f1b1c367864e9f93199c33285229f5324840228d009f4b0fe41fe84b09f1f1b34362864e8ea71d3c3a9864e9ed318fc319875c86fb19ac3ba842301a2079a141c5b90b66157a13ec28306fa09f20a8c57d02a1202e301880b09a13d0e81e8eb1088a416a4b7c1fd12c1257e4af81fd12dd2b262278ec481c733540718ba503f22b22689c0eb0872132a447c78d0fc6223a687c5d10e921e8c8a38504921b0f1c3d9450589ca15b428240e3974a038c4864d0b8bda3d0a680c5ed1fa9330e0988316988f169c2d58f26965b0eac7a446a18d420be2575c5ed1fcd2a6e09980e492a70efc7c7470180ea10f2253c5c90ede129a1f6c6d10961038e0718cd487d31c0481640e3974a2cb40718d1315d62e9407183e90bc20f443008fdf0c5e186c2c38d1121863f3c68743e98bc2211480583ed07d2344c3008fdf0c5e186c2b38587193a311c6858d111a1e341c35c85d109ca1d243d08945128e23744398505021e0bac7eb81e0911f223c3d043778f023e920a8c1330a49038e0718d0b0b0245ea071cba52016327454d8aeb0a5e038c68381e30266161c1e3815106ca302a071c52f201632742fd83d1039e13941bb87630ed2330c4a98d01019624840718db91a220e241c387d90ba23c441a7893f029e06b442581f11893035c07d4953946a28e4623900b193a17848bd856712a634444908fd5017a030c09181b100520d44039822f18160d9462449538b9e17ec3c785e1039e1f643a48f11127e2514854889111ba3e7423c85050dd6043c2ff84c7214a13341c4838700ea3ea21bbca351472402c64e85e106ee34444908fd522f6032c05e80c30246340401485670b9e13943c789530f7e1f4c8d3495392a2254c43d880f08f214f4213906c86ef1f642e883771e2131261108f691e3105461d48ba507a2402c2f08a9b15d607240f0803d01e608bc7e481511fb231241108c0ca0db17fc07584c8a0af0f8c3c4502d87ca1f3a54dcba515362cb4805c5e121713f9e0988fd495372e947f38a9a9fd7032c4904fe78bbe2cb46df8fd49fbf177c30087eb0c3d3f561e390a49e3b177c78e4a9b99aa0d5c5758c2f1faa2a6c6888fd995d6311c2f08ba507a232746878c0b044218bc68987d907de2274472887d1fae36e4087813305f21d246834fd7815e032c14186bf1a012a6e54d8ba49fab2bac5d283d103ea0d5c5978fc99a22311c2f08711185e3f242c38ec89f9f311c7e4c7e30d720fbc44e89410f4217446834fc7837a36e27e0c0cb03c13efe348824c9f7b10e48ce4fbb8bfa16042af85a90c353ee6039824a9f6f02cc13f42a984c608ec1544fb3867a3ea6499834c9e573e240f48f2a9e2f3c5c4a24fa78dda3e727d2c171069d3e761ef85fb0f813e6e17081629f3321fc17a4f97890e43da7c7c13103bd3dde334823290930edc27a87491092252c7a34ad18cca2b443714f758baa1e8239fc73f09e122160b1886d04f521e603b824a906f) (ReplayFast.packedGroup 6 0x378a0a0c0350162056c0088140810300d42e085af0102125433480b10522011c02784b3030e056c2a4845c82b7056c6b2445d8b82125405880110b6e117224ac035010211942a485c10b6e15d424a8de28aeb00d404084650a9217042db8055092b00f423084c888cb11946a98d5504aa355a040c5970aea0a5c0408011016200d424a840c8aeb020400880b1006a16dc2ba8597081a01ec039919c8b2f197476990bc8b23376412b8dc68aeb020400880b1006a07440ea80d5092a103427bc65d030d125603980fa810300d404080b10522011c72182c701da03ea0c3c72d107a0b92040c0810b8216dc0c38ed3216d061e01a840d02832b1c2db85c10a921332040c0350c6618d4333865d0cd219940e58141081a093c16180810582061a206c40d1ac905062e085af018e12ca040c2c30b8216dc0408473092a1fe40a081bd00a203d48754141871a0e541cd906d06f20dec18c8045028203ec2c885490f020d5224ac38d0736162c1bd8319060703b44354081810235920b3c303110d02060718085010210346fd8167088a3832246c2910dc1056e0ad8de288cb119412d82591b6111966e582571b6910366e882571b81059e22c90d50d262a2c03d8da9053e0ad421e831d1b1a14bc0f48166832338342228dfa82b709646e840559aca096c6e0403580aa038c01a821900da234c01e815b0d2602e20adc0351e4a17042db88ef02b6134205cc0b91c3d056e0368190807b1cb4343869a806b015401a8101041e00f202ac0350202015401e846502b5015602a8f25212101561fd809b00a90ce649884cc806b00d419c80f71b110ce601a8de301ae17042db84cd0cba17042db833908ca132214dc669053608ca182c30503ea07f44c84305930e07dc50d4111935625ec10189b8807b370412a8dd0806b00f40d981bf0b6e16f40ad81110cba119484e8034822300f40df81111bf638a404f80e3089a387a088c111007a06fc0e885b70b5e234c30d820994b2062e4cb81f7137d00f601e80f91c86062a01ec03d0b8216dc034806f00d636a42bc84d08317062c0ad41eb81ee132205cc0b91c19062e01e818b1b5203e48368e2903d6028407180431c3e11346fd41eb9afe38a42e081d10b6e16bc22f84b30c36387c6fd84990c1a2cc45d581f31595064679285c10b6e2e8415a84cc8317197434f869901363f9a080c041016100f601e86a70b8216dc051c0f7099900f60c580a3007a00fc0208043020217041c685b70b5e0e6c259861f0e5e1b941bd87a50631040601e803f008617042d7809b01c603dc25981eb03220b9410481011b2d0b96396865d0dc507ae2e085af0966038c0f5818502020824107c72d0d3d04060c281d11afa04046c542099b1a07a454f84d3153907be396865d060907ae6c98d97088236546ce865d1da506460c881851b35028e0c5803d007e010402185c10b6e16bc04d80f7058a12cc0f586330dbe08243d2861f0d3e0dec1bc85750b2e07bc34780a283df053c1ca839b03dd08261c6839b22b107be1aa8693106507ae0c5803f00820e341cd81eb0cca45620f5c38d07361b7c8ac801700321d4c1bd418b81ee04440ea81d3014216bc6bb80290b6e20cc231818a8397074c0ea90c68317186c4ad4187871a16bc37286e30cca1eca0adc0f7106504462e085b7225504060ec907e814716f42d785250b6e053c2ae8d9d1bf638340518e2881630a447bb40a38a6613ec0c58ace8007000c711408b8cfa242a001c0a31b0603e40ad8d690006022c2298e351c5a029634283368117000c1fc80a31b0601240ad80551baa35a431281011b2202c46e2803103de391c33a8e3480ab074c0ea821900f600a2001c101106602c46e28dff0cb600ec1f885af0b8212c40808d91041e028c6c18d4b039607440ea80f91ad2113c02a86250116061c40c881b04e6437487d885101aa000c2068227008a125424683b11b4213dc17281150232044440080a5098209fc0f5886d0412182c4484625820202c46e285c10b6e095c6ea807b08bb2b1c26641878cb600ec42b912c82b717042db84c90203028c07a8d828163028c6c1828f008e17040e885af03aa035405b84b08147028c6c88101016215246ea410188ba18946b485c10b5e02bc25b843f089e24bc6ff40b18c4a35a402c845d0146364405882591c6a379c3318aa71b42040403a80711c2236b40c386f321cd040622e8aa71b42198c3128d69005a074c0ea91031bfe12640ec81990112206486e8825020202ec72582731fa903fe34286988163117410b86251ad2028c6c885c10b5e02bc25b81d303a2075405891031bfe12644e88afb0052012c07f40b1805a016404588172266241440c82110b8216bc05784b703a201d40388e111b5a0fcc33f8539085a057c0ad8b5115c602c4400445d88ba38d22a4c2b500e62b1c864445d8146364422e89311ba911766e285491bfe20143128d6904ae1172402c66107f218946b485c10b5e02bc25b85b7073616f421f844908a6245c21089371c2238b44808011002e1a1431485171e7d11763128d6900b200b404588172266038c22e89751c2115263128d69005a028c6c8844f0a9222c449888211baa016412b808a8c4b028c07b8d90814718942e080a31ad216dc06b84c908ca38d2312c5c10b5e02bc25b80a31ad216dc06b84c90486))) (q (q (ReplayFast.packedGroup 6 0x370623f90ea9b6b198c32f83168f13191431e878894c728643ec8a629b6309ac7cb4dad862236441194281a32e0a026d4c7972409368e383870b0c9d36863758f9c90571e544154d9d8e9633b26cdc5e32201365e2f486d1108135be6b785329b2b34f469f87d919d9364e27685c2935b36444d683109b230c4433683149b1b0ee413f91970f45362e18986691179362613182789ae335c46764d838bc612c26bfd0d5099535f634787848d231a443c24d7787b60f745e44d738cca197c3994d579aae22541a743458dee0d126b8ca571a7d35be1858d0097cf17b4680830b0f6d242e4858be717f935b60b68f1497cf2f9c6654d698d1a1c3a6b1c6070f9e1f3438287189abb10cc2654d598e1a0afa6abc2d1069535561de813b019e077a268c5a70b561342693c3bd1a4d354e3ab83129aa310c46a7c603098d35363ab83189a97197432f881a9a4f08b432f83129a1f1a44039824e9a0b1a0c3c24cc989e2170a64fc6830f1218dc34c4be786c62b625d0cffb1d2a096c7d14b8384760d8c746417d80d605f25b6cb491f7e1f2a595c5f70b2915062b6854095f7180c1f1878115112b2e5a48aca901701dc4054acf8bd621022b0cfbf04a6092c03b85609597094c7dc84ca8e971d2c69e4aa785a6040c18849b99372333254fc3af0f3d2a763c087d095131bfc3e84a578fba34da1a2c6c7068919d6375873288770ef433a831081e31c2c01480f10875295624287050d55286e1f189e38dfe24b24e8c60724111ed636887b49373308c11d8c7a8243251c2a9411d8806128a002c121000a04724d7c21d1105264624e901292eb169c768495b8d7224ce131827a925b181c3e746b18afa139c8d440f181e21ac2495c22b026a0c5a494cfb91705249e610835f1995245e03b824e92271d5c18a46c3a1b21b0a486c129027600a2485cccb06c22b62480c3cf07a22db2477c39907160c4a474c1250051234e16a8742917b0c4c18a804b046522de4f089e30c9d22c652a8a570c9d22b635c8c4c910f1214355488385a600a238cc77f0e3121ae347878884db432c13683a490af0f441e68b8890a3011c418483d867e1f4241cc3cf079a3182415c2d50749209631b86330f11206e33a8318902f0e9486582690c9d20161fe90be9003012421247bb8c0e1f223b8c06d04951dae05582708e971f8c69b47198ef2193a37ec87316591be602388e88de70efc2a446a3a1561a6e35b8f748cfb10d4265467587320a72316c6f90dfa193a312c3bf2149182e1ee87188b7b112c81645978bbe22f2128c69304a10df6335837c8b2b0f7476e449588fe12521a4c5f106910dde1f183768b230ed4687415189ce054228ac07b0a290b3e10a82ce8a2717ec28944fb87b213ea2bcc5ff241115de2ee88408aeb1744788455f88a2480a2a9c3b91e8d0a8e1e182a28a93179c2bb45358bbe34120eec66b03b902de02780b68a6717b4486452188d62caa28fc07b12650ffe02783fe8a270f7c3df44fb8bee147a1bec41d0bd60df2254c68f0aa610f224acfdb0965123e0648952891b1fec61a446581962a6a22ec3bf03c5116623f85e90dba12da1a4c5690a810cc602685131ca10c062f581e4853712a425685c283bb013429041a18bc611fc316419580d6040c0d6817c830f1994247416580f20cf40b2417385be1ba20b3c4ff05e22f9a0b2c54f1be5050e27c8d06828307d466b413d8aca187c2ca4021804245a208dc20303fa2a1207fc1f71511015632d89ae805f10d4238402b808e0a6a005c003001624ac2db91f90d0a00ac37585c1098d00ae2bc91ff005e19740408dd90b2238bc72c825704b202c414880391bd6368c01582311c063f5416f84511cae046c856402f8e5a197485a8035005e35446aa80811ac61cb432e85b7072a0e6c2de81730abe0d546b883290a6a3322017c0351aaa00bc02a8465009602c202ac0810e5a19740e985b70b7a05cc0d7813d00aa20ac008817901fe156a02ac31d006a19740b98d710cfa2a9c6a98d6303a607440268055028a050c6b784f305be196439b874d124e07743b8840b0a62357209ec5b70b7a04f40bd80790ab500be01a80811ac60e342d7839b0b7a353c01780391aa6015418c8d6f0a4e13f41788ca480ab17042db8301216d00e602780b0805f00d46a780811ac61cb42d785bd0a4a356427d802f006a358c32e85b7072a16f40b98d710d3215e431f86851ada1f443ab8d5d0ab61e942988d730f76349a017c02f006a02046b18d4f09f600e41f88d5504221cb432e8d6f0cae473c45388ad125205cc6b8867d0e6e221c3a587ff05e21e64351848d1aa500be01a80811ac610fc22181ef1ab9002e0018081006a0154005866901620a4402580471faa00ac027823105be35947148d9d1afe38ec6fd81a109f6195c441802e82371cdc0b3400b80aa020401a840d001615246a681651ac605046a883311ae214d42db85bd0abe046a0b2c035081a152403d88328017020402a8035081a05046d48e29001601ec706853308963704018819500ae20e2005c08100aa00d420681411b5237040188e29032a015c2db85bd066238fc2af800b102e022421f844b12663832005c535032a015c899876b241a318c70690d515160a7c15a831d1b1a002c0b2414183a616dc2de807706920cec22c855b0301015601a814100aa) (ReplayFast.packedGroup 6 0x153c0da817a9ff31e5c3ca821707f219bc3274fa19c1e37f42228d668e9b19ac857465789f2195c3a64f658bba469a08fc47f023d08a632d8228907701ac01f883a97432e8412c82551d15272e17582ed1ec927264e589cd06b227227a5c28f016d214614788508cff19fc8af4e93a2ba089a747c2f11e953a2612a8e8e881f103c7448e9f04aa3a4a207c40f04b609647d0440f9f5a095c7fc42298452103a8a7d02f1fda09548064145803a05125edc6bb17b542be2ed857b215d453640888fea29708840064fdb8f1e098c8bc85949e2f15d43a48f1694af1f7c52b45bd806216f26d8c3d71fb503be0778db0911f0ebc4474f6b87623daa7d9c0791f65452631c869ca2870efc48689af0631317e1ec8c5e934b0f744d251418a9e4412632c3d3079e0f34632513f83f626aa89ec4cd090e035216ac47f05a944ee18a8387069d44b65c084fb17393e7e1158f9e8037006c00880d490bb049442e512984062e6a892c99b03ee270a5e0c5f30bea17c45e0511d8cd6109288dc3e7074944662da85bf0999441e301855ca20b01e421e51038d26193a400c4af1001440612b8ffe84df09bc355501da02a111480e50ff9036107a87ec633087943d61e087b6a1db0e441c38312a1d717b43db44e98b6a16fc263412d89d204b2874c88d051e12d242ec4ed10b9244e2778912a1cf24bc20e88030cd60c5a86dc66523a21b9a45ec8bd0c7e1d5a86cc65f0cc60c4a09dc13b083d2f9e1e08be6a1a31da467243ad875a0eac584481b809e206a51ec5c90b8e28f2864c3c10ea61eda09dc3bf027601240ef42d58bd212c2169c2d305a9332636686d108490b561ce82d51991431e4758180a17f17ac25840c7818e00a285ec2d107c60d2a6c1c47f1b064794263412d85a604b25eec3db17b92176169885c9faf18cc7eb50b783ee07f4593492980e624a254cc07315323ee27e4cfc90dcd205e1de88168237424408d499193224082055c0ab2159046e08d8b4ea16b400c5cd49298c0e24a454cc89507c61f423aac7550005080610090db163d08060fe820315dd046e0fb8af881ff046c07f811b1532080457650ada12242765cd81f7164d42460fe900384062bd208dc205023503fe0fd80fe9fef199c20e48018cce2002474c03f11d20282435cb9b10d62d626ffc3e30ef237fa7cfc13500a11ff63c982d10ff93a1e7438f9f04aa096c7484f9f9fee095c74e4e879f563e7c12c8e869fbb3f7475c825720054226335875690370ef4024804d10352bee37f860715f60f8c21e877f0fa109c61388ce4a0ff10f431f84f08a930b4c092810c81570efc2a480aa93d70eac1d789eaa0db134c25340ab8dfe181c05584cd0b5642e46a6cd4d173607ec5614883a196220c1d24d538c7e18cc3ab40ab858a02aa157cbbd0ad22ee2055c0ab0fd21bfc30382af072203ac07388051aa50c0606583009aa70efc07a895303be0de448682170c9a18ec6a94d4d840a07f45504b1392823d02157c0ab077e074437f86070f26432c3e883bf01da03ac07388051a9a243431281df0b5216ac06182af098e00a419e8b129a9b0efc0e886450ed620aa4d0ccdf0ae23352435c35f17150cce4d989a11e82271a157cd5110d6131a138c56919bd02ae1df85490dfe181c1f181d1077e1e4c16883a501560abc26685ab090a09c48ed81e484e30b0c13842af890e4222055c7e90dfe181c1f187d1212241fc3bc83bf0f26074486582d1074a02ac15788051a9a04a4014807100ea01cc85084c706961dac2d583331205353616883bf03a241b46a6833303bd353613886351a99424616883bf02620dc48364d4d84663532844c6ff0c0e133283fc13b077e030c0ef506d862a1ce4489cd91122540b62f382a29fcf0074008814a9fb717e40af81f09fab11fc066910a9f97192c31c875c90df3d2443785949f330f3c2fd87dd0f1e0ea4131859512a225644728e2d102a375417083ee9f2f0f4c1e88bc89eef3bd40ec8f4e9eeb02dc41b8f47a34212d279fc0e101f53c5635d80b304f9255686b868112a93c462ca90d10d353b7686887a0868705b4123835085670d0c1594ed383c61d720a8c5e702a1033e0678ed1825e077a746c6050f9d396601a829c8e830e1c3d944ab8442314a16ec74105b90ece1d984aa9caf08845fe44ab8ba612aa727c24b0ee201dc0e04e4b84423082723c1cd039e2bc271fc5eb025e38fa451c8a309f5390e85d9138912f057c44b479d86ca33b213ac3b104ea0bb4170879c9bcf379c6544e3f81a2078271dc43900f938d61d787a09c5f1a3c8a04e2d84c60ec440347a3876a1e8a714cd011f52052268cc8e5100e0b9c13d48ad915a347462a86bb1a7122b668c86b71159346668c8c509c470f141d24e1f8cd21b7a196c35d0659384616583849c1b181c32787190e121f426f9cced1be6332a701c10f05e537fe16c834c920f169c4834dfb876a1a6a531ca6314bd378e6f18caa9be70d6465443859f320e126f5c47f056e13326f3cced06ce2b6254ec3e31539243e342864e912f0f643b4917709f51e7644b894b0f390ab6156890e9bc732443ec8cac816b013c05a4dd98cbe1d62698cccb1a7e1da46984dd5875609ea6e8c3ab04fd051600881449b970f046c587b69b8f01341884dc5877e37126d6cdad00820c426e2c131135a254a68cc6bf1a31)) (q (ReplayFast.packedGroup 6 0x131a0d1c7930c0243020cbc6330c7a1b8a0cac65900763a4c32b411187721ae42e587a08123068c1b6406983ea07fc549404f977a15ac5dc40398a4a33fc29340378bb6186a019c11b135100661828110801300640278033006e378401c8e1d00323fe433980b505be01a42da8397073a16ec710916d0d061a1c7048e250ab60d346e7819706e600246d381ab1b3206546b040378072006405a866f0b5a16ec18486770a4e00da027c4f3006d00e601c801908ce45ba01cc0331c4100de8ae8298806700dc0198019009e11ac01c8e36806f00dc01980190072384c8b68e36806f00cc00c8ff91e9600e46b58d85006e37a40488e490976096471b86871bad02463408e36806f00cc00c803922ba0a648b7803708ce38da019c0191ff20c1c00c916f006616fc2da809108b607ac23a445b88d2359a108c2c5016d024600c916f0066117c6b340338d5a00647fc85b50b5a01fc019809122de1a5423a868b22a21cca048c03300fe006405a82df1ff245bc8ae8299006e0844389845b08ea1a2c048445b8d021a0c3438e5b1c6237b46ed81ab0a590846019801922ba0a6401b916f1ff219bc1fc821704220c1e8b68d5a842301fc3cb85bf074616d42d68475220638bc36a8e40809f45bc00c4037803219bc02785ad0b760c1a019c0190f221e4c0198467006e3d2c8ae82990b0a145c3f882110f22360471e8e4509361e6c69042118e2a391201bc019006e19bc1fc8795042e18b2048c7131c7100de00c803308b613a2019c0190b7e1ab449780b70b5a033425b4019812200648b680370d8601a46fe80330caa125c89a88ab11aa1e443c984db09ba182438887150fee3912048c01922da320200cc78b1c1e00dc3c58df100661b0c4d68069042e198c37c8e130caa125c89a88ab1222006413980910e563852048c713234900663c58df10d861be47098497006e00cc0348655226a229c482866307e21e5c3ca8217041a20c400c864f0d061a1c1088e191b9a385c04883091bbd00de36189ad0f16085c01b866322da37c437c8e13092e13a4395c7970f2a1a04523864e8df31e2c8b68df10cc61b0c4d680690f2e1e543c98217005635a46af8d7b0e56385424c8e1b148e193c34186951a06386201bc78b1c1e32041fd86c3135a01a43cb87950b5a16ec10b80371ace37f471c84970d16193c3368e3d0df238ac29184f91c5616d42d6861b0c1a34523ffc2b522311be623180e2806f00dc6b3404188c622ba01bc0410d861c4c35280691bfa195424b87ff04661be413980371b011ffe037804107f60e841ce85bb042e19b43ff846322f200a407c8ed48fff38f43618dfd092e26b42d685bb1c56148c27c8d16842319cc34086830d0e385470c8dcd0d4a1cdc10887fe8d871e2c704916d1c4100de36180368f171e2c62b8c0c9abf1e5c3c8871f0dbd32064d68c811c6d303660684270b7e16d46c080f5099130363c58c0d084e01a42df85b51af2357c71b8dd30caa485401b4d79935a32026b4c7970f22387a606c9ad084e1e5c3c88dfd0cc635a46068e009ad337f46fa84270f2e16fc2da87931ad21c443898e050d021c3c15dc2bb099135a63c58dfd0cc637d44d687970f2a085c340864f1ad235e424d8727148135a64288dfc99031e5c3c886691901357e06e84c89ab71a042744c8185221b9a01bc03722bd303636f871f09d1302607c8d808f17109c27444098d061e2a004c1a30a6200241b94197832e1022414c17f10512fd66068c090e922f92414cc0517fa1f5c60146d59ba61d8c1cb839d1bca0d3412c832517e90ade3cb8793056e35a233bc04b0ced024612c809080d310fc03486d5125e20a46408449088a37d2640cd610882356a414c069087e1b544978c811abe37c42278e088dab20a421f85b5135a02dc7fc888d0d021a7c36a8d82935b16fc2d684b3005612c2414c069190202ee8b28d66800b07640cc80bb000a43944144069935a01a42da8c810b7e13224d6c041190210fc05089ad07f218e43208235087e0e3c1ce8df91b2246e4771ce0f1bfa110471049ad887e0104050838f073a26b48c19177016926b621f8041230a008c0508c81071e0e7410b8df9115e06fc7718ed7135a08ba771c5bf07423b8c8c2c041087e0e742dd8217005245e48c1c43f190237e405b82c50d3e38ac7108e0b888e383a6fccdf92306382c2208e1ca30711342218e089bf337c46fa84471bf145e68e088af021945de8e48d90990332048b6843f1bfa45be497915d8b7e16b401c8f4b096d364645781bf062932068b6915d1ace01048b786690cda38f471b843f00de028420085bf071e0e5c2d6839d1c4212c422684971c56470445781bf11b636ac1a78d9f1b223794720832705de32028b7d16d22ba359c21f806f00820fec1d085bf073a16ec10b82331c42113471591c1115e04340148ed71dc545b610b8663121d440e3cb879507f6440a0a1c523028545a63ca879322d135f63ca87931af945a6347854d0f05459e8ae8dfca2cb4594707478b8f2a1e4c3c187850a5e0c743c55165889238823c5c78b0cfd243e3cb879507f6243a8b1c3fb1c5d457e24e9134a2bb113c71047578a2e1d5a8abce07088a35d2682c7950f26341249dc51b0ead03fe07f893b22ab45540fc81f3164545565cb81ff15e1373e6e780671c11454630d9182a15f) (ReplayFast.packedGroup 6 0x470c6d78193010d143e6ba8c6322ae4774719430780121e541c78791073a0c1a204c0091b921e543c882df05da376473043078cbe0c1c6ec4339888e389a103c6330f0500f67228019040e37bc0048dc90f2e1e541c785ad0f220e742dd803d1bba09544e783a10672398c341864f0cbe43643308e610a462fd219ccddd1bde0ce470d83a10812398a1d0c397073a1d8c1a6912e807b03e401e83a0867337bc1cb839d0a1e236c6d7834f1cc60c9c5f742079c4e37bc0048dc90b7e0e5c2d6839d0672377412a8e45040e381c22684411c66386c28788db03de36bc1a78e631caa12c4193849717e1081e71383391c8a37bc0048dc91bba09542df85ad0a42081c71984471c3607bc07c84b6840f19846f780091b920e3c1cb839d040e47244168ac10622272c6d7834f1cc60c9c5f043399e4a39142df85b5067110a60048dc90c8e37bc722825b04aa35d46ee806d007a03e44578429074238cc7038659889a389a323c019001237243cb87950c8e35d412b8e451bba0864343864f0cc219567038e270c97113c07146478b7e16d489586528743395471380091b920e842df838f0b5a12dc6c3829d093609dc6224331896e0cc4878464187320e2c188443f887e426458281f516c118f63c887930fe5031e110827c8183006406080c68c7300640618e848be73ce473781851cf913765558beb06ce300226dca93154a07d454344bb802a46ba22dcd250fbe3362100c20108b63c0424b8efa88b7126c24e903a840341c47848499208d05061008bab02822cc221fc43f03ee07f4580443f95ca080c5ad43fb87523b7a00cc01907f50ff6201904087f7297451381fd13850fe646e88ca87db18043e443738fe6469a199c9210dcd0c167628257201108161ee8fda8033006425d40b9819a12ca00cc0b914ba08142f091a70e52006208ac5d109ca045478b4205840a289a10ac7d311c508164cd81f51385068e07b80e0817308140d180b9042a1f7c1998831100e3cdc51e421580320c141f68215066700643818333034617cc37583f912ae233c30983730ace116a1fccf9d134a1f021b9c6130c7a038a199c2050666134c071801907f60fe404f872708e50cce05c895c860f24ec1884215944e1f7c53f40b987fa0fe405c90bf2249068e00c830514fd034e76e8f9c81731c8c00cc0b9042a10fc00c865509ba3f7c06984db0caa162c07181a309aa262c4d981f51425068e4ca8a1f03ea26f2069c6470c721b7c2ee86628033085400c8a5d0c0e1a54892401994ba191c31c801903461b8406986de834702e410a87b907fa0fe485f8306817308543c9843f0ace0ff41fc80b90c9619640d18a5d003225ac0e88d0b06e643042f78333019612e2199c9110b96184c47e894112ba0ccc25381fd13b50dce6858911040a25ac2f585e712ba25844e141a38c8218e432a8601034613742c586970c3e17741b990748347177c0d1838d21bd196632580b9042a10fc3e286590c2e261c00c46598f2643040e880031f4a0dcc3f580188c9702e432386390dc2192c37183fd07f2196452e84b30196449232ccfdf0429192e323863912de1b8a1b9c64b14e227b435d8a4a8173085405c8655130e29744b583728caf14cc28d8d0086e70fe482180d30c8e18e4303869501921b7c7839081093a291a05cc01914d6085421f87931fbe190431c83fb07f213742c586570d2e038c05c837320f5195e32b8a7889bb196433b897a8347177c0d142bb819a43ca10ac2150c82191c38783fb07fa0fe407688b3099212cc2ff80cb0031085632086470e1e0fec1fe82150bfe0aea10ac2150c8218e434c4215842a29741fd83f901c61c541024215914e137452e89ab042a1fc483d49ab89b2134c52049a99592414a453c9a90bfe180c2d3843f0032191c31c83c711da340437187b7114e44524d4c6410c8e1c3c1fd83fd057506460c88d64930f1f1434a87fa81a70ff41fc85eb01a612ca4b7c5e90dc125ae51387e714d50816102896f12d50816102913e92c317242fa81fd0c26129c50b88fd13b62504247857513f1257650981fd136524464e381fd145922ae3f28a9e914f42e40f18fca815702ac4f143ed8b96172451683ed1425210e3688d0a9063172c2e48a4a860b0fec1fe86070609201e2e685c913152016299872f0f6d1b4e1e286d287db17a41f6478ba03a3a72395c6070ff1079e1e381e68e2b027c23946f98bd63f0236ac3af1c991b0e1da90c50ae91a563c881d10bda430233bc659135607fc4b04673863206f4189466f9c0e110471346638c8e18e41fe83f9096212cc14b86e088b70fec1fc845a87db0ff41fc83ec8cb319644b581f3130d19660fc81f512b910fe31c843f0c821a6232bc7e3144d19560e885e10345192e3258a410d7e2792325c6b70d72277a21fc43f07f60fe42378a38887f10fc31ec3fb0c7a192c221844d20b5192e1fd83f92066111c81e443f887e190431c83fb0c961a7482f464b887e190431c869d07f241bc22090448c7b10fc3209148845300ec11444dd8c8e190431c864b09ba22c453087d514c9137626e87db0fae29c226eca730fc22a0a26dc5dd1f4912ee2ff880488d717fc2e14215887e190431c86968427084c10a880688b7027c23843738c2e1854860436d90862374281430794fe0fec1fe8a4709ae181c53583058dfe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x370c6b3825b00b200c470781a523d500ee0718d67007602ec8b38219220637946d5819300ae00246e1803104b619ac71e80df10b6470c043403b9ace00ec28f854f1c56038c2298e20807700246e18d670062379412d87911c1e016c05d803b0306023440c90dd21f6037c71e80551bfa196c029920680ab00243ca838f0f220e743ba866b06221d6201dc0bb1ace00ec0048dc31bca0e3c1ce806300aa1dd41898e3d05da2ae402681490356146471540558012370c6f2838f073a0c4402a40638012370c6f2838f154e040c02ac19f1b3d00ee7d080e280430194010803b00aa3c94431807700863b8c07140558012370c6f28dd304aa46fc00a803f0086367c6fe82eb00aa215442c890522662224031817d01063904047832500ce024470790af1c55020e297833d0aa2383c71584430cfd018e6f280091b86374c12a8397073a0c741a68539067a383a01dc0210012370c0328de5071e0e5c1ce8dab01060b7c18983110eea00fc6fe88630cb600ec1a58dd304aa018c1138855120a023c4798e411afa383a041cdab004200246e180651bca16fc1cb85ad073a020c17682eb1c7a367c3ba803f1bfa218c1a58dd3064603dc07c8e211b1e360425981e909322e12041c02100ca022c7928082811736ac6f28397073a0d2c6e98323031e2ada010c0651c4200246e18de5071e16d42d6839d004206b40da83111b3e4294715861b05d6183458a81d918110086010808b0e52050a045c5b501c636ac0328e210012370c6f2838f0b5a0e740568dfd01b238ac30d81c50c1a1dd41898e3d05da022c5bc40d980ca16d407180ad1c4200246e18de50b7e0e3c2d6839d03760c446cf90a505d607ac2b38dab00fe37941cb87910f260e7421388db08ae39041a788bf11820c9c854894116e232246418c87161e3e74389895e815b36ac71080091b8637941c78397073a10042268ee31c56236c0dd8e41069e0c446cf832705d62dc4045c1e901ee363a032c0e3004200f405680d900120e3c1ce8dc31c42374c03281430176359c8b4844f04ae00c47208dfd011604f46d581b70a9e14748ac40659c4216fc2da85ad0f221e4c715844d08a6382c6fe8d6700de010c30d8064828716fc2da80a280cb1fdc329872f01f2019209ec7950f2219ac3ab40d98e5218f2056c02101061ca415b40a596262272041c4e900ef1ffc86a4065896e16b42dd90a280a7089c2798172807b3f4c010c02100a619546ba402180ee391401e8021001237242da85ad0b7619845608065066e1a1c6ee82571aea20b40df813c80cb006401e8e1b1c8a01dc01086611582398c33d84291b4a00246e487970f2a16d42dd8e330ab614c40528065146222e4327831b0d0e377412b80671aea010c4298daf0652020a052ce33007a0ce470d40779816391401e8e1b004216d42dd80770d063414052833f0aba0cdc3374077981600f470d85b50b7601dc2ad85650cde20b4056407780ee3072056cd750892389a03bce450a5e029403b8e62814b1e543c986830f0501de722803d1c36302c2988e331c4e13a42208681066e381a032c67f085a377403285371b5d014e01e85bf0b6a07aa01ece45007a10a46d280091b920e3c2d6839d0b761a148dc8e6106320bc40298e070a5613fc6524053803236940048dc91cc20bc41ce838f06321e5c3ca85ad0b76198419b864f1c66149c27e89fc807b00f47198053014a3912029ce2700a6381c0568c07092e01dc72a40ad8b7e16b4258807783de3912029ce451c0e014c6ba844f1c4d014e3428e07007a38cc0048dc9071e16b41ce85bb00de22bc8dc8da5063239842958166807b00f47038659003200f472286850f2e1e540298a350c9d014e70385670b5a16ec32f81431cc100f68f28e44804339146f780091b9200f46ba825b071e0e740298e33035601dc73180211cc20c4c1768737193a280c2968195089637747038e1b0cc2440a010c01900ee398c01e8d751bde014c71981ab0012372412d80310f2e1e5432f80210c9e243c3438e1b01b23772010c0771cc600f46ba8def00a638cc0d580210012372410c8ddd064a14b450482eb08a236943ba8e0680ef008468240538042014c6828e6280a700646f78409004200f400487970f2a0e3c1ce8307062632746428a03064a0c9c6ee8daf0d0e45043278e1b0cc2455a010ce4500a6086403b8e1b22061a4c0108def0012372401e8d7504b600c41cb839d0cbe19847308e0701be216c869855f1c6618a48a0834e80ef006402982190f2e1e547228687015a193a029c31d1bde00246e4803d1aea096c01883970f260e746ee834d06960cf470d853910be219487d91c301be16f47308e330aa20922010cdef0012372401e8d7504b600c41cb8793073a014c18e8077004237741a5817500f2386c29c885f21f6037c7308249905e3912010c0530f2e1e5403d82491c36008472280ad9bde00246e4803d1aea096c1c7839d0cbe198486c8e6122ae0bb45f24077872e0e741a68077069d014e6f780091b9200f46ba825b0b6a16ec029807b00ee386c6d780ad1cc61594193853b17e502b63ca87930d21014e0298e631a0a3912029cddd00a637bc0048dc9007a35d412d8031064a023c42f886521f622ec06f8e610c8e01e470d850f0159191e6f780091b9200f46ba825b00623774029808f10ca) (ReplayFast.packedGroup 6 0x194c0a88201079620b41f780a5113a27144a087c48403286450785bd040115e6321801f0a6e082442285a28a8f1024394873113aa086410b86771d0e03ec2a380cb0af208222a3c0af0e5e0b1431d80170c9a009406a85470d562f9c68087ff02661d722a3c2c5058620644f58547105a02944e289b10f8a1afc21440a587a207f41f78a3f014a297a416c99f03fa27822a3c2c513d60b0c3f6854707de22744a08a7514863d044f3481993de27645148a0f04c60ee435f91991e811ffe397875797ce0dea204ca23103220b440c8a2301ea03dc10c821710021ffc3ab8fa31d16201412c84091f691d5e07a80f710021ffc40c82c504321d5c80690011dde20c613b849b13b91d5e07a80f710021ffc40c8a2304ae09543ab8e691d6e3b2c417c49b081120b64ce864703fa3dbc4e9481993aa1cc43978a2301ea03dc16282c30432085c33b8e870ffe205c4f58409103227144d18e430f89206632486430c7619340fe81f503f220b445b897f10322592204c9b103fa07d40fc8a3f132e25b47e38408905b0eac1e881fd03ea07e41f7889d12823d0452f899712ee20662f08dbf1b71205e78e88079242082239ac3b91e821afc39a4805801a3ba424d8fec9003086410b872f0e5a0c161828fe88fff15dc42087f18bd608223e2c9b11e82267a3e0c21904360f946ac47b58f6a28743f08a288f6b1f943f38a6c8f2f1e4c3c2c1d10786432a3bec2191d8a3a547368727054a3b323abc219042e3a1c3988ea089d313a4531434f869e288a3a9c6ff13a11d0e1de87fc8e330f0c0e887f70f26062c86542f7928a252c43f881505ed0cde10d821707860a72196c337065a2862274c4e9145e1f5c5144715816e012c29447058bd21eda381cb491f7e1f22357c22b028514d63d281868a37340425b851b0a691aae1e390ea89b7300457f81f516b101a626d86ab15c601a45a746ab83e607e457c40d18bd60342353c35b1391115e2ed8456864f1fa4193469780123722088c7e102211a561d88d1884eb09dc13a4691839e3e621cdcff721fd0b4e1cd82d28d130a44874467f856a37aa078c3e301e102b632180ac8cf70ee44ad413b8de604ea33bc3571d0d02ee1f180ba8cdf068441981d503a610e40608029083644c216cc2d90e85198e3f487b48cb70f445ee405b8fd6016a32cc7911c4512c62588a228caf10f426546558b16449a327c2cb112d157e4ce81fd03f2274c2af89628c8f27344be81f5133918b62c586208a6f14dc4b48982842b288c53387e7042a29622deca150ae228322ddc3c70bda20121adc35b13ee0d7c4fa45b58afe449a2afc63b0c9a402c769454787a60f3c4f9419d8bee182a0c5c3870436085c0c5829d019214ea0c5c2970abe192432188f1003e132c483854701f6062c2da809f087a21140ce45b58996005c00f80ff0142118c69645a3813e10f22afc38701ea086c10b829d0a8e14ee29d89968a8f192431d88ed108e1b7a29dc53b1445143e23f80270c9a43cc2ff917f0536131c286854709e10d3e1a78a7a8797086410e83cb0696143a2aec219043a1e040b883548ab7135407145518c861934559905713c514de29b89708a7707d44df45398b1610f229bc1ff132d14c62bf86208a5b1f7c53d451d8b9622aa287c3d1079a269a274c7e50fbe2a0225bc7eb0a6512c653a87e314cd0cb61968a5883cf17b40f344858a9a132a22fc7d50b29115e2c286ae885b190c31d8698834f29d40d38a0283530da44b841a78e92293a0cec9b7131d066e0cd819d034e06a4737419b885a3a6c0cd8e76885b06940cc8f4c8853251c4a58873102a37441c083ee88271afc84d4409a2fe449c2f0898886531da41944401880210247ac844f1ea1102622284491ea510067398e71088239d21adc35b06ca281a1d0c1d10f220f1c865439d8c860864326821d06960d441f18782872f1cbc4f1434f8fb229d219cc9fb0e9228ea19bca23065b1f9453a432985960cb2193c6c5064e1f3c2d385b321be0e2c3554327870e0e4c86f85ab0d55023e0479116864b1df40f5431b80e201e445943138c0610c48ce43078f1a174443d42eb8942168c28142939ca62242136c2211e6109261268e86844f1df43bb805683df10c488341eb8c0a1f2202dc6010bbe1f3402d87ce813b1c243828056812f027404b802883571b7c370829721e1016e34490df0d4e016a0cfc4b507fe0032068c41301a212ca0cac5dd0c3d064e30384850e0a13320bec049100210940b9c66b0f6d006600c914282cf006440b414d803243220a1c019135d04f600c888282570064474412780322432078c0191c19037e00c8da281b3006431640bb8032358a056c01901e1024600c826c811f006438c408d8032049a045c0191f1d021e00c8fce810700643a94077803204aa033c0191dad019600c8ee480c700648b8405b8032053202bc0190c9d00a600c802880ab010c037845f087a158c0d0842080a71fbc32b8a96807b174478b403b8086107a018c895069e092a010c03d0012370c0328de50042359c12d80310076374c02c805301760154720808f10be43ec06f8e3d1c42114c2278e2b027a37f202ac795072e1e4c1ce833d0d1e0d2c3c2405380ca008401d8dd3001237946e18d6704b60e5c1ce83a11c82014c19e8dab06960a4a029c0651bca008401d8dd30012)) (q (ReplayFast.packedGroup 6 0x9401a87d30c76005c3968723003e1b4466484210bca009c4f183870f66154428b8431099603dc23a4027802e0244012801f199200d43e9863b0da2108422b8178803f024439182c5004a00d43e986490c761b9c25684af003e469c274401f88fe007c013864d0f26181c4f18ab30ea6131c1ca842b0aaa01542544091806a02441968167012200d43e9818b02f305e45114091804a00d43e9863b002e188c8d34025806a1f4c00f809102ce00940d0834f0dfe2acc39991a70c4218a48be41a1804a0cb401a402581220b5401a87d30122059c68582c5002e009406a88168317190c31d86ff13c61ccc1c390df22fa1544218869c82f314b452c4167806a04fe10a84b10069024604882c5006a1924321863b0c9a08540bc86df0f6a17745118a5f0fc622c2048c9d5012204fc0b34179806a192431d82150355059e07c80af0d5a00d43e986490c76086400b8027042e009437182e50dce03541618f1d0cee3a1c68085bb1ade043c47b87451fba183c50c89e113e227fc59683eb04d9024601a87d301223d943f890f08123192431d86e3102e1b9a02ac41109e101064d4907a806b00d402080911ede27344ce81fd13a5010602a8041027f032c07a8209035214da020c6430c92059c4788395027e01542f4884121e21e4423f8041003e143c0bc8411034210f439584c682f311fc31d8017004e19342118d5109e21cac14d4167827e01542f490f10c76005c1d082090a6e45fc2c58587084504fe01a8041027e062c32387970fe504fe02a80350082192431d86e10c8e02960658ace80ab010402a80910fe61e4c052818b0f09029602080550fe6029402082c6814b03b43e04055808200d402a80910d560f1c2af89cc812300d432340558c9218ec36f86e30f22062c3c28646806b04fc07c80f7008202442db81d1074620cc01a833700aa090c3aa89b1131207d450740918082029409f816701f203dc321863b002e193410e821702f20b1c0d387911242080404883c10f561ea43d388410436449c34c8537013e21142c381b503761084070839d0d4e3d3c527902909fe0bc44c08ef084370294020813f02f2069c07c8806840303dc0bc82c70f82192432188f10ff2132c4838643002e007c69684630142211421e41a7827e03dc02082c70f821fcc0524179843608740c586590fe603dc114853a82cf04fc07c80f7014a0104321863b0c9a08740d382010f261f040bc82c706660cdc0b380f70f8205e4321801f0ff60dec1ba809f037e157421e88a8866f086c10b838d1cb10cce3f582088403029409f80f7008219243218017003e1fe43f987910bbe449c0df80a106f6118c1e08833099623c486541a7924208a43f9413f814a010409f853b034e03b41008919058d08a63c987c102f21e14163420181da248438c82c6834f010405280fb027f086400b821d042e009407a842d081a3a1c09f82090a6e17fc0d381a901aa18f48ed41a98bfe190c00f917f233a160429c41a781ea19243218017004a062c478920901a904fe07a86490c76193406480cb058e1b8c3e087f30d560e846808be70eba0f8409f417983160b1a052c0410c8618ec10c821702f203e405241798082190c31d8219042e02940bc81a701ee211c0d44179834e0104324863b04521b7c476820102f10c2e5d08ffb1f6a095c7504229834e085c19b80410c8618ec10c80a5040303dc0d4c643003e082429b91a70c42027c45985810879069e02086430c76069c07b80f90d3206a4324863b04023d9411480550f2216b437088408453192431d85a71082201c37042018c9218ec371830a80ab190c31d919d0402210425a85af00a9080632486430c761b8401a85e900aa43c20d4c217085a3fa20d3c04102f3190c31d8219042e029634c83048083086416182c50812275402080a502f2069c05780f91ede20046858819105a06a43be8263045208044d881fd147d08a652f81fd1389080635f873504ae40320d4c9a303fa27c20d3c40901f6010405289d502f208046858409058a18ec00b864d042e0ccc39381a90bce22cc21281a704521d7c18588051fe20ce4524430ba0f63c3c41890928453005c00f821705be254c1df80a103be10c4231830b01c241ec787909320a6421484a849b04ee13e411441a78432005c00f82172056069c4a980a10862038412a9008834f18ec326875f034e42520d4c219043a07940f08387077e0f2c815835b069606b40d4919e879707941df916103c10cce321863b099624543994201858a192431d833282f302940e889d50812190c31d847f019617ac42084b30e46200488c80550995029605280411eca0822052c2c5002e009406a8201014a0094162801701aa08040bc8996840301044ea84090432085c7778ee904ae3c3c7348727120e15e42654179804a0b1400b80d500822754204821702f2241c3938723040220140fa89b08403080412a907b212620bc8154201843240220bcc041234e0822052c9d9130602cc50740418a8e03e420487290996241c4ea8219003e009c10e857903ca07841c383bf00820d5c1ad834d069615640d681788083102439489070a8e007c26580f90af20784020912703ca0efc1d391190c76190c0e88055102e1cbc420883f058a005c013864d014a027c48187590a45029600f80410c86005c21e80a11076) (ReplayFast.packedGroup 6 0x351a192c7090649167667987e119f116662cc87d70fb633d22ccccf70fc233f22bcccfb0fb633ca237c46f008611d21f4c60507d10e6e20e866b073515ce304848c8ad717a40a645518aa22f3a2a5c4bd0a9515960e98d928abf010c02681c28abb11fc263849501391566026814a8aab2234728829c8aa7198421245479e3e1592114c547045232ea2a8c50d1771151e1148abf06ce321229ecc9519f21d2466f453b89a640ea29bc53702a114e62d489428a6f33fc358452d85a20d521eec3d307ba317a126c24d1d8914260b785088a3719b43ae45178b8e17245d3450f8e922e9a286c74916f9142e26991228a1305ac0144149803a00440a445078c6e334a27cc58b1dc1033e1e180ce8967465c47c44b1896212ca055c3e5015513c6142828d074913b635b86b91895047e010811e89d3174471a44238f2a4432208c10d005100f62088422801f00f400744b7807a224a259c03d0c6112c601e8808823f143408f44af8aee394487944ad8ba21d243d144a98fda278a250c32f100636e2240c9410f1a38d489b859d0d29115e2cf8502886f229485d8216885b390c34d4411802a13c2204c1a91da10fde05783f58d5a21021f9c7e90e82278a1f8c3e30ef21f42193c0b31e910c4e37b832681a317ac0e8847f0c060c4c06885c301ce03ac27680288423084474343cb87961a621f5c43708e10f2e32f865d0d550e8e02491728743451c2844391826221744a981a902de024c0e1438d8fd2342c36286cd074500f601e89c103fa28921bece431e81005e076801686b705a40b681a8867314048a38552866f0f1c2f6817d03ce01340ee84250cce1aaa174c06f1f8900f601e8a5a83af12841fc8502829f120402b403d944a075c52285dd029e29f4300861b071a053c53e860103ae29142ee861f0fa63f7c53b856707ee1be4180810f077e281401e8a5108ca0cda0a7c1d7148a0fdc1748567029e1be47f58301021e29dc1df87d9140a00f41c88337866e27020a7c2e90ace1e3c1f883f707e60fd44cc81cd06b616041c88a530ba617dc2d288dd101e140c280853f0a7a043c08c8745029e1d8c3b48a0514160b441b8913a866f07e44b942e983ae45fc52241d785d229a40eb83391a19075e0eb85db0672449a0ebc33714a20e342f081d7146e15cc2b58973108a294a19bca7d0f1e0ba419b8a4d137617ec1be81f513250df61f885cf07ee0fd40e7889111b2140c08785010bc218946808a010e9229ba19bc339066e26d40fa917b13190cde2e78a7d0f1e0ce41f883f707ea27040e785fb1122236449f8503021e0cdc2f0837d14ee1f642ba862514090df62f081cf03ae0fc41fb83f50fde0f1c299874506fa14046fb88d9112217bc30c4339867229f41c6813f07410e8e0d58ab287430ba45344339867216042bd8a5105d229a42fe835b1232173c8cd89c10f1e0fdc1fa81cf0bf607e4448897912ce24fc3ec8f4086731e3c2b381d707e20fdc1fa8a530bee0ce42c98a510b9e27040e781f51122266446c900b0a02140c502810f0e92340453b433985d229a41e9858712e607fc4cc83390de6014c48c8a77185e27a43ec90c51e810e7620f841d002243f21adc35b13310ba64e0839d05d2173c2ef81f9224e25cc1c8c58714a10ba64e081cf05d217ec1ce878f07e20fdc1fa8891118e0e4425080af12420cda1cec9c1066e0ba43dc8711072b1fcc7b742e987220ba453b8391071a0e541ce851b14f90e7653e83c703ae0fc425b87eb06fa410a1caca7d071a18043e98d0b0d5a14cc3a28391072a17841f883f707ea173c24f88cb11ba14042b3861c872b146c52842e987e20fd4174439183ae156a1c6c33713810dde1f2805a83af075c4e0436f8afe16d4310835d8bbe1fca174c3af0baa1adc3f182e886b707fc4b942e985d21a6a1a7c2d106e20dda19cc36b13ad075e0eb8a24866f07d44cc43339aa21f0c8d641d783ea075c89385e113310c1e04f80fa85e31adc4af41d78b1625cc2bf856707e20fdc17886f114a607e41838333067229f40eb89850ba6044c28141d783f20fc41fb81d7096e1d1419b8500867317e40fc81cf07ee0fd43c7887b03e60cde2e78a111fd62612199c58514a10c1e2bf858505e2294c2fc81f914a2073c1fb83f5060e28aa178c57f05e217e452942f191c2159c1788a52865b0f8c02d42f187ee0fcc0aa853e85cb141c2cc850a85ab181c54442ab9b2a0aac3f287df1a910aae6ca8cf90fae33ea14dd02b04db3b1412c9008849b414c222906a8487468c26e422984520d741b08c9484532af41ac8ac2844f01d4491421d8bbe1eda10dc123035108666548d2b0e9234f210bc3ab07dd085613590f684130e4486642018bfe1bd200bc0170cdd023e00b808e812f005c04b409d802e02720d5c017044d016e00b805a8353005c31c40c1802e030200cc0170031053600b814c8257005c0954127802e049a0d3c01722c503c600b80f081bf005c06f40d9802e036205dc0170175023600b808c8117005c0454087802e021a041c017010501de00b807680cf005c0334065802e01920d0c01711e9015e00b80568053005c014418b86de1eca0bcc3e507c609320b3c5e10c3504fe2f0862e81230f7415540558b0e00da01acfe1200a095c75e40278e621cb46854025877e0c0200fc6e30d55005e01a813f0122))) (q (q (ReplayFast.packedGroup 6 0x7d459f464987a6192460f43f99a7222b41fc8c508bf717ec3dc8599058e1b440fa86fc8da317ec1e982a3091e17143a583af0d6e13ac69986d118b91d2e1e98c7b184632ac7d390a707f51d1e07580288dfb2d0c58583af09d50ace676811d056602b2193c39516810ace15983268dcf0f4c4514327978a07d43dc87f9064d1b461b28bde8cf70b2c1ac88968cd307d45a040918dda098c4378091015e3122167c7f9059d18a626280fa849318cc334865d0491047608e8cec8b6b03d4483454d84d2295208ec0ad023a15342da86291a6d1926816848f1a52329c323c3650d8518a635b8d3c831306245a245b5978a1d2c1e88d3d075e175469984a903ea2d042478ca88a9b047405688ad0a9a350469d8599075e175434d894b102a2f2461283af07a207d469983fb168a0d5c1af8cad0982333a1fcc1cf04c60f3c2ea878d075608dc71a873503ea24fc4a38b3f02c621cc1708b2d07f2329a2a6c11d091a0b1a2a3c093005113061688dc489531e74610448583ea2d0a1fcc0af12a5088e303822287cb098c254411d823a0ace1ca82b285bb03ac71d42b391da2d02111c3e32212088c32487d0823b34dc16380ad072a04720c4c1f51791047669f8c5316821aec0c4870d01da0f944908d011e6e0acc057821b10ea03a444c80e3023a34aa159c79103a217b44908d0121720f1c05781231ba209841d282bf05660b721cac1f51789047626a811c824b049409a8028864f2d04172c5ed21723cdc167cd0b15a214ca133c2671da9090e18b87a50875057661e80b316450566218917d0b69045e1fc82e4815b02b4561400f90921afc05984e50bf20eec3c685d7039a363413f84c10e8e21b4438884b112223746d881f108fa140c0ac815d022e0b3c00740ad815a2b320bac9071f8a22ca056c0ad058a02b40ba8ad884531afc1938f4082eb05d41618ab482eb09d478e848502ea2b7c2f0824301d61d441148237155d090e2f091271ede3c742428adf0bfe090c37987510c4a0e542c987291a2512163e98f6f04e905d60ba8274864f1bf44a34175864e2b842f0848502ea03ac3a8878f0a9a2af20bac4850bc2449c7b7832715c20f3c2ff82430de61d4431283950b26344c0ba84390dd6151c3b187bd12a225047a08aae84872abc12182368a9b0ebc1e78aaf1542098c11b8f41039e12a639a8f9b127d121678e8ade872b1ca433e43279e3a1fb43178d0d09521bfc559890707c645f4075854d0c521e2441286e70e6502b656c832701590cce2da857f0b5216ac1998620864f2b0c48c8274815b2b3456e8ac3015a09d61ca8aa0815b02b456c8aa10f32191c13a8aaf07a217541ec894b102a1f8c10b81cf0bc21e642ff8f6f0fe62ad407684850e1a2b5426685f908f2223c2728ad30de6090a13acadd158617541ec894710e60ebc3cc864704ea0e5454a832715090e560fa8a8e84eb2a840e787990c8e2abc2f087e3075e17541ec894b102a44e44a38873079e3d2433d80af04ea07941df8abc815b2b3456c875f0f7202b45628aa303ea0e5454840ad95ba2b645618aa1155e07d4547875f151a2ad449080bd015e34047d483c703a2177c2ff91270ef20d5c1218129015a2aac1af8abf05a20f846d486d08ef303b41d587dd07a60fbc44d889d215223947ce86eb0ef22af437987510cfa344c2c947798d76031c555475f95c23f7c56f405b8782016a3acc2610d4d1d461df8625025206a40f2467d899a132c2438435024d03a6074870d0cf91d0681e906f08a23ac2342c4770d0a11c2242c70d0312449c07684848e7b17541ec463b8c76336239cc4990a050fce110893281170f1c2f687e90dfe0fcc86f8ab30e72022c34784cb0e5703d44904725884e14fa320c2850c8109ae13586a68e330ea41108dd507060bca0f3c3b106d20884063827b015e0e0c0f34709a1a232ea37bc4fb17151bd6110827a8dc31aec67a46d18106372a362cb630d7e2f32355c4a7179d1a9e1f0915a8d2b135c5e541e79c06079a2bcc6090af2295c3f38d4489bb1374346c369233d19de5ac822116c919be35d84d7094a21d47a442a987aa0aa2252c5c9119e22642524653a0da038a2abc6bb0aad1936497824c8c931a3448b46478d6e1aec55846438d6e1aec5b344eb8faa3c42129c72504a510de02684ea88131f8c21b4407802a10221ecc7e3080d015e3f48056822b15b408a432987b20ca231ec59d1b3916662cc912084eb1e3413a4429875610a2002c02d00090ca60ab832889630f3c1e88b6a86270f3c1e88b6e83571fa418983c10962020c2d487b10d9a022c0d588d28c771f9469145478c06151a258c3c101061eca203c6b71c691016203840509610df665e8f41186d09be1d59138846f0ebc1be405795661ddc02b404b891209ba023c2370096011c0f345a38a12168a176c2ed1d1d18e604681c880c70e6408680628c63181454e462388ea11c433090d68c3b037449446199e4a35fa292c5250ea210822f7c26721ed13ae7a287750f6d0b6627582d88b8f10c445942d98ef60b622dec0150e7916ee00685bb1d32095c7fa45bb84b63a22270c00d203e09547ff42658c661382129d18104c904160e981048497094c7dc8b4904963efc40545a59ca243c202bc3130356015c37d81ea8b47160c0f7459d8b3a1f9c3f28d428b3316643f387df0fca) (ReplayFast.packedGroup 6 0x1e3c35f81cf110a09ec1718873024100b61628c5300da0b14161802d0dfa0ab41ab84b10a5618a47cb8c2f07de227c434807f0442097a016c35705860b14388806d055a01cc398872d0e4e083436b84b10a5618a47cb8c2f07de227444f88e510d20dd418e837b0306314c110800d1d16097411c802d0892113c7e691e51f8500b61108fed1d163fbc7d184e300b219e446888d7120a20841228089005a3622039c2c3058a01b4039856b0dfa0ab41ab84b10a5618a47cb8c2f07de227447287f50e66037407d80af1a36314c15085e68c5330f411086568ad701cc162806d0dfa15ac1ff91a10c51195e61e865719ad18a615687f50c511c5615e8eb88c530104399862901c515ae15682c505860d5c37e806d0fea15aa271c2ad04420034271849b05411bf603686d7855a0aaa314c62908e501ce16182c5055a1c8c7eb86d721aa093c03984ca8daf0ab416288370e5e0d5c161806d055615aa368c389173d1b3600a80110301179e7a480c718b915ae182852b98462f5c5fe8c13046e2f7a267d00704ae3b0212cd0251fc209548024193a04a401412c8ebc80db01b40c980030306379c156863d0ff60dec2689155205e0324372419380da03e407a82ad058a0b0c8d08193184232a468d82d50e5a1c9c366879d081e314c11086bf1e323ebc7ca82a518f50b5674386ff0d99064e1ba83e30a56064a150c3b10bcd064e03682c5058603e407a82a10dfe0ab40578357184232a468d837507c646843c987330fa6064c36682d5099e10342b5918d074e314c2f3c2210d7e33bc63d826f219e36222b5cfe104420da462a8c4d187a17541da83d11a650af63a0844d08a63a8a036c2bd0006060c03682ad03d61fec31e837b205e13461b384d10d6e2eac0fc8cd686cf33ac0fc8bc283d707ac1b38bfc89a333bc0fc8bc687f315ac1b481f91cae30f21b4c3f916c10af603682c506d20af41068c211952314c2f38d1a857b0da416182c500da0ab437f87330fa63084654879d09a20ffc11882bd045e08fc51986332052086438a80e501fe07042be858901c644143c544d18f3a034c2f38c5281a70ab45d58cd701a61342366d0d50c3a132a2f3c79d04420acc76c436986ea0f8c1b4852b8e62278a1b4c37507c60d5c16182c500da1e4c15689e305aa1f4c1bd8c21096214ac07d8369043e0ffc118823f0c6a1dac0698755231a0f2454d81e10432171462985e70caf31ac677864984c61cd22f3cd3d0e6a0e0436a452b8dfe027c04980f715f6132a258ccab1866328462e823719210da606984ab06d1034e68e8cd7028212c436180d286d320d4006406d80da0da41628529872e000a244c09b012a00a21cbc18306f50da6156806d0dca0a861ba83e3072d01b6156806d058a000c132818302f107ae1b4836b192105e63fd863d1bce483c815406d855a1b947eb8179015a0ab439182c30e5a1cbc0f58c21106e0a84127807300da03ea150ce8722aa15ac2f381e5070e3a3425581a283d71ba410c8de7205105e632482a1055a1b9441b872f0e5a0b0c3918fd7184212240bc8e87013e02640498f450a5607ac2be86d70a5114ae07b865689131f3c3e585b10b4e122404f80991e8a1b5c2954649855a1b9439686e90d9a0f8c32446cd855a0e5c3724489906e1b42150c2ad0dca1cbc391872d05861b3415686e5106e1cb47eb8c2105420e4c0bc8e87012603dc0dd808d21ee12242dc85ab1f910a8637288370e5e1cb416187230f9e1f2c2d885a705421b5e332919285431b4404f81bb05411b3641b82ad1fae1b3486d87cb0f9e169c1568c210da2026404981ad049e19241a5838905ae07940a546d181f6343c74346cd87c6436c324cdf3043240a2018c03106950fae2c183ea8c8b41a48288fd920f10a0e28482828bf7033422c4189831233c22cccdad038115961ff8f46834728cc0d142ad855a0c9c67640c18c061594060431b92ea12d40d087cc855b0c6c7f58183055a33b22b5c3f7192113460fc80ac863733b418d83c706021344056436786ce2fa218dc31b15b113460fc8bc48973027c2c481c88953065c90743d987b23cfa00fc645003d0fe61108b5487ef07e45bc43d987fe20dc25c42799baa0fdc13c436187de44e41e98c7c8687181c0768dc0866312a465440d18c06032c0e8847f01a20cc21a0c6d70ad50c961b086e6863707fc5a04047878e17b47b38046855b0ab41628002857333040af8d08855b000c1618c79072a0ab40568b4115d632a2156cc53055a2d02159c00d09363eb2156c5ed078e429449080af021e0ea41568d0b0a661ab43a28b2d10e221fc2548e4b05f10ab613183a90fa612a4137889d11ca392c13c41ab93c60e1c02bc7e90dfe015c6b986cd0f6104763f483250355034e54d8d148007346c6768bc5023a0acc05683f91a6e0b043dc87f70b321b9445681f516820f4c00183af0baa0f640698d33127e1bac85485130ec60ab44a985b521710ab61ab8df306860ab41f080ed1e660afc0f48f9106b605c40b4834101de0c1c7d9802909a204bc0f040039caa000c6118c5501da3ccc0f48f910bf632ac4a983bf2172030c05e85b506360ae4158813c8bf70f4c1b283fb044240bc44d889d1fda06cc0db90a911ca21f405b8ecb2116144c7b590590e6e1db21fcc11d0f720acc2cc80ad0bf634e463b83f90c92)) (q (ReplayFast.packedGroup 6 0x68e5e781a32005097e13182a6848b17ac05280cb0b49058612281f703fa0582126cb9b0fca2f3a122cb9b004a400a10cc24504322f2c0fe8cf28433182431e87e70431091612681fd177a093412f81fd040618243fd824515e9097e126820303fa068c57a424d99ca086430487fb213a09161df86f30602353442e89530722030c0d48583083e024c071869f047b10e4126421983464272109c4e70c0610c404f8471082a168c243820d81ce13220f5c6031f79068e5758d4c833f0d6c2cc41898b96044426c876e82ff2dbc0fe8c6e82f333942b78cd482c70df465a4161804a2c9a0a7c7e5196104863f28b4a81b71da427d830f0691034e2be863881a317643c683b1016603447a0893f1292058c4098f7081a31afc05982811e8102ee04c81b90821023e3e983e313c618f203fc5750e920464350406d801a20dc0cf4003800633b2016c6ad12e9005e2b180fa80070cc400b8003005a30cc423801716f20f4403682ad19560ebc1f7802d186622744a08003162a24d44af86ad1faa0862016c01716f20f4403682ad19560ebc0168ca70d7234cc2e8807f194501ce76a874701f5005e1568d3d075201b4016800301763e5c00b82c1019a03441b086c3113622748548941011e211c090818903ea3e9c58540178662005c05d8f9700da000c3618072802f000c016806d01763e5c04782c7055a1fdc1d48033087e0d941fd86b908120884361889d1a662ce434b88e50b8a11fc0768017018e02bc1ec40bb81b60b04480800301b6053c036802d055a034436187fb019a02ec31b86330db6034a068c00306ca211c019407381a22d840398c4e81a3000c2f5806d07520fbc44e887d11ca1b0c016808f0d7203441c18480811f307c323808e829f0ea403680031be6215c1f786c3113a250406d80cd108e19a4090cbb515e2178c1fa895e81b700b40018343058d03461d480cb03c2043c1798719182e11941fc8aa8811f2f0c694836703ea2b5c2328b3e80db0ab4016863c80b317ac068402d805a324402c8cad07a60b141568c311bc632ac0018b7900da1ab40478ca30ba20cc4699408f805a000c6488059195a0ab46f182c518622de403686ad07a60cc403fc2ad1956000c69985d9162a11941fb8aba80db02940fa8b14805b33b402c82c300060b141568c2f1f2e00b45eb8b55039e0cc45ef8263055a308c3c6817f0d860d8460b889b113a178c0b188e51282120413c86ad05ce029449a8afc805b0ab41628c2f00b20b0c001836500da0d8444e88e5005a315463d8bc70442098c13c85eb090900b61628c5306ca01647cb806d0d861e3416182ad058a30bc1b0889f10d2227447280030e22122c110802d04c6362424080af0d5a1acc35e819f00fe023c06d8bb4811f073c1098e2d059a137c46a84b680ff08f412e406d8dae01666548c2119da0ab469e8003058a01642b2806d00fe1ca40478c5307c6000c1628365055a30bc110802d079e09bc361889d11ca362405789750fa20fc43bf80d39a5612d48858419029d023e39882c300060dd416a80f70ea501fe50d805906ca0b1403682c3000620e4361807f04420da462781f9155a119421f407f80060b142b283751f6901661b282ad058a30bc03682c300061ab4391872f0d9e1b1c047883907de2274472805918aa0fcc63d405986ca01b415682c5185e0b0c00186cf0e5e1c8c363808f10720fbc44e89410d5a1b0c4af802d00b22d846278b0500e707e42328aac80db30843ce806d0fa60ab403f8cef0f360ab4677878d058631ac1628c3d04c60ec41108b97039e0f6c039838480ff0ab403f82c518aa088403687d3178e286c00182c50d5a159415682c318f631541318c2f1372333416583751b6e0caa044c4cf1fc901fe036879b0f1a1ab43e982c5005a314c50d826304420f3c15682c5185e000c2b28375199636cc708406d8f3a000c16182c5055a01b46778bc718aa31ec617822104c609ec438887f03f207d456d8b430df21194087821905f101b63e982c3058a1e341da806d187a31ac5cb822104c6073c1ed888500e70b2c50d8cb680db1f4c162802d00da314c1108a1b00060b142b283751f5901b63e982c518a6016600186cf0e461b1c04782c5106e1cb41e782c30442098c02c8301070e3a345b681a306ea3a1a02cc3b50f1a391c44282cb171207d458d402d858631e2001c02d00061bf403682ad09a2000c0f582ad0fee14a481785290006060c156826502f100b616182c500da0ab402c87310e5a08340168c2317ae20a45f48c1316aa2f7c32d852b0f1a0ed47a086bf039e098c49f8f9b1fd900b61628059041a1c9c3968731005a0b0c15686fd00e607ac03f80ad04aa022407c8521012644448a790011ffa3bbc24b82771899022618589311afd01ce25884ab1f69016616182c5055a1bf402c8c2317ae2fa46098b5517be196c090852a80b30b14039805918660d9461e405980e60ab4161806d00b232a2039c07301f20b1451986fd005a0b0c15684b109563ed476c872f0566034a039c6fd05860b1403682ad00e602246118bd717d2304c5aa8bdf0cb604863c683b51e82073c1f2408980fe096c3fa8ec480ff195c1b28cab186632843248c5c80e700b403682c505861bf415684b10a5612ac7d581610fea0a6a02cc22107620d9466b8c6b19e233bc5cb8d7704c6) (ReplayFast.packedGroup 6 0xdd2149c53d19be139414942cf838a038c0bc906c81d301ec0748cf8818704cc07280c30a6d075e37287fb02c6422c2be82ce81d30a0c074807b012e42b479b8d01124208f408780af03ae038a141c07b012e3362074c07b050603a467c809f012e42b479b8d0112420cdc10d8027886a009c23940e9812e01ec66c80e919f10b3e374853d213503a6055807b215a3cdc6808921043602bc04b82710c120b3c64a83b119e619bc0748c6e8507038c03d809719b233e403d90ad1e6e3404490810f015e075e0eb8cde850308845fd41c58be217d45ca41638d7e1b8203dc1fd00f62d920a8c13302a207140728415017a142203dc1fd215a01ec140834102c60a0a0d4c6e50ff6426a0b1c1a9038a058a0d4c16b02de06a454d816397723d044a2887f02c62d62141c283179d0716099857d09ce078c07281c503860e2405e809301750bae1b28b52855f134c2e484030a16168424f428383fa42b4680892100f602bc0878f370502025c11e8bb903ae2e9211ecd011242086c0498f37066e0faa0ebc5c909a6100c2b8823d11fa184c2d0859f03ad08f646486f105d5058e3a483ab04420d9417a837f0d8501ee0fe90ad02c604cc07280af047a0a0403d8331179d0a0604b81fd175d01ee161823d0ae601ea11ed0ad1e6e058e0fe809700f62ebc1578bbd047a025c05586090502135c1418bb90156145c27282c3179e058c286894511ba140424c833184522dba141c6e90dca2f343fd8bb70a1a104a140c5f10d5508f604b8517215a02ac11e808b0d2908f649080af16fa022c2f8861311fa23945e586bb018e2d62088c3650e3101ee856809703fa044403d81331e6e03940578bcf175e08a41618b6e80f704440fe8bc1012e02ac304851700f61fd437482af047a184c5d78bcf02c624fc4a288dd17721e342868e5f052613945de423d91fa25045e781639e8214742878b7480f707f404b90ad015618242f68337008e0f1c68089210436024c15780eb004e058c86f8729099610d403d858d1fba2d620b1c7230e5e132c020843501c504460fe90ad1782025c30481111e6e1fdc372823d17960a042b3858902c50a0635c908b0c1a420211ec23d176104460fe8bc1012e02ac304851705021fdc372828302221ba4157861306fa1434198909a8223145c1d588fd128204445e74283974e2edc35d84d721010a0604b90ad01561824167402f8c26448c2b3802f01c5091630282450f2607442be86b102a2366c20d919109060a0a122c3c70cc5025e856807386020e2c37c81231c7e032c2328ed500e6025c1224111815604443cf82810e922dea1c1c3df07b631c21b3d075207a1274781435982d200a2109c57d04250d561f18354868302ac5be411b84de182421f8f752296046a137c26f16e607dc58842cb8296074c377426f83fa080c57440d184c6073406841a3966a3d04584417f875205fa0c4c359163905fe1ac86e681b709bc5a640ab9a9a036c05585c521720b2a06dc0ab0b8a42e484840ab9a9a0d9c0c480ab12a6068c85c40ab81b60d9c3798953068206243548aeb0dca036c5b28baf0c121fec057823d1e821afc4a484a509ae02ac5cc822902fd08f65e6837d0d7642020c4c189047a0d9c4a980af217216ac2d382ff0d522bac06d8bcf175e036c7a0893f21523c9c0bf8161045244b211ec3670de6036c11e83418ace0e44157423d86ce2bac30487f705fe1aa406d823d17822d941a086130d2a2eba1becbcd09ae2ec209cc13909710d9e06d90b4861b2bcc1018b9884f71b3400d90ef01a909be3b48b1c83132d9406dcd4d216e036c4a990b90312068e37f85b4831307f485b836701b6254c0c480af188202ac0bf81a319e506261b381fd19f1058e0c480e281b707f40fd8ac3216e1bcc012836703fa17d417f837d07be09ec0bf816104de1c243df89511282058c06d8cde84f70d9c85b837d061a0bfc30487f50de600940fe86e5047a1c243c383830002337461d86b919c108f64a9885d04f60e440d48583037e1a7c071813b04790e0e37283df0bea1c243c387bf000225444a0816301b6339c2768ce286fb07f467d43698f8e20aa06dc15f01b50d9e0fe81fb216e2bac5614361a29a1c721a0c8fb11fa42a44a083411e822e145d484fb17650d065c68bd309f62efa17cc0ed05f10cc635f86b917590c3e04981431b590c3662390b885ff0dc426042f98e1a241a179cec52056096c7f4426b85a235b4135812481571824055848c85cf436434e426b83aa09aa171c56f0ad2341a16ac30d05fd0b3656187e515bd0b2e2e68b2685670f84123852c854f18cc31a834081bf1d3c06f42a18892417a140cbb702222d7a13dc85d0262254c05e80c30352142404981c0843302642a341a384c612cc088416182c2068c0fe8bbc834733940b0c1a303fa068c10c81611a9a07dc593885d0c1242e457589530b560aac0d486ff0872353a0b0c1a302c207dc3798b2682c3068c2fa816102fe07dc593826f9a9a0efc09881df04de33640648c410722159c2c1865284df0efc6a6813103be42e4575885d19b633841c8848f0352160c621809302de038c0e084d322460dc447d8cbd180621dc15486eb087245f20d1c2191736068c3ef824d023a2f420d1cb9b02c205fc10181a315ea35341df813103be2ebc06483bf0262077c057822916c9)))) (q (q (q (ReplayFast.packedGroup 6 0x2d641b2807e83c30c4c11f881d03ea2f3c5e885510bb21f6436a836509b506a65a68b1716961f641e985ff052500b6013832703c200b41228277055607ec0f0802d048a09dc155823d0c021f8c02a81f51772154408c857503520b361b28b5885572d3457a860116961f8c1e88b4b0527015459d86c305170d9457f4283819a15da05cc5dd017100b60fe81e104ee09143dc87110fe60a0c0fd80270f721c443f983950bee0ea4016828b03ea0b045b2428b83ea2dba016c7dd08be13ac4a881f512822d945d7895f032a0334016428396122d2c1d4828305822c32141c027168217dc2758f65166909de0f1826f858a07da126cbcf03ea2d2a090c11909ca15d449f89491122204c09083b283f707d45e741e183c2078c0fd8245962e08fe0fa8b7c83f707ec1018b4d047b07d45e84203804e3f7c15641fb804e0ab42ef877303f5062658e81890c9d07ee0fd81fd977a07d459e41fb804e0ab42ef81f70fba17ec32a91270ace07ec16087dd0752038c0fa8b0d16762cd47d384e50b9e100c4a889590de22054281850105de44e20fdc5fb17722bd45d78ba5023213942e984030a0623648548b2b05822dba0fbcbcb03ea2d1a0f1cb6503ea2c220f0c0271e3a0ab20a8c71502a21d042279044810f13942e8808683af075c0f087e30fb235120f0ccf30faa33ea0ebcd431a921f7467c41ab804e30820c5c0271995023e04782aa82f3009c6294161804e2f120a7c0271a6104862e887490922124c1d084ac823b1ae435b8c388237009c63c4117804e34aa06dc0271a7903060138cec805f016437c4027804e00ba045c0db1679021e201833880db468411f81e080af3da48dc4027804e1f7c02b81fd17a1009e02b860905060aac0138ce500da17a43c88d9708fe075c060406da13a184430780271a9a015c22d8ce50c120aac3e985331a163cdc11e89211a021d143568cdf015602bc087811680af021c03687e70c12015c31e82031fd62d1a043c06d0fce015c3e986090c7a3534045828a80db01b402b86090c7a3fac84e406d80ae3534304863d0fa6022c84e405780ae009c3e9806d03fa06ac5de406d82f2015e013805700da0b8c08e838d04dd01b63e9814f19ca0fa40b040578c221f4c16f8057058a01b4421811a80db062c16f87d300ae0b1462082e30c0a18440658301049a0e1c1c581fb1d1a1f341a282cd0df61ddc1228087063614f4036907d04ee3c1202bc2df0c22183c3e98d4d0dfe278c1c382e300ae344c126863b03ee04840f184070a7a1ba466f82930692107c1fe42e3804e3392149c58320e50a2e0fe830c84e30a4c67d421b82320db427a414f829e3252013c21b03fa086c0fb8027164d086e01390b4831704840fb824c81cb2c04588822115f1009e6a680270fa603947f5808b91da0b92013cd4d011603943e98d0b0bda1b4c42185330cca0f1c17b81d10a5e182479b8aeb124234041d1804708b61d747b4828b0436062c04983e706b6009c2c6869d038e0cd413882e31fba1f7c61642718a5e18242c682710661045e08b84a28117022c072c59d0c12039415543398e920ce2072c24d01ca07ec16640e580e603921a4ccd50fca34421a0cc3717da088463f40e59a9a03940bcc1fd0499039631d85c90fa618240bc80e5011e181c37f8ab3197609343b18cf9039e057c2f8878d19be13941a488e111ce21ec42684791b62035c26640e588ba03920bcc63b0a5e1f4c3048179011e278c5598825070e078c2c6841d06633354055853a85ef1f4c61a82f685ff05a441342f7858615e217ac6dd11690bae0fc8bce805f00bc6a642cf8f8e10d409e42bd87ba31c41ea8cbe80f70f5c1e88cba805f01ec01742af8bca149c21b852280f707dc894402f80f60b140174137817e1d1a017c2bd215a00bc1678cf30bea01ec47680cf0192123c09b82a30786077c09182af0b56169c66c84d700f602fc01480eb060e038c17586b7215637ea175c4d719c2448c2b8840311fe230c40884551ec61c6a167c02f17350abe03d8c8b16e6325c6498c8d09ae17d435b80bf005203ac18380e306c2142a017d0ad057a07f45e5807b11da033c064848f058204dc1e181df02460abc1d481fd021e0a8c2e280650c122ebc3fd8b6f079e02fc01480eb060e038c34f841f20a600bc20182eb07dd00be26b81fd113a22843788941119e1cf45dd85710806115c01742af83fa01ec5ba8b7716f62dfc35b873d128e252446688cf017e0abc01480e301d60c1a15ec07b108e2c9c03d8847212109ae1b8826a8243048459342938a5e1c2212fc3d504bd002600484f0850715e46b8426787a20e0a0f5c48f05fd075e07581ea817f02fc13341c58c0e15720c5c795031506a61d482f682a3159c15e40e98d3211da061c6cd038101fe33b807f1771025e8548bd10dee2ef203dc07b012e3102055ccdf0806335204bc07b012e42b4055860901d21e6414186bf038a030c0a886e90a7a075c30681a920fa1cbc84141d782a214f4374858303ae421c397908c8187038c14980c313410a4e7a08947119a252446786bf055e134c25384a50bea02bc54d8b92838b0a0c074807b215a02ac16780e504e20712072c09f01c9071605590ad00f603a43c687990b960a0c7a0893f128a23740e282cf094e027c5cd8ce5039e0a4c072c13301ca162425c81c306b6) (ReplayFast.packedGroup 6 0x8640b481092235001e027809f0c02015407c8099095e0b1407b82f3013e013c15c8ec9036a06ec0df88450d3e03e415b860100aa02640498273083e3364071830704ca14d416e843d0a7a41dc833904f1e161354003430786ce0bec26a8b9885f73cac1b3849b092e3bf2179c04f058a0ae476481b5037606fc422860100aa019404383bd017e0b6a16ec1010a6a0c5a16dc099012608640a1837e8573027c07b804f056e02640498617116634b405f87c31f8a142429c42b78c02027c04986210c3e16040ba429b809e03dc04f8093058a1f4c3108581021a075c30081750c3d043602786210b0e06d40dd80f701f2177c1e2861f21be1ecc2d885b30db20a2487b8219021a152416d875c84e302640498143017606fc2d485b10c36013a136c1f919e5092e31988bc8457162c0d34223a016009405642139b5a07220e9d0f7043106be384827119d1069e310835d0c35067e13588ea832342ac4af417797962f3c35b8bae82df2c0c35c8b3682d7190c5ae86b91761053e3628bac82832c1c2ab8b328273430c0df8190825b0b444a98131091e0efc0cf408f855a023a04ec2cd00fb0304033c1f902c1013e15682c50c7a0ab416280bf06da013c03e8003013a1fec09c83bd0582019c0968125038207240a0814f05322a9c863414f88e6435414d4141824a0ef42338db5019e1a640a18d53062904b615682c5009e01f4001809d0ff6123c1de82c101d610d418384cb10660a3c143803305e60c2c4aa8acb056e0d1c111409d858a0ab431e82c5055a1fec04e40d386be0c7a067c0c51f3d0276001848f05820b1403e804f06da1a7c81580e3006609b417990d50c9901f6032836480cf02fc1c1804f00ce071c1568003058a18f43fd838c80cf013c1b680bf055a05bc2848099018a034c00182c5026a24ac11581870875013e162800305820dc45658003091e0ab431e804f036e06ac0df87fb013a0c6c1828461019e03ec78f807d0a92019a067c2ad00061fec02781bf091e18f404e831b019e0dc40d5830508ce06f41b680bf01d603d40a78f9f028502761b682c100060dc402781bd019e0ab40db81ab037e1fec148828f045608b417d80fb026e074c2a4812d02ee00242d485b10b7213bc2c6842507ce0274239854d034e1f22027c2ad00061fec31e8371091e0b04067836d017e013c0d981af10f21b340d5816b01d603d409b814303a605dc182829120f6424c787849b028105de3fd863d193e053c004822d07ce435c3dd414f993e0ef418c82dd02ee1a64132829d072624b40a78ff32022095c767416b855a1fec31e8003077a02fc07d828f06360c1417786610cbe11c418c80790285013e00180bf009e03ac07b8212809f0ab400187fb0c7a033c05f816b013e086434f812d210a3e3479780e303d2013a0b5c00306e20ab43fd863d019e02fc0b582b905de1984125847085df1a6486b8d5c85bb0ef46a542b982d611d4125c435042704940e1416b8d3e41ec8428f8d1d8a114c15c82ee819f02fc16e8509019e05ac0b78067036e06cc0b8860306da0ab400182c5058208ac7cf824b0c7a1fec18d82130862105c237862321421b7c34c8d5310350c6e34f831a85bb02fc156838500060b141608371049618f43fd838d03860b74092438d86da15f42c1839b0d3e01040714385817e0e0e10c885d000502ee0d980ba86ff244c2a4429b853606aa1bec3af1a650db60398365818201fe03f81a886370c14019427986360d7c13c4027804e240215cc0270571000e0138002855b009c15640ad804e02b20aec02702b90d8601388ac8693009c4854345804e215a19cc027124d0cd601388388663009c68d4327804e318218fc02716350c6e0138cc6861b009c65b42f7804e3452105c02704150bbe0138ba285cb009c5d542e3804e2e5a170c02719ad0b360138ad88557009c61e4293804e2f7a145c02717f909e60138c1284ef009c63a425d804e31aa122c0271a6d08fe013868d015901ae03c806b08e508f623a820508e508e659281f915e508263ec8b4c840b161414c41fb8fa630d40eb41e196961f8c5a341cd99f207e40ff8af682af19744624153804e02b40bd823b06c63de40a98157172906a60138b408313178431241218bb21e340e68120810f009c016832680ff009c1ca402d83123f7c0c4802d03fa09cc30083ab010e08fc0d481f5179e2f2c3f1805500fd06a63008f6d00aa07d45e78baf10922ee2043cb171696021c58b8b4b168e2bd41e886b90c020eac13981a909f2015457f8f750d3e1ba43b082211fc906a63f18b350baa0a2c69940878c021fb46868f6d00aa18b42b38b351676021c597418983fa00b40d485df031207840fa8b7d17a20f4c2fb8f1d17961f740fd8baf16b20fec44d90a90bfe03b478d920883f71aec2ff865501c6015426a831f177107860d4831303c22df45e88b6f0bee3c745e587dd0b2a256440a83fb16b1078601681a903ea06262ef8b4d162e2bd40f08b0d1e3a2d1c3ee818907c21f741e980ed224e195457f822106ca0fec44d889f215221a42898f9d04ba1d8c375823909963f4410481b71f6507860e785f707a6177c1d582631e3a2d1c34887dd0b2a081435d895112b22cd4472881504f20b8410b41a9805a0eac0d4823f03c20b0c0eb81f5179e2f2c5e885d90d720f4c1668d3280ff)) (q (ReplayFast.packedGroup 6 0x42f487c88ee807b16bc2d683bd0e8604f41bc87c722fa10cc08640078b5e16b41de80bf050e03d42da82cf11650016002804f224e013c2ee810902420ef401e800500ca001c16280bf0272056c2388685019e10d4074910f0286049418c415b8cc2102c406917c827311dc23a8299086a04940e481c306e21b340a1911d063104261628005007a013c0958919224e177c032808719f245fc31087d319ca337c64a8b271736042466c412b8bfe0ccc1154121809e00f4162833306dd0436074829d030e43b2074c299045a03a2084c5f9024100f6162803d19e600f4027891904dd00f602780051232038c31091270bbe00f467c8b270fa645fc0b4403d807a0014893862101c624640fa85df16961f4c8bf8109166900f600291270bbe18843e9917f01c6246405c803d15ee2bbc084c3af09aa1adc351403d800a449c2ef8bcf000a2464071917f0c421f4c89385df017200f45d740b999f22bb40868b90807b1f8c0864005800a080c027891909b604240958005078a013c2ef8791058a162c34f858100ca001c01e891b0f6608741cd8615052e0a4404080fb011a19cc21585b905a500f6084812b007a0b04027858b07ce00143c882c50d3e001c05c86dd0d920a2414880810f5a0b5417e8e4f1d0d02e6084812b000a0f1402785df0b16019486f80b902b6223416d8775018a090a05cc109025600141e2804f0bbe0b142c5869f00ca001c160830905fa02e41cf840d053a4354066817d027102e60278005021205dc095803d0582162c1f387911232019416291db08b21a7c1cd80b9060e336205cc4d506cd00f6027858b01c60194027858b000a0f14196812b06e20b4401e80b902b7013c00285df0f220b142c5869f00ca001c160808d21aa056c743828f052203ec87a842b0e9e18ac08581c08257013c2c08919010e300402789190b02021c0328cdf009e24642c0808702ee00142c58065000e0b1416081910d3e2c9c6378cfb192a04ac37681191ed224e43878ebf1ebe096c3158fe28323013c48c8581010e05dc00282c50b161a7c03282c1164e31bc67d8c950dda04640958f6912721c3c81381bd1ebd04ae1e2891b043a33647fb812a82ef013c48c82c5008307dc679403d911a371c16d4005800a0b146798005009e246459380b9000a33e402780410c2e1f4c162858b0d3e16040328007058205dc06680fb03221ab401e41918506013a01ec5d9077600843d0894710221c5c87986eb007a08020bbc0410fa604240028cf902d33364086c4d50d6e0642002c2c5009e24640fb80050173013c48c84da800b013c48c8581010e0ef4162858b021201043f987d30042185c30a869f00ca001c160810d011a435405c8005050e0a3c14b840d006a06740b4817703ea2cec2018b34833b1f4c01087c7074a12f41694005811a0b7c13980fb098a01d421e80bf1aa609940928169000a3ac475e87131d7d001622790771eba3c0c1b384ff000905a681e904d0e26412a05cc0cd226202e407d85b908550436162804f0b1601043f989190b02021c3e980210c2e185434f8065000e0b041cd80cd01f600f408680dd153104362c5839b111a185c20683bd0aee0714100828906d100f644690d500ea103421e842b092a18fc01e404180820426027858b01c501060278f65009e162c03282c5000e04240eb80410d3e160448c839b061501062c5869f00810426162804f0b1616040328601032a0424071810d073a336434f812b99e602ac26a903c821b013c2c582c501c618040ca869f0b0224640328007010e0e6c02081e103ea2f2c3f18bce82130b04027860105e6132430e8195009e162c07182c50d3e160448c8065000e09cc046888d0736107437482dd0ca241dc8038ec120ce08947f2408d9e86023422784411d5502367518449206501960328587009d019603285db009d0196893804e800f024c04c809f01f203dc02780070bbe0f14032858700aa0ae42cb85b10bde0abc046852480cb013c00385df108a0194086808702110436003810d013e019404c819d025606ec0da82fa825706740278007078a3f7c07b80f9013e026404982c50582069c15c85b10b6e17bc10c8143025615240b4831107ce00220cec04f01ee03e40df8271057217ba084c04f000e177c1628fdf01ee03e4049819d02120dd40df81a7057216c42f7821905ae02ea0cec1bb224d042604c809f000e0f1416d82c5009e1a7c2ef88451fbe03dc07c8093033a06d408482b705721edc2f78f6904321ad40b481af0c89067604c809f000e0f1416d804f0bbe2114086829b03390b6e728841f21621c120ceccd5078a3f7c07b80f9058a0b0417a82db0e8a0874356810101c233640ce831b062a0bb218dccaf191e316c64c84d50bf2182a16dc69f05b61e9466a8cd920ee0c5626a8cf2833b2e645ca8b8f16d22e7426a819c85f70b1434f83c501ee03e432082430aaa040434482db01c60c1c17d836709aa2f2a183cbaf03ea2cd216dc69f01c60c1c66c40078536013c07b80f9013e019416280070d3e1fcc3108581037e06ec0da858705e617bc18583bd05b50c2e37482dd21290bce2d58b8685bb021c29e42b98b56219a15bcfc51a59042614a8289013e0a6c01080f701f20b0415b85ab0b5e042215bc2950512027c14d8021009e03dc07c82c10c3616cc2db81098bde) (ReplayFast.packedGroup 6 0x32ca0c3c56d19bd021604280e2807b11d401e80e282fb049c77884971de50236239808d01c505ee20180e282ef15142cf854282e7109c8a941699cf23d542278f5c82bb10843a6841e8297052c0e1415382be3e120a3c15d05c102ee1d783b9055501be156863c80a3024c05d403d807a01440374137826e30aa0a2c637040d04e62ef82ac826f30643a48bea8253177423f846a824304840948bdb182904a635c86b717a9048668f8bd90d7e309a08fc7210dc9010e3c88042821b19e436041098332063479e41059cf606147414101883a3fdc0b940ff83462d2a078d17d234d03a60028178819b0ab406d40c9a04a407c24d8ef4816b0dac67940958fc62b7a040ce6b1e52095c791406f80de3ae2006c00d22023ac2037c03d00a2111c755405188a60a82021c79303ae008201eceb120de112c82d400981d22bbc0ff8b90800f16a44114005800a00f40038081015a03342ee8494800f001401e8919000e0b14004869f08ce0aec04a4009800a00f400482bb12320252004c2c1058a00140038009007a2464028804306f602d42fd8f65050601bc3f986cb21aa37fc07840b586f602b405a84dd0b0a15fc0a38425097617ca037c201127a037403740b586f602b4430841d084213742f9857b097501be05a837b1d0e01a2021c37b01f203dc30c806f127a03240218469084101be23188db00de0d44050854f097503268798094818b10e421a859281730dac0674051800a01442fd80ad010300f448c807c80a3001401e8919058a0b040288005007a246403483bd0012001c16280cd1eca15dc3f9828901021ff2028c0510137033c0564095815a01f6067806383f2013e0ff8af4807b000c00280ff1aaa0ef406481df025204dc01e400980120014027807d015900260028919001201a201bc0f711660ba44834009858a0014027891905820024471803700a302b403181ff03c100de1608007000a013c05689190012238c0ad8acb01720b1467c837918de00dc2bf869f028a0a3c148892f024e1adc0284037815a054c01b405182422c9201bc10917010026002804f015a056c00380c5021a03dc07c800506f2185c1608acb0bfe246402780b9015a02fc16281690b0a15fc2318489013611a404a817b1066132426585bf22ea00dc00484e10272096414482950a6a04043f5805082031f4c056806306e61f1c082813d1e9e14f40c28f828013031407b8007058a001402780b912320b04565837901f204340b4846310660254234857f0c2e1f4c05f81010012047c0934169815a0514080892f024e407c24d84971de1051627080e309aa050e11c812183fe07cc5cc410d88da3f4a062c005000e0de41608acb1232013c05c80ad017e0b1408681211d0e3f4c23085850afe05ec0ad85f3028e05a40a280c501ea050c69382ee82d3056c5658e870b7617fc09c840f0492207c34c86df0d061fac01b805180a206ba0adc36b06c632ea09cc49b092e3bac76d82551de10486003804f05822b2c0028379021a185c3e98919017202b405f82c5051e0a44142828d01f61d54075800900c607340908fd30afe05ec08f8127031e06947404127a02e408424c8ef682430de456580ad0326048407180850d6e31b45c18cb880130a3414282910fd61edc1f3866d0cb200242de823482430de456581930c2e1f4c2ff85850afe08f42628433097e221c08f87b7029a1cec28d411f815a018c0e686b718da054c65c410d821a3a1c089c205125d013e0278005108e01a2027c2c1159603340038005009e17fc7b290f30aee1f4c1bc8667052202040868e8708d2047c8a2410d88ce3f4a027c847009d04260f98b1881d307e407440b9800a02b405c810903f20b92084c005017202b448c81ff03f22bba05cc005015a0b845c8891901d101963e988e303ad01460ff808a807b00f407d4037a0463be424c9018800f01448938065000a45fc05680070bfe00dc07b8d2d0c42246405c8b9101d307cc58f40b9800a24642ef8cf90dd61f4c2e280ad01ee0b1459383bb03e62e4c5cc811301720bc448480e3128a25242e388dd10262e540ed856d09ca1ce2032c0510c421f4c89385df22fe246400282c50582018e0568069039a07fc0fc836b075e2bbc573842d15e50146002800701f203dc001803d01fd013e00280fe807b0ef405f82a303be049c03788b2800f001400380ad22fe211c07f4007800e0b1401e807d0bfe45fc01b839b009b038c34f8150807b001400189190bfe00dc01e4007800a001c00189190bfe45fc01b80ad007b051c1bd819a80131abc0044007877a02fc0028007009a00f407d404d800a032407f403d81d600f409380fe807b077c07f4007800a0b142ff912722fe18840d380ad0666019421a800701f6131401e817b23120f8c41e819a807b449c31082c50bfe069c003803722fe019421980e90582435421a8005015a16bc2d483bd007a066c1bc82d10ffa0d5418c826900c60684028403da24e188416285ff034e001c01b917f00ca10cc07484350bbe0ef405f8005009e00f414e804d241e11da003c0c5000d013e16285ff006e45fc8938065086603a416090d5034e0ccc00280ad0bbe17143108919050e013c07d40658c4645f2027c3930fa610cc26287d1009e0d5c0e68065019f2e6c0f98b2680cb0c4c1d78d3303fe2d1c35b8b34809f))) (q (q (ReplayFast.packedGroup 6 0x4940148123059500563c3801500221b3483f843d0382354c022812f026a03ec04382dd085606bc72e40c3883e200c06140f1800600147b78193234e02c439989071fae1c02066c003015a01c42c580a30e621c9c06682270135033600187270e6203c203cc079206e090c75340798c960332038c0a3000602b40e3819b0206060403c80710c421cc401e4071815a071c051819b0206060403c8071015a066c09981590d3e00f20acc0030bc211c419b8ec880e3071c0cd8103030201c4002827b01f5053e08e8159029d028e05680a302df069400185810bfa069c17c884482b307d40a040a3800616043108c690e521cc4051819b02a2056440140a38006160415c85fd014505ae0e3819b02a2040c2ac416398e6331411d8c0e82c3003424d8ee71dda095c73340c18182307207fcb4b04120fbc44e894101fd049e093819d02f9051e245855b010a3acc84b8eb08283050458486bb02dd04760028cf9023a30fc35c81631a3d04e61bd869f1d3904b60338ebc820b0e1c88440f38006185c2cd85dd028e02b42ed812d027200240e6816102ae05ec08280f30a9e3e1c0c2818d08723d5c4578ea8820b02b4089893710c200ec873810506760c140344157977207cc0fc8b2081e702b400485ab208640e41218ea920a6353c459815701e6416424d8efe82c3033c0ff820882bb000c2ee8147015a04b403e4147800604e42c0837110ba05c41a781c70432188407387f302631ca4696412d8bc2000a08bd1ad067e07ba074c37105a216641c3803081b7146487940d987f62274472887d0221034e2889088819b3abc7ec8eb481832fdc3b48c2c80bf1a9402f8679054a222a05dc55b06cd02c634584c5087a006e00d80fa813b035c04dc907234d019e758849b1cc900ae05b842f0056438a02dc7f30329002e161800b19e6002c019c2c303ed002e002803319f231041e083e100b61e4435d8067123e239404e8b29180a026c0058758813b000c2ff80ed00ce247485486bb013a170400584cd1b422d3a04ec7910782019c48f88e50d761a9c1308b2701370edc7db40678d76122c1618003025a009c04d403387c2000c00280330f22016c1e08067013a2d3400280030586027435d848b05a20f841e98aff001636a4058855b0d3e04b483a89250f5a362c40a8357042d02c657a80270389027635d848b05a207fc056837104d6067c109821f0b163c542ad88e51299019e00281e28067001462c848b0066073405640338586122c00286e500061aec013869f0ab641d2013c5ff0b16449c17c81a68007000c013809d03d60d92013c02705c60ce40028027019a02c42e8811700ce00cc12282c3066a0df406c8117066100ce06682ad02d60d141be402781d2009c131829f022e019c0018005019a0ee401982e1061a0a2c35f8f41127e251c43b887304be0aa405d827f01ae1bac1df80af120e0792019c0cd01820d2413c822903ea02bc4a980d30065030606682370661009e07481170162019c06082c3019a0a4c12e802704ee0c9c2e8835f0d7e0df2060c0db018104b62ad871c81b7001408b82ad0162019c06d84f3055a0ce40eb411781820db408b82cd03fe06a208dd0d506421dc40464117804a000a058c0b1022d036635f8178817709740a38f488163000c3798364811f0eec1dc8b0880df07040e4808d04f6042c0b2842b01f5019e0d583650006019c1ab809d025a0ce406040678006023c01280c1000a0334198818b02f2175435f806f00ce02b2037c06f0586046c002817904c608ec05d878d00060efc3e9813112a60894057816104fe3634195886d0e8a0b2443b8319055221440588674817f40f484b903e80ff160401640518fda18b201cc26500a201fc0d981bf0372027c04c809302ea02fc8b5800704b6086406c803905ba00ec374815d03b6410410d907283b708f47ec904882bb418c81b81db20b900e62ed8038823f17fc10640d99f8a09ba05fc17500fe06cc05f83750f023eea05fc265013e01fc0dc809902ba05d40d981bf108a18840038c690bbe096c37483750fe6086416c82c301ce02fc4838a3304a6036408f867082eb01fc0d981bf02ea09a442e82190c423eec3e1826f81ce34b20bac07f036606fc1378093013e05d2137c07f037e17f442e8219224e188407381a70e52241a134c093013e01fc0d981bf02eb449c00385490432039c0ba426580fe06fc8bf425b8a92209c1ba405180fe06e42f090a5071236e40df80bd000e014212cc145158101fe03f8371000501fe060837501f2254c03f40e388a2038a12ac45301c5092622580e284871124071423d888e038a11cc44501c5086e22180e28213175c10d41058212041211ac3b10de9067e1b8819e845b060c26e410d83061a3202fc05f0219055e38f81568457319415e42258022101a103d19b0559014e02982ac829b04e40a64205952e0ab202dc05b0559080e09c90f484031fb41f6403f8bc236e401f890283bf06ec0df830e83b7113407141d781760d1486282450e7a01bc1b084e905ed07160fc80ac834b0014163414f82d6053a08ccbfb15f204645f1419b8392066c05640a1802a007405041a38d261a1c046415182a211dc07141a197361f745e8419d8936264205cc0b900d105a60718169124610020c9c8e3055906462198d5d0d0202320c7cd2f0e92) (ReplayFast.packedGroup 6 0x3b5410c404581f2011416b80ef04310116001858b0b0203dc0da803900ce326c8c5401b8002000c056800504460b441b8801b013e024c02285870b0206d40dd803b0b3203a41e082c300ce1b9434f80a320ea412c7ec9064808b024c07c80f70006001400382b9008a086409282fe808b0dc416890f7042a0e4c1c58dad035a355a00dc0ad00020dc400182230036071c0cd90b302da0114563804b0a2a34b2025c0030c422b1c0928135000a00f427b87310d0e012c0a680a30132154c026404586e2000c0e3816d0336049415c811f06e2000c0e3819b026a05c48598045009a0a6421281dd21da442405d805102890136001862108ee1cc405d401b815a00041b882d10006088c002858b0b0e1604873806f0586006c026808d01e200d43f7843d0d1e01ea026c5870b160dc4168804d00ea1a0c03dc105049501d61b882d105ce1a741c38db503620d2a00dc0050a3e068c046824f1262006a037d0e705a21a7c0d2808d00cf0f8428f8fb32315011628f8003000a00d421e85ff008a1a3c073835906a100d603a801a802b001400189230bfe029a007c1b106b636e2006c005192a33946208cd919e633ec63785f90d760ec40484001815a0054000800d001e00d400185df037e16042c3858b000a0dd402683c100ce040403781af20a23b0c3259078806b000c2c08587036e162c043803503f901be00185df06ee18bc0d240678006177c00287870f1220943f5862f0dc64382026cfd309ee438201ac0030bbe0f040808005075a0d5c7ef803517a22e2c37387d3032500d63c381f5166a2cec58e808b02f6054a007c00d015a00540008005001e00d402680670d7e078a033c24d006901360568001002a00340078307006b001467c8c410d7e3362007c0030b02161c0db858b0ace00d40268b27000a013467c808f19ca33640028c410bf233e40028003016601ec0558cbb1442337c0af84e500ce0b0c63782631e92003c43680d711be1c9403740678dca1a7c7c4404d86ae07d45a5800507a20eb407f8b3d1676000c30083d10ba20df43e981e105862bfc58e8b35161a1c0c0af817b04763dfc7fb8f7a806b000c2c3835717722e6c57a8bcf0ba600140018b5916ca2ebc5c580b3079a10241be8bcb0fa60b0c5b78b2d10da21dc154825f0dd60272009c0030b0e2ee4002807f19f22bb45c88b5b10922dca006c0150006088c1ba4001800645ec0568001001a000c15c853102561ca46a8400d800645ac0008015015a003400185fd034e211417c81a4801b00340018621000a0b0c01c87310e5e15840a880b7006a136a006c0030c4231a400280a3058600e4398856102a202dc401832f083a19ac26d800d1fba022412a8e7900ce3a4427e81628003005405680010025009e64a8b2719b231bc0688c408027000c01c86210026009c20f81510e620132013c6270005000600a8003015a027c310800102a21cc40134001816218d4001809f0c42004c3e982b906ae001405b86610cce00f454585ff086a449c0e585ad0bbe0dd441280bb05860144394822b07ce13342da80e70ed604f41d3800107de03fc44d81f5012d00060d7800109b6058466c40bb8006009e01381a48163000c04f86210026463c3428dbd02a1004e00980110d9a070c0928374806f00dc810405f8dd20014372811d0a7a017a053c01101d6011204cc8030131028e002814e813302647568ebb04363a9204cc099208e092481a409981c608e483040379d3e192c80b402da2f6000a014c003006e449a00ac003015a028c00a80291e3a00a407b8003005a04c4310402d805203dc001802d00dd01c60028bb916b62e445b98b9502f61394084406f8bfe22cc26587290c3d00b600180f9037636e42c381b505861dc4049809f01ee00141a9843d1f8a08043198d53014e038418b802d05ba06bc1a090311f260c8c8074029813e03e407b8003005201bc0da81bb0b0e00ec0018db9000a1b9434f8071168e050405d8f2b15dd01c600286e51eee21ac79581f5023901be04f8003006e3b22014c0030bbe449c0dd80f9013e1a7c0d28099000a00a41e080ef03bd00a60018fdf0f0e03e4490809901ee0014117802d01c206bc0728f0d03b23d82010c003005a001437282dd0dd204748474015802a02b4051800300e2162c2c380210d3e030c0464021802a06940568071014600841818015034a02b400180a300e2162c00280290bfe03b47b78044805302b40518071002a069401080030b16147c34f85870186001430a861701da0114111806d00523a1c7ef8121026e1b94120805fa0aa3b1c325907c808b03ec058913c8053028c3c380710006185c3e980ad0b16005434f8005044601b474380c10052017c600804517d5017e34f8c110ab641e2022cc2d02fe2fda014ccd1195e2d5c5ff8c1b0cf630a2010c0030b1600140e09141067a17fc076868b223e03ec04d827b1a021fca00ac0ad0006028c038858b0b0e030c00287110586033408d808d01e21f4c3f687290e5e185c3f780210f0e005401481c12282319c0b286331aa6042c0378233198610ac0224029815a028c00180710b16161c38880cd0186023407887ed0c2e1fbc3e98021002a1e1c39787290c2a0b0c08d8005005203ec266848701aa088c0368241008b3a1c09b80c1213e0004807805f1e6900a603a80e7097e)) (q (ReplayFast.packedGroup 6 0x1cd2003c00717360004027800d000e2e6c0028b6507562f2c00080031fd624847ef872b1f5234045d780af01f202f45e881a1021e1aec1e985f7064a02445c58b6f0bfe2d641b58147042e1d6c44d889d17720cdc85488e510fa1bc42e7850503223c4c0f3827d0e8a0f2c3b18b7d043e006403582b2801b001c5cd8bcb00022f3c0068baf0baa1cf40ff8af516b2251c439800516ca1ae45cd87e30002000c1b5837d08520e0405782351b762df2006c007179600145b28bcf0d722e6c3f180030bba00345dc8015114a2bd406586f901b63b2200ac00516ca1ae45cd8945128e21fc439801515ea009437c8b7d021e04445ac4015973607fc000400d973600042c88b7d004a013a003c0010026033c00180150bba001c00280131882003467c86b90002009406586f91d9232542c880db19bd00560038005002631040068cf90d7200040018cd90dca00542ed80cf0de63254620818300da3004116837b04423eb200ac007000a004c620800d19f21ae4000800319be164464a80151b76033a00ac01319be13940008187001a33e42ea8007000a310435c83b90f1a05542fc81cf000602bc07a8021003e3d2449f8c6f03f61a6a006c013000205542fc81cf0306001400185df002a2c9c7f589211fbe1cac6808cd9003a03e467d810f0f1e00340c3833719be13942e7801b0ea2007c46c85030a0a02ac3a285ff22f6031433e8203222611ca010c5cf09ca21b400fc8df112214fc23c8172803700545938feb19b2337c2e784e50002061c1ef878f1a02043c49080af144205542fc81cf03063254714801b01fa21b4438884b11be224446e81f10a8214fc23d847d0a061d943b38061080900360098003002a2c9c7ef8cfb124202f407c80af000a3fac00e8d010a5e00043798077192a011c00d886d11020ca465d801f00ca003200fc005003a00040c1824718020dec20784a91d0d006e0028c41018e300200ac1f30001004e0fc8000800f09b4000c001000e007c01980228003001c000800f19e5001e010800100e61c44000801b0052000400187110042001c013861500b6162c7e98711034a0a7c00180070042161c2c580010bba2114002847f01da19fc01584cd233a1c2c3838fc52282024c0168fe703820dd418e8c010102004c00a402d87820b4c04186728053000400187110042001c013861500b6161c2ee8845000a01fc15383c1034a11fc07682d30056133406f8672804f000c7b2800080432b0c01182c315ba008455083d1000200140018aaf15be2aac04a81f50d722a3c11186f9157a043c06c40238002003c0d2402180023fac13a401f800e0004002800303a20c0437c8feb071e17fc23f800f00b2029409484c30a0e041a00dc3430349003e23f80030bfe3d9439787290aee03d42664007800645fc000c0ad0002006c0078006803b33cc62086bb19b1001e00f802d0006001400380f902a2012406a8023003a05c4634814a803b000c8b5802d003e000c00380f501f200148d081510092009c1f080210586035405481d5007a0ae431083c90fe63b2421187930c02176c06982510039009e00180290c41001e00f802d0006001401381a5040a00c407b8151007a0ffc86a80070bfe0154374801d810e0b7400e4007800e05c463481c70abe045c20f403180061884013802982620692013c2c301da03ec04f816f0051008600180f9103a05aa00fc0030c421cc405d869e802b3dcc73f82571ef9004e0f4805d109e082a007c003015a16042c3858b0036000400a8013001e0e7400f400f815a000400d80150026000c2c0800f010e05b401885870b16008404680f10326017a010c0030b02161c2c5805712461a7c01a872d0f5e0b72009c0030b02003c04381b7036205b401885870b1600147e98013011a05a428f9105023218cc1188e86802700c400185870b1610741978ff70cd603ec00980030c2e18542c08fdf0f6e081c0a28389070e069415a834c8027000c2c58fd30fa616040438005002500560568001003600c400185810b0e162c002801500721f4c30a86171fa60234250841d065e3fdc043866b01f60114009c01319f2008416187ed04ce009a010c0030b0e16040104045800616047ef87b7040e05140d282b50da100e605680010036005400f403580f2417475a82392081007e00182f3006216042c385ff1ede454c0c984c7010e03b437482dd01ba0694393808d022600760448c00802b000c2c580150bc2163c0018587002a007c37485e1000a01b40e8858b0b020e7428f84270062159c01c8357037a36e485280f5070e0e9c1c5838f0da21d8c347843d0bfe3dbc00e87d30e7e170c25e82bf034a04fc01a81370aa214f404083d107de07a40f6889b2152237c7898177031e34d201cc0030b0e005400f86e90bc20014036858b0b020e7428f80311d0e04dc01acec120ee192c827401f800616042c5851f000a3f7c68081bd06a21a3c35a81450f063c7400f40158006162c2c08587073a147c0188005010e00d400a843d0c661a3c7b4823106a21b440de81690232022416e8f1d032e0872018c0030b02161c2c58567000a03dc07c8039012628cc0da81bb01c236e404380e5008a0694038804b00620e4c02683e300a2444412c835080a30b743748f2d03d23e2a026c7ef040e0bcc2d8882703a5012e07c839905ae) (q (ReplayFast.packedGroup 5 0xc30f82070e5e1cc467c86bf2095002600a80030af615fc0008183000a004400b801f1a3e1b943cc80210fa60024013837b06f2002c0d24009800615fc0028017003e425c004808d0036000c00a80010032050a010c003000a005c00f86e50bbe3c8200fc0170022000c00081830e5e007a00bc0090022000c2fe80010306005c00e85e10c3e0084398802906f50086008801d0042000c2fe85e10c3e074400081830fe6006c1df83790c621ff415881a48037006c00840218002060c3ab401d80fa000200bc0030af615fc000802700f90026001857b0afe00042508009000615fc2bd8ff710c20cbc01d8937000615fc00080170259006e1cb800080230054001857b0afe006c49b803b083e10747fb832f002218cc0648d1f0586093c108800c80370054001857b0afe17f4000801d2026006c010817b004e055a010c02300010076000801d0042008e0138008804303e407b8001000a000c09380210e5e1c8c04d402182862484372401d800200740108023000200845ff81f916ad008e0008183000601a42f0861f0e621cbc01b8497202900860428e97092e3a741078e9e803b000400180091a3e178430f8731003a021474e401d97f207e45a840158e2200540d2401b9d32404c0c682391f02153c80d4017833206347ae8f3b0486153c7ad40158006000401180150fa63c842f080ce802b008c001857f001a00042bd8183000a00541ab810d002e009405c401799be1c448738cd9003a156c00d40158e22000c2bf869f0002003404280230af6060c0108617002e00542508027027200a6046801988720062013c0010306000c07c80a1007d005e38880030afe1a7c0068001010a010c2bd85fd002e03d407c8d65233a152c4a74017800603b48ce90f3092a005a011c0030afe15ec3888001001a02141b5802300c600040c180250df204e40a488ae80471c44001857f0d3e0004006808506d615ec0c181f903fe008c1bd8139203e03e4050855b007e2bba011c0030e2215fc34f80231b76006409d80f908720232011c06300010086001857f0002060c8158f2106f203cc1bd401f86f20dec0ae8f20803705ec05f40198bc21d42006cc01000207e45ac4007801a00040fc8001001a013c003800f001a0b0c000800500063dbc78e87d305d607e45ac8b6f16ca2ebc1b58236801b001c001852f0002060c002800d002a17848bd8f6f1e3a1f4c3948cf90b260064036822d0a7a1ba41bd801b191a3ec41408c3a8037045464a4019800617fc0c48dbb01ea19f200ac0cf000100360018001000e0b0c0028c0118de3104067826300a61bcc67c8c95001e3dbc1108cd90fa6) (ReplayFast.packedGroup 2 0x6000400380131779000e0038ce50003000400185fd02ce0072000c0030afe00140218001005e001400a8040800b003c000c015000615ec2bf85fd0002060c002800906ae003411f80b506d6056c8738cd9015631040ae800106d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31348 : (runProg 6 (evenMask 217) (s31348,get4 s31348 0) p31348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h52 h60 h72 h79 h80 h84 h88 h96 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R Z7611 u104 104),(R u1 Z3 1)⟩,⟨(R u16 Z790 16),Z4455,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1712,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1712,Z1712⟩,⟨(R u109 Z2411 109),Z6552,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z151,Z3572,(R Z7811 u104 104),Z151⟩,⟨Z1120,Z4730,Z1120,Z1120⟩,⟨(R u109 Z1905 109),Z5589,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),Z6774,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z429,Z3762,Z429,Z429⟩,⟨Z1344,(R Z5091 u96 96),Z1344,Z1344⟩,⟨Z2157,(R (R Z5758 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2822,(R Z7009 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R Z564 u79 79),Z4138,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1474 29),(R (R Z5247 u79 79) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2275,(R Z6080 u52 52),Z2275,Z2275⟩,⟨Z3044,(R Z7345 u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,(R Z7707 u104 104),(R u65 Z27 65)⟩,⟨Z894,(R (R (R Z4541 u60 60) u96 96) u124 124),Z894,Z894⟩,⟨Z1761,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1761,Z1761⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6608 u52 52) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R Z191 u84 84),Z3618,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1160,(R (R (R Z4934 u60 60) u79 79) u124 124),Z1160,Z1160⟩,⟨Z1946,Z5620,Z1946,Z1946⟩,⟨(R (R Z2680 u84 84) u124 124),Z6838,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z485,Z3829,Z485,Z485⟩,⟨Z1365,(R Z5141 u96 96),Z1365,Z1365⟩,⟨Z2182,Z5812,Z2182,Z2182⟩,⟨Z2868,Z7088,Z2868,Z2868⟩⟩,⟨⟨Z580,(R Z4196 u79 79),Z580,Z580⟩,⟨(R u93 Z1497 93),(R Z5271 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2303 45),Z6214,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3182,Z7496,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3430,(R Z7745 u104 104),(R u65 Z64 65)⟩,⟨Z959,Z4608,Z959,Z959⟩,⟨Z1819,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2513 113),(R Z6668 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3653,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z5007 u96 96),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u103 Z2020 103),Z5667,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2755,(R Z6871 u52 52),Z2755,Z2755⟩⟩,⟨⟨Z505,Z3874,Z505,Z505⟩,⟨Z1400,(R (R Z5184 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2212,Z5868,Z2212,Z2212⟩,⟨(R u113 Z2934 113),Z7205,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4243 u60 60) u79 79) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5302 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),(R Z6378 u52 52),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3235,Z7529,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3501,Z7777,(R u1 Z101 1)⟩,⟨Z1042,Z4704,Z1042,Z1042⟩,⟨Z1852,Z5527,Z1852,Z1852⟩,⟨(R u113 Z2551 113),Z6708,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3718,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1309,(R (R Z5055 u60 60) u124 124),Z1309,Z1309⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5736 u96 96),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2782,Z6952,Z2782,Z2782⟩⟩,⟨⟨Z533,(R Z4056 u79 79),Z533,Z533⟩,⟨Z1419,(R Z5217 u79 79),Z1419,Z1419⟩,⟨Z2239,(R Z6000 u104 104),Z2239,Z2239⟩,⟨(R Z2998 u124 124),(R Z7281 u52 52),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4350,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5340 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),(R Z6504 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3278,(R Z7552 u52 52),Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R Z7622 u52 52),(R u1 Z9 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4474,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1734,(R Z5375 u84 84),Z1734,Z1734⟩,⟨Z2435,(R Z6572 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R Z163 u8 8),Z3585,Z7825,(R Z163 u8 8)⟩,⟨(R u88 Z1125 88),(R Z4910 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1917 109),Z5597,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),Z6801,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3769,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,(R (R Z5099 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2161,Z5774,Z2161,Z2161⟩,⟨(R u103 Z2830 103),Z7017,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z568,Z4154,Z568,Z568⟩,⟨(R u93 Z1485 93),(R Z5253 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2283,Z6126,Z2283,Z2283⟩,⟨(R Z3049 u124 124),(R Z7383 u52 52),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3376,(R Z7720 u52 52),(R u65 Z34 65)⟩,⟨Z908,(R Z4546 u96 96),Z908,Z908⟩,⟨(R Z1787 u39 39),(R Z5414 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2493 49),(R Z6630 u52 52),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1170 u24 24),(R Z4947 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,(R (R Z5644 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6847,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z491,Z3847,Z491,Z491⟩,⟨Z1380,(R Z5147 u96 96),Z1380,Z1380⟩,⟨Z2186,Z5843,Z2186,Z2186⟩,⟨(R u88 Z2875 88),(R Z7101 u52 52),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4210 u79 79) u96 96),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1501 29),(R Z5279 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),(R Z6270 u52 52),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3199,Z7515,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z7751,(R u65 Z68 65)⟩,⟨Z982,Z4614,Z982,Z982⟩,⟨Z1825,Z5471,Z1825,Z1825⟩,⟨(R u113 Z2517 113),Z6676,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3672,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1254,(R (R Z5018 u60 60) u124 124),Z1254,Z1254⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5695 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2769,Z6876,Z2769,Z2769⟩⟩,⟨⟨Z509,Z3878,Z509,Z509⟩,⟨Z1406,Z5188,Z1406,Z1406⟩,⟨Z2219,(R (R Z5872 u60 60) u124 124),Z2219,Z2219⟩,⟨Z2965,(R Z7209 u52 52),Z2965,Z2965⟩⟩,⟨⟨(R Z617 u80 80),(R Z4262 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1552 u96 96),(R Z5306 u79 79),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2331 45),Z6400,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,(R Z7533 u52 52),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,(R Z7785 u52 52),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R (R Z4711 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,(R Z5533 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6730,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3725,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1318,(R Z5060 u79 79),Z1318,Z1318⟩,⟨(R u109 Z2116 109),(R Z5742 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2786,Z6958,Z2786,Z2786⟩⟩,⟨⟨Z541,(R Z4078 u96 96),Z541,Z541⟩,⟨Z1427,(R (R Z5224 u79 79) u96 96),Z1427,Z1427⟩,⟨Z2243,Z6010,Z2243,Z2243⟩,⟨Z3018,Z7309,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4359 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u16 Z1618 16),(R Z5347 u84 84),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2363 109),Z6516,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3292,(R Z7556 u52 52),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,Z7632,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4519 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,(R Z5384 u84 84),Z1749,Z1749⟩,⟨(R u16 Z2455 16),Z6582,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z167 u8 8),Z3593,(R Z7835 u52 52),(R Z167 u8 8)⟩,⟨(R u88 Z1134 88),Z4919,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1931,(R Z5603 u96 96),Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R Z6812 u52 52),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z469,Z3813,Z469,Z469⟩,⟨Z1354,(R Z5116 u96 96),Z1354,Z1354⟩,⟨Z2170,(R (R Z5786 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2840,Z7029,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z572 16),Z4172,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1489 93),(R (R Z5259 u79 79) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2291 u124 124),Z6150,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7391,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,Z7730,(R u1 Z38 1)⟩,⟨(R Z931 u84 84),Z4566,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1796 103),(R Z5432 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2505 49),Z6640,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z256,Z3641,Z256,Z256⟩,⟨(R u88 Z1178 88),Z4964,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1971 u104 104),(R (R Z5650 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2742,(R (R Z6857 u52 52) u104 104),Z2742,Z2742⟩⟩,⟨⟨Z497,Z3853,Z497,Z497⟩,⟨Z1389,Z5160,Z1389,Z1389⟩,⟨Z2197,(R (R Z5854 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u88 Z2884 88),Z7165,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z595,(R Z4218 u79 79),Z595,Z595⟩,⟨(R u29 Z1505 29),(R Z5283 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,Z7519,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z87,Z3471,(R Z7757 u52 52),Z87⟩,⟨(R Z986 u84 84),(R (R Z4663 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1833,Z5499,Z1833,Z1833⟩,⟨Z2522,Z6683,Z2522,Z2522⟩⟩,⟨⟨Z291,Z3689,Z291,Z291⟩,⟨(R u93 Z1281 93),Z5037,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2029 103),(R (R Z5702 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2774,Z6887,Z2774,Z2774⟩⟩,⟨⟨Z516,Z3882,Z516,Z516⟩,⟨Z1410,(R (R Z5199 u79 79) u84 84),Z1410,Z1410⟩,⟨Z2225,Z5966,Z2225,Z2225⟩,⟨Z2989,Z7248,Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4280 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),(R (R (R Z5311 u60 60) u79 79) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2335 45),(R Z6426 u52 52),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,(R (R Z7540 u52 52) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3530,(R Z7798 u104 104),(R u65 Z125 65)⟩,⟨Z1091,Z4716,Z1091,Z1091⟩,⟨(R Z1866 u104 104),(R Z5541 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2574,Z6754,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z345 103),Z3733,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1327,(R Z5068 u79 79),Z1327,Z1327⟩,⟨Z2133,(R Z5746 u96 96),Z2133,Z2133⟩,⟨Z2809,Z6982,Z2809,Z2809⟩⟩,⟨⟨Z548,(R (R Z4110 u60 60) u124 124),Z548,Z548⟩,⟨Z1442,(R Z5235 u79 79),Z1442,Z1442⟩,⟨Z2253,Z6022,Z2253,Z2253⟩,⟨(R Z3023 u60 60),Z7313,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z750,Z4402,Z750,Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5354 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),Z6536,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3311 u124 124),Z7565,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7695,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4534 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1755,Z1755⟩,⟨(R Z2482 u104 104),Z6596,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u72 Z178 72),Z3613,Z7846,(R u72 Z178 72)⟩,⟨Z1138,(R (R Z4926 u79 79) u96 96),Z1138,Z1138⟩,⟨Z1937,(R Z5607 u96 96),Z1937,Z1937⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6831 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z478,Z3824,Z478,Z478⟩,⟨Z1358,(R Z5127 u96 96),Z1358,Z1358⟩,⟨Z2177,Z5807,Z2177,Z2177⟩,⟨(R Z2864 u24 24),Z7084,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4179 u60 60) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1493 93),(R (R Z5264 u79 79) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),(R Z6204 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,Z7492,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,Z7740,(R u1 Z44 1)⟩,⟨Z936,(R (R Z4580 u60 60) u124 124),Z936,Z936⟩,⟨(R u103 Z1809 103),(R Z5455 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2509 113),(R Z6660 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3647,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1183 88),Z4981,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1975,(R Z5659 u96 96),Z1975,Z1975⟩,⟨Z2749,(R Z6863 u52 52),Z2749,Z2749⟩⟩,⟨⟨Z501,Z3861,Z501,Z501⟩,⟨Z1393,Z5173,Z1393,Z1393⟩,⟨Z2207,Z5864,Z2207,Z2207⟩,⟨(R u113 Z2921 113),Z7177,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z605,(R Z4236 u79 79),Z605,Z605⟩,⟨(R u29 Z1509 29),(R (R (R Z5295 u60 60) u79 79) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),(R Z6369 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R Z7523 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z7762,(R u1 Z91 1)⟩,⟨Z997,(R (R Z4698 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1843 u52 52),(R (R Z5506 u60 60) u124 124),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u49 Z2531 49),Z6694,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z314,Z3707,Z314,Z314⟩,⟨(R u93 Z1293 93),(R (R Z5048 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2047,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2047,Z2047⟩,⟨Z2778,Z6948,Z2778,Z2778⟩⟩,⟨⟨Z525,Z3886,Z525,Z525⟩,⟨Z1414,(R (R (R (R Z5205 u60 60) u79 79) u84 84) u124 124),Z1414,Z1414⟩,⟨Z2235,Z5990,Z2235,Z2235⟩,⟨(R Z2994 u124 124),(R Z7257 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4326 u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1566 29),(R Z5323 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2339 45),Z6434,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3268,(R Z7544 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R (R Z7806 u52 52) u104 104),(R u65 Z129 65)⟩,⟨(R Z1116 u24 24),(R (R Z4724 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1871,(R (R Z5578 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2588 49),(R Z6758 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3756,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1333,(R (R Z5077 u84 84) u96 96),Z1333,Z1333⟩,⟨Z2150,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2150,Z2150⟩,⟨(R u103 Z2816 103),Z6990,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z560 u79 79),Z4115,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5242 u79 79),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R Z2268 u60 60),Z6064,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3038,Z7321,Z3038,Z3038⟩⟩,⟨⟨(R u16 Z783 16),(R Z4428 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5364 u84 84) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),Z6544,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7583,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R Z7612 u52 52),(R u1 Z4 1)⟩,⟨(R u16 Z793 16),(R (R Z4458 u60 60) u124 124),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1723,(R (R Z5371 u84 84) u96 96),Z1723,Z1723⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6554,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z155,Z3574,(R Z7816 u104 104),Z155⟩,⟨(R Z1121 u24 24),Z4732,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1906 109),Z5594,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),Z6778,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,Z5093,Z1345,Z1345⟩,⟨Z2158,Z5760,Z2158,Z2158⟩,⟨(R u103 Z2823 103),(R (R Z7010 u52 52) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z565,(R Z4146 u96 96),Z565,Z565⟩,⟨(R u29 Z1477 29),(R Z5248 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2277,Z6082,Z2277,Z2277⟩,⟨(R Z3046 u124 124),Z7350,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,(R Z7710 u104 104),(R u65 Z28 65)⟩,⟨Z904,(R (R (R Z4542 u60 60) u96 96) u124 124),Z904,Z904⟩,⟨Z1762,(R Z5410 u84 84),Z1762,Z1762⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6610 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1165,(R Z4935 u79 79),Z1165,Z1165⟩,⟨Z1947,Z5633,Z1947,Z1947⟩,⟨Z2681,(R Z6842 u52 52),Z2681,Z2681⟩⟩,⟨⟨Z486,Z3830,Z486,Z486⟩,⟨Z1368,(R Z5143 u96 96),Z1368,Z1368⟩,⟨Z2183,(R (R Z5814 u60 60) u124 124),Z2183,Z2183⟩,⟨(R u88 Z2870 88),(R Z7089 u52 52),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z581,(R Z4198 u79 79),Z581,Z581⟩,⟨(R u93 Z1498 93),(R Z5272 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2306 45),Z6218,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,Z7500,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R Z7747 u104 104),(R u65 Z65 65)⟩,⟨Z960,(R (R Z4610 u60 60) u124 124),Z960,Z960⟩,⟨Z1820,(R Z5462 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2514 113),(R Z6670 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3656,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R (R (R Z5009 u60 60) u96 96) u124 124),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u103 Z2021 103),(R (R Z5669 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2757,(R Z6872 u52 52),Z2757,Z2757⟩⟩,⟨⟨Z506,Z3875,Z506,Z506⟩,⟨Z1401,Z5185,Z1401,Z1401⟩,⟨Z2213,(R (R Z5869 u60 60) u124 124),Z2213,Z2213⟩,⟨Z2942,Z7206,Z2942,Z2942⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4244 u60 60) u79 79) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5303 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2328 109),(R Z6380 u52 52),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3242,Z7530,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,Z7779,(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z4706,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,(R (R Z5529 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z6712,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3719,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1311,(R (R Z5057 u79 79) u84 84),Z1311,Z1311⟩,⟨(R Z2056 u8 8),(R Z5739 u96 96),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2783,(R Z6953 u52 52),Z2783,Z2783⟩⟩,⟨⟨Z534,(R Z4058 u84 84),Z534,Z534⟩,⟨Z1421,(R Z5218 u79 79),Z1421,Z1421⟩,⟨Z2240,Z6002,Z2240,Z2240⟩,⟨Z2999,Z7285,Z2999,Z2999⟩⟩,⟨⟨(R Z720 u80 80),Z4352,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z5341 u84 84) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2360 109),(R Z6510 u52 52),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3279,(R Z7553 u52 52),Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,Z7625,(R u1 Z12 1)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z4503 u60 60) u124 124),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1735,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1735,Z1735⟩,⟨(R u16 Z2444 16),Z6576,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R Z164 u8 8),Z3586,Z7826,(R Z164 u8 8)⟩,⟨Z1131,Z4911,Z1131,Z1131⟩,⟨Z1924,(R Z5599 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2613 113),Z6805,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5110,Z1349,Z1349⟩,⟨Z2162,(R (R Z5776 u60 60) u124 124),Z2162,Z2162⟩,⟨(R u103 Z2832 103),(R Z7024 u52 52),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z569,Z4156,Z569,Z569⟩,⟨(R u93 Z1486 93),(R (R (R Z5255 u60 60) u79 79) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2286,(R Z6138 u104 104),Z2286,Z2286⟩,⟨(R Z3050 u124 124),(R Z7385 u52 52),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3380,(R Z7722 u52 52),Z35⟩,⟨Z926,(R Z4547 u96 96),Z926,Z926⟩,⟨(R Z1788 u39 39),(R (R (R Z5415 u60 60) u84 84) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2494 49),(R Z6632 u52 52),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z4949 u60 60) u84 84) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1957,Z5645,Z1957,Z1957⟩,⟨Z2731,(R Z6850 u52 52),Z2731,Z2731⟩⟩,⟨⟨Z492,Z3848,Z492,Z492⟩,⟨Z1381,Z5148,Z1381,Z1381⟩,⟨Z2187,(R (R Z5844 u60 60) u124 124),Z2187,Z2187⟩,⟨Z2877,(R Z7158 u52 52),Z2877,Z2877⟩⟩,⟨⟨Z585,(R (R Z4212 u79 79) u96 96),Z585,Z585⟩,⟨(R u29 Z1502 29),(R Z5280 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R Z6272 u52 52),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3200,(R Z7516 u52 52),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R Z7754 u52 52),(R u65 Z69 65)⟩,⟨(R Z983 u84 84),Z4616,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1827,Z5475,Z1827,Z1827⟩,⟨(R u113 Z2518 113),Z6678,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3674,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1255 29),Z5024,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5699 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2770,Z6877,Z2770,Z2770⟩⟩,⟨⟨Z510,Z3879,Z510,Z510⟩,⟨Z1407,(R (R Z5190 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2220,Z5935,Z2220,Z2220⟩,⟨(R Z2967 u60 60),(R Z7240 u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z618,(R Z4266 u84 84),Z618,Z618⟩,⟨Z1553,(R (R (R Z5307 u60 60) u79 79) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z6406,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3259,Z7534,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3514,(R Z7786 u52 52),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R (R Z4712 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R Z5537 u96 96),Z1860,Z1860⟩,⟨(R u113 Z2556 113),(R Z6742 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3726,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1321,(R Z5061 u79 79),Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R Z5743 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,Z6961,Z2787,Z2787⟩⟩,⟨⟨Z542,(R Z4080 u96 96),Z542,Z542⟩,⟨Z1430,(R Z5226 u79 79),Z1430,Z1430⟩,⟨Z2244,Z6012,Z2244,Z2244⟩,⟨(R Z3020 u60 60),Z7310,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z732 16),Z4362,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1622 16),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u109 Z2364 109),Z6518,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3293,Z7559,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R Z7689 u104 104),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4520 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,(R Z5385 u84 84),Z1751,Z1751⟩,⟨Z2456,Z6584,Z2456,Z2456⟩⟩,⟨⟨(R u72 Z172 72),Z3594,(R Z7836 u52 52),(R u72 Z172 72)⟩,⟨(R u88 Z1135 88),(R (R Z4921 u79 79) u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1934,(R Z5604 u96 96),Z1934,Z1934⟩,⟨(R u113 Z2617 113),Z6813,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z472,Z3820,Z472,Z472⟩,⟨Z1355,Z5117,Z1355,Z1355⟩,⟨Z2171,(R (R Z5787 u60 60) u124 124),Z2171,Z2171⟩,⟨Z2843,Z7039,Z2843,Z2843⟩⟩,⟨⟨Z573,Z4175,Z573,Z573⟩,⟨(R u93 Z1490 93),(R (R Z5261 u79 79) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2292 u124 124),Z6194,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7395,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3386,(R Z7735 u52 52),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),(R (R Z4577 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1797 103),Z5438,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2506 113),Z6652,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3642,Z267,Z267⟩,⟨(R u88 Z1179 88),Z4969,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1972 u104 104),(R (R Z5651 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2743,(R Z6858 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z498,Z3854,Z498,Z498⟩,⟨Z1390,Z5161,Z1390,Z1390⟩,⟨Z2198,(R (R Z5861 u60 60) u124 124),Z2198,Z2198⟩,⟨(R Z2887 u104 104),Z7166,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z599,(R Z4220 u79 79),Z599,Z599⟩,⟨(R u29 Z1506 29),(R Z5284 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),Z6357,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,Z7520,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3472,(R Z7758 u52 52),Z88⟩,⟨Z988,(R (R Z4683 u60 60) u124 124),Z988,Z988⟩,⟨Z1836,(R (R Z5500 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u49 Z2527 49),Z6684,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z3690,Z293,Z293⟩,⟨(R u93 Z1286 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R Z5712 u96 96),Z2041,Z2041⟩,⟨Z2775,Z6903,Z2775,Z2775⟩⟩,⟨⟨Z518,Z3883,Z518,Z518⟩,⟨Z1411,(R (R Z5201 u79 79) u84 84),Z1411,Z1411⟩,⟨Z2229,Z5974,Z2229,Z2229⟩,⟨Z2990,(R Z7249 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4294 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5312 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2336 45),(R Z6428 u52 52),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3264,(R Z7541 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R Z7800 u104 104),(R u65 Z126 65)⟩,⟨Z1095,Z4720,Z1095,Z1095⟩,⟨(R Z1867 u104 104),Z5552,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2575,Z6755,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z380 72),Z3735,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1328,(R Z5069 u79 79),Z1328,Z1328⟩,⟨Z2136,(R (R (R Z5747 u60 60) u96 96) u124 124),Z2136,Z2136⟩,⟨(R Z2810 u39 39),(R Z6984 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z554,(R (R Z4111 u60 60) u124 124),Z554,Z554⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z5236 u79 79) u96 96),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2257,Z6026,Z2257,Z2257⟩,⟨(R Z3024 u60 60),(R Z7314 u52 52),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z778 16),Z4418,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5357 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2385 45),(R Z6538 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7566,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R Z7697 u104 104),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4536 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R Z5404 u84 84),Z1756,Z1756⟩,⟨(R (R Z2483 u80 80) u104 104),Z6600,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u72 Z180 72),Z3614,Z7847,(R u72 Z180 72)⟩,⟨Z1140,(R Z4927 u79 79),Z1140,Z1140⟩,⟨Z1940,Z5612,Z1940,Z1940⟩,⟨(R Z2677 u84 84),Z6832,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,⟨Z1359,Z5133,Z1359,Z1359⟩,⟨Z2178,(R (R Z5808 u60 60) u124 124),Z2178,Z2178⟩,⟨(R (R Z2865 u24 24) u52 52),Z7085,(R (R Z2865 u24 24) u52 52),(R (R Z2865 u24 24) u52 52)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4180 u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1494 93),(R (R (R (R Z5265 u60 60) u79 79) u96 96) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),Z6206,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3169,(R Z7493 u104 104),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R Z7741 u104 104),(R u1 Z45 1)⟩,⟨Z941,Z4594,Z941,Z941⟩,⟨(R u103 Z1810 103),(R Z5457 u96 96),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2510 113),(R Z6662 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3649,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u88 Z1184 88),Z4986,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1976 u104 104),(R (R (R Z5660 u60 60) u96 96) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2750,Z6864,Z2750,Z2750⟩⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,⟨Z1394,(R (R Z5175 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2209,Z5865,Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z7182 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z606,(R Z4239 u79 79),Z606,Z606⟩,⟨(R u29 Z1510 29),(R Z5296 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2323 109),(R Z6370 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3216,Z7524,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R (R Z7770 u52 52) u104 104),(R u1 Z92 1)⟩,⟨Z1003,(R (R Z4699 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1846,(R Z5510 u96 96),Z1846,Z1846⟩,⟨(R u49 Z2532 49),Z6696,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3708,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1299 93),Z5049,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5723 u96 96),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2779,Z6949,Z2779,Z2779⟩⟩,⟨⟨Z528,Z4050,Z528,Z528⟩,⟨Z1415,(R (R Z5211 u79 79) u96 96),Z1415,Z1415⟩,⟨Z2236,Z5992,Z2236,Z2236⟩,⟨(R Z2995 u124 124),(R Z7259 u52 52),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z696,(R Z4328 u96 96),Z696,Z696⟩,⟨(R u29 Z1567 29),(R Z5325 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),Z6436,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3272,(R Z7545 u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R (R Z7807 u52 52) u104 104),(R u65 Z130 65)⟩,⟨(R Z1117 u24 24),(R (R Z4726 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z1879 45),Z5579,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2589 49),Z6763,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3758,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1335,(R Z5079 u84 84),Z1335,Z1335⟩,⟨Z2151,(R (R (R Z5751 u60 60) u96 96) u124 124),Z2151,Z2151⟩,⟨Z2818,Z6994,Z2818,Z2818⟩⟩,⟨⟨(R Z561 u79 79),(R Z4124 u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5243 u79 79),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2269,Z6068,Z2269,Z2269⟩,⟨Z3041,Z7322,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z784 16),Z4434,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5366 u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2398 45),(R Z6546 u52 52),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7587,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R Z7618 u52 52),(R u1 Z5 1)⟩,⟨(R u16 Z796 16),(R (R Z4459 u60 60) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1729,(R (R Z5372 u84 84) u96 96),Z1729,Z1729⟩,⟨(R u109 Z2420 109),Z6556,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z161,Z3575,(R Z7822 u52 52),Z161⟩,⟨(R u88 Z1122 88),(R Z4904 u79 79),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5595 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2604 113),(R Z6798 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1346,Z5097,Z1346,Z1346⟩,⟨Z2159,Z5769,Z2159,Z2159⟩,⟨(R u103 Z2827 103),(R Z7013 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4147 u96 96),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1483 29),(R Z5249 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2279,Z6084,Z2279,Z2279⟩,⟨(R Z3047 u124 124),Z7360,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,(R Z7718 u52 52),(R u65 Z29 65)⟩,⟨Z906,(R (R (R Z4543 u60 60) u96 96) u124 124),Z906,Z906⟩,⟨Z1763,(R Z5411 u84 84),Z1763,Z1763⟩,⟨(R u49 Z2490 49),(R Z6624 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,(R (R Z4941 u84 84) u96 96),Z1167,Z1167⟩,⟨Z1948,(R (R Z5635 u60 60) u124 124),Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z6843,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z488,Z3832,Z488,Z488⟩,⟨Z1369,(R Z5144 u96 96),Z1369,Z1369⟩,⟨Z2184,(R (R Z5815 u60 60) u124 124),Z2184,Z2184⟩,⟨Z2871,Z7092,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z582 16),(R Z4200 u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1499 93),(R (R (R Z5274 u60 60) u79 79) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2312 45),Z6232,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3195,Z7513,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R Z7748 u52 52),(R u65 Z66 65)⟩,⟨Z962,(R (R Z4611 u60 60) u124 124),Z962,Z962⟩,⟨Z1822,Z5464,Z1822,Z1822⟩,⟨(R u113 Z2515 113),(R Z6672 u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3658,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z5010 u96 96),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u103 Z2022 103),Z5673,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2762,(R Z6873 u52 52),Z2762,Z2762⟩⟩,⟨⟨Z507,Z3876,Z507,Z507⟩,⟨Z1403,Z5186,Z1403,Z1403⟩,⟨Z2214,(R (R Z5870 u60 60) u124 124),Z2214,Z2214⟩,⟨Z2946,(R Z7207 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z614 u80 80),(R Z4246 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z5304 u60 60) u79 79) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,Z6382,Z2329,Z2329⟩,⟨Z3245,(R Z7531 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R Z7782 u52 52),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z4708,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z5531,Z1854,Z1854⟩,⟨(R u113 Z2553 113),(R Z6725 u52 52),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3722,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1315,(R Z5058 u79 79),Z1315,Z1315⟩,⟨(R u45 Z2084 45),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,Z6954,Z2784,Z2784⟩⟩,⟨⟨Z536,Z4062,Z536,Z536⟩,⟨Z1424,(R (R (R Z5219 u60 60) u79 79) u124 124),Z1424,Z1424⟩,⟨Z2241,(R Z6006 u52 52),Z2241,Z2241⟩,⟨Z3011,Z7291,Z3011,Z3011⟩⟩,⟨⟨(R Z721 u80 80),Z4356,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1594 93),(R Z5342 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2361 109),(R Z6512 u52 52),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3280,(R Z7554 u52 52),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3327,Z7626,(R u1 Z15 1)⟩,⟨(R u16 (R Z803 u8 8) 16),(R Z4514 u96 96),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1736,(R Z5380 u84 84),Z1736,Z1736⟩,⟨(R u16 Z2453 16),(R Z6578 u52 52),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z165,Z3589,Z7831,Z165⟩,⟨(R u88 Z1132 88),Z4916,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1925,(R Z5601 u96 96),Z1925,Z1925⟩,⟨(R u113 Z2614 113),Z6807,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3774,Z455,Z455⟩,⟨Z1352,(R (R Z5112 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2164,(R (R Z5780 u60 60) u124 124),Z2164,Z2164⟩,⟨(R u103 Z2833 103),(R Z7025 u52 52),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z570 16),Z4163,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1487 93),(R Z5256 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2289 u124 124),(R Z6146 u52 52),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7387 u52 52),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,Z7725,(R u1 Z36 1)⟩,⟨Z927,(R Z4548 u96 96),Z927,Z927⟩,⟨Z1789,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2496 49),Z6634,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z244,Z3637,Z244,Z244⟩,⟨(R u88 Z1175 88),Z4961,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1967,Z5646,Z1967,Z1967⟩,⟨Z2734,Z6851,Z2734,Z2734⟩⟩,⟨⟨Z495,Z3850,Z495,Z495⟩,⟨Z1383,Z5152,Z1383,Z1383⟩,⟨Z2188,(R (R Z5850 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u88 Z2879 88),(R Z7160 u52 52),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z593,(R Z4213 u79 79),Z593,Z593⟩,⟨(R u29 Z1503 29),(R Z5281 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),Z6274,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3202,Z7517,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R Z7755 u52 52),(R u65 Z70 65)⟩,⟨(R Z984 u84 84),Z4659,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1829,Z5476,Z1829,Z1829⟩,⟨(R u113 Z2519 113),Z6681,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3675,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1261 29),(R (R Z5026 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5700,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2771,Z6880,Z2771,Z2771⟩⟩,⟨⟨Z511,Z3880,Z511,Z511⟩,⟨Z1408,(R (R Z5191 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2223,Z5958,Z2223,Z2223⟩,⟨(R Z2970 u60 60),Z7241,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4270 u84 84) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),(R Z5308 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z6416,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3260,Z7538,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,Z7789,(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z4714,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,(R Z5538 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z6747,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3729,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1322,(R (R Z5062 u79 79) u96 96),Z1322,Z1322⟩,⟨(R u109 Z2122 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2796,Z6969,Z2796,Z2796⟩⟩,⟨⟨Z546,Z4086,Z546,Z546⟩,⟨(R Z1437 u60 60),(R Z5230 u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2246,Z6014,Z2246,Z2246⟩,⟨(R Z3021 u60 60),Z7311,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z733 16),Z4364,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u16 Z1625 16),(R (R Z5352 u84 84) u96 96),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2365 109),Z6520,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3298,Z7560,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R Z7691 u52 52),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4526 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1753,(R Z5388 u84 84),Z1753,Z1753⟩,⟨Z2467,Z6588,Z2467,Z2467⟩⟩,⟨⟨(R u72 Z174 72),Z3595,(R Z7841 u52 52),(R u72 Z174 72)⟩,⟨(R u88 Z1136 88),(R Z4922 u79 79),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1935,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1935,Z1935⟩,⟨Z2660,Z6817,Z2660,Z2660⟩⟩,⟨⟨Z475,Z3821,Z475,Z475⟩,⟨Z1356,Z5122,Z1356,Z1356⟩,⟨Z2175,Z5797,Z2175,Z2175⟩,⟨Z2854,Z7054,Z2854,Z2854⟩⟩,⟨⟨Z574,Z4176,Z574,Z574⟩,⟨(R u93 Z1491 93),(R (R Z5262 u79 79) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u124 124),Z6198,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7490,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3390,Z7736,(R u1 Z40 1)⟩,⟨(R Z933 u84 84),(R (R Z4578 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1798 103),Z5441,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2507 113),(R Z6654 u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3644,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u88 Z1180 88),(R (R Z4976 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1973 u104 104),(R Z5654 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2744,(R Z6860 u104 104),Z2744,Z2744⟩⟩,⟨⟨Z499,Z3856,Z499,Z499⟩,⟨Z1391,(R (R Z5162 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2199,Z5862,Z2199,Z2199⟩,⟨Z2893,Z7170,Z2893,Z2893⟩⟩,⟨⟨Z600,(R Z4227 u79 79),Z600,Z600⟩,⟨(R u29 Z1507 29),(R Z5293 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),Z6358,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,Z7521,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,Z7760,(R u1 Z89 1)⟩,⟨Z991,Z4694,Z991,Z991⟩,⟨(R Z1839 u52 52),Z5501,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u49 Z2528 49),Z6688,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z298,Z3691,Z298,Z298⟩,⟨(R u93 Z1287 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2042,Z2042⟩,⟨Z2776,Z6918,Z2776,Z2776⟩⟩,⟨⟨Z519,Z3884,Z519,Z519⟩,⟨Z1412,(R (R Z5203 u79 79) u84 84),Z1412,Z1412⟩,⟨Z2232,Z5978,Z2232,Z2232⟩,⟨Z2991,(R Z7251 u52 52),Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5318 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),Z6430,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3266,(R Z7542 u104 104),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3533,(R (R Z7803 u52 52) u104 104),(R u65 Z127 65)⟩,⟨Z1101,(R (R Z4722 u60 60) u124 124),Z1101,Z1101⟩,⟨(R Z1869 u104 104),Z5554,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2586 49),(R Z6756 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3737,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1329,(R (R (R Z5070 u60 60) u79 79) u124 124),Z1329,Z1329⟩,⟨Z2138,(R Z5748 u96 96),Z2138,Z2138⟩,⟨(R Z2813 u39 39),(R Z6986 u52 52),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z558,(R (R Z4112 u60 60) u124 124),Z558,Z558⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5238 u79 79),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R Z2266 u60 60),Z6028,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3025,Z7317,Z3025,Z3025⟩⟩,⟨⟨(R u16 Z780 16),Z4422,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5359 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2386 45),(R Z6540 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7580 u104 104),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,(R Z7699 u52 52),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4538 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1759,Z1759⟩,⟨(R Z2484 u80 80),(R Z6604 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z182,Z3615,Z7848,Z182⟩,⟨Z1146,(R Z4928 u79 79),Z1146,Z1146⟩,⟨Z1943,(R (R Z5614 u60 60) u124 124),Z1943,Z1943⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6833 u52 52),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z482,Z3826,Z482,Z482⟩,⟨Z1360,(R (R Z5135 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2179,Z5809,Z2179,Z2179⟩,⟨(R (R Z2866 u24 24) u52 52),Z7086,(R (R Z2866 u24 24) u52 52),(R (R Z2866 u24 24) u52 52)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4190 u79 79) u84 84),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1495 93),(R (R Z5267 u79 79) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2301 45),(R Z6210 u52 52),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3180,Z7494,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,(R (R Z7742 u52 52) u104 104),(R u65 Z62 65)⟩,⟨Z943,Z4596,Z943,Z943⟩,⟨Z1815,(R Z5459 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2511 113),(R Z6664 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3651,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1193,(R (R Z4988 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u103 Z2015 103),(R Z5661 u96 96),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2752,(R Z6869 u52 52),Z2752,Z2752⟩⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,⟨Z1395,(R (R Z5180 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2210,(R (R Z5866 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u113 Z2928 113),Z7187,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z607,(R Z4240 u79 79),Z607,Z607⟩,⟨(R u93 Z1531 93),(R (R (R Z5300 u60 60) u79 79) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),(R Z6371 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3233,(R Z7525 u52 52),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,(R Z7773 u104 104),(R u1 Z99 1)⟩,⟨(R (R Z1011 u24 24) u52 52),(R (R Z4700 u60 60) u124 124),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1847,Z5516,Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z6702,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3710,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1304,(R (R Z5051 u60 60) u124 124),Z1304,Z1304⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5734 u96 96),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2780,Z6950,Z2780,Z2780⟩⟩,⟨⟨Z530,Z4052,Z530,Z530⟩,⟨Z1416,(R Z5213 u79 79),Z1416,Z1416⟩,⟨Z2237,Z5994,Z2237,Z2237⟩,⟨(R Z2996 u124 124),(R (R Z7266 u52 52) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z714,Z4334,Z714,Z714⟩,⟨(R u29 Z1568 29),(R (R Z5329 u84 84) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z6448,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3273,(R Z7546 u52 52),Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z139,Z3564,(R Z7809 u104 104),Z139⟩,⟨(R Z1118 u24 24),(R (R Z4727 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z1880 45),Z5580,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2590 49),Z6768,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z406,Z3759,Z406,Z406⟩,⟨Z1337,(R Z5083 u84 84),Z1337,Z1337⟩,⟨Z2152,(R Z5752 u96 96),Z2152,Z2152⟩,⟨(R u103 Z2819 103),(R Z6995 u52 52),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z562,(R Z4126 u84 84),Z562,Z562⟩,⟨(R u29 Z1470 29),(R (R (R Z5244 u60 60) u79 79) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2272,(R Z6070 u104 104),Z2272,Z2272⟩,⟨Z3042,(R Z7326 u52 52),Z3042,Z3042⟩⟩,⟨⟨(R u16 Z787 16),Z4442,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5368 u84 84) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),(R Z6548 u52 52),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3317,Z7596,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3323,(R Z7620 u52 52),(R u1 Z8 1)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z4470 u96 96),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1730,(R Z5373 u84 84),Z1730,Z1730⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6568,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3581,Z7824,(R Z162 u8 8)⟩,⟨(R u88 Z1124 88),(R Z4905 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5596,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2605 113),(R Z6800 u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3767,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z5098,Z1347,Z1347⟩,⟨Z2160,(R (R Z5771 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u103 Z2829 103),(R Z7015 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z567,(R Z4148 u96 96),Z567,Z567⟩,⟨(R u93 Z1484 93),(R Z5252 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2281,Z6100,Z2281,Z2281⟩,⟨(R Z3048 u124 124),Z7361,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R Z7719 u52 52),(R u65 Z31 65)⟩,⟨Z907,(R (R (R Z4544 u60 60) u96 96) u124 124),Z907,Z907⟩,⟨Z1765,(R Z5413 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2492 49),(R Z6628 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3632,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1169 u24 24),(R Z4943 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1950,Z5643,Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z6845,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,Z3842,Z489,Z489⟩,⟨Z1370,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1370,Z1370⟩,⟨Z2185,Z5842,Z2185,Z2185⟩,⟨(R u88 Z2873 88),Z7093,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4206 u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1500,(R Z5278 u79 79),Z1500,Z1500⟩,⟨(R u109 Z2313 109),(R Z6264 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3197,(R Z7514 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,Z7749,(R u65 Z67 65)⟩,⟨Z979,(R (R Z4612 u60 60) u124 124),Z979,Z979⟩,⟨Z1823,(R (R Z5470 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2516 113),Z6674,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3671,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u96 96),Z5014,(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5675,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2763,Z6875,Z2763,Z2763⟩⟩,⟨⟨Z508,Z3877,Z508,Z508⟩,⟨Z1404,(R (R Z5187 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2217,Z5871,Z2217,Z2217⟩,⟨Z2952,Z7208,Z2952,Z2952⟩⟩,⟨⟨(R Z616 u80 80),(R Z4248 u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5305 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2330 45),Z6386,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3246,Z7532,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R Z7784 u52 52),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R (R Z4710 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,(R Z5532 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6729,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3724,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1316,(R Z5059 u79 79),Z1316,Z1316⟩,⟨(R u109 Z2110 109),(R Z5741 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,Z6957,Z2785,Z2785⟩⟩,⟨⟨Z537,Z4063,Z537,Z537⟩,⟨Z1425,(R Z5220 u79 79),Z1425,Z1425⟩,⟨Z2242,(R Z6008 u52 52),Z2242,Z2242⟩,⟨Z3016,Z7307,Z3016,Z3016⟩⟩,⟨⟨Z722,(R (R Z4358 u60 60) u124 124),Z722,Z722⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5345 u84 84),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u109 Z2362 109),Z6514,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3284,(R Z7555 u52 52),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,Z7630,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4518 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,(R Z5383 u84 84),Z1737,Z1737⟩,⟨(R u16 Z2454 16),(R Z6580 u52 52),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R Z166 u8 8),Z3591,(R Z7834 u52 52),(R Z166 u8 8)⟩,⟨(R u88 Z1133 88),(R (R Z4918 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1930,(R Z5602 u96 96),Z1930,Z1930⟩,⟨(R u113 Z2615 113),(R Z6810 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,⟨Z1353,Z5115,Z1353,Z1353⟩,⟨Z2166,(R (R Z5783 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2835,(R Z7026 u52 52),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z571 16),Z4170,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1488 93),(R (R Z5258 u79 79) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2290,(R Z6148 u52 52),Z2290,Z2290⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7390,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3384,Z7726,(R u1 Z37 1)⟩,⟨(R Z930 u84 84),(R Z4550 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1791 u39 39),(R Z5417 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2497 49),Z6638,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3639,Z247,Z247⟩,⟨(R u88 Z1177 88),(R (R Z4963 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1969,(R (R Z5647 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2737,Z6853,Z2737,Z2737⟩⟩,⟨⟨Z496,Z3852,Z496,Z496⟩,⟨Z1388,(R (R Z5154 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2189,(R (R Z5851 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u88 Z2881 88),(R Z7162 u52 52),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z594,(R Z4215 u79 79),Z594,Z594⟩,⟨(R u29 Z1504 29),(R (R (R Z5282 u60 60) u79 79) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),Z6292,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,Z7518,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3469,(R Z7756 u52 52),(R u65 Z71 65)⟩,⟨(R Z985 u84 84),(R (R Z4662 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1831,Z5489,Z1831,Z1831⟩,⟨(R u113 Z2521 113),Z6682,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z290,Z3677,Z290,Z290⟩,⟨Z1278,Z5036,Z1278,Z1278⟩,⟨(R (R u103 Z2028 103) u104 104),Z5701,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2772,Z6883,Z2772,Z2772⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1409,(R (R (R Z5197 u79 79) u84 84) u96 96),Z1409,Z1409⟩,⟨Z2224,Z5962,Z2224,Z2224⟩,⟨Z2979,(R Z7242 u52 52),Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4274 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),(R (R (R Z5310 u60 60) u79 79) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),(R Z6420 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3261,(R Z7539 u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R (R Z7797 u52 52) u104 104),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z4715,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u104 104),(R (R (R Z5539 u60 60) u96 96) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2558 113),Z6753,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3732,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1323,(R Z5064 u79 79),Z1323,Z1323⟩,⟨(R u109 Z2128 109),(R Z5745 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2808 u39 39),Z6970,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z547,Z4102,Z547,Z547⟩,⟨(R Z1438 u60 60),(R (R (R Z5232 u60 60) u79 79) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2247,Z6018,Z2247,Z2247⟩,⟨(R Z3022 u60 60),(R Z7312 u104 104),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z741,(R Z4378 u96 96),Z741,Z741⟩,⟨(R Z1628 u24 24),(R Z5353 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2382,Z6532,Z2382,Z2382⟩,⟨Z3304,Z7563,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z7692,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4528 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,(R Z5398 u84 84),Z1754,Z1754⟩,⟨Z2473,Z6592,Z2473,Z2473⟩⟩,⟨⟨Z176,Z3596,Z7844,Z176⟩,⟨(R u88 Z1137 88),(R Z4925 u79 79),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1936,(R Z5606 u96 96),Z1936,Z1936⟩,⟨(R Z2675 u124 124),Z6829,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z477,Z3823,Z477,Z477⟩,⟨Z1357,(R (R Z5124 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2176,(R (R Z5799 u60 60) u124 124),Z2176,Z2176⟩,⟨(R (R Z2862 u24 24) u52 52),Z7082,(R (R Z2862 u24 24) u52 52),(R (R Z2862 u24 24) u52 52)⟩⟩,⟨⟨Z575,(R (R Z4178 u60 60) u124 124),Z575,Z575⟩,⟨(R u93 Z1492 93),(R (R Z5263 u79 79) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2294 u124 124),(R Z6202 u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7491,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3405,Z7738,(R u1 Z42 1)⟩,⟨Z934,(R (R Z4579 u60 60) u124 124),Z934,Z934⟩,⟨Z1800,(R Z5443 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2508 113),(R Z6656 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3645,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1181 88),Z4979,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1974 u104 104),(R Z5658 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2748,(R Z6862 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z500,Z3857,Z500,Z500⟩,⟨Z1392,Z5163,Z1392,Z1392⟩,⟨Z2204,(R (R Z5863 u60 60) u124 124),Z2204,Z2204⟩,⟨(R u49 Z2895 49),Z7174,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z601,(R Z4234 u79 79),Z601,Z601⟩,⟨(R u29 Z1508 29),(R Z5294 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2321 109),Z6359,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z7522,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,Z7761,(R u1 Z90 1)⟩,⟨Z992,Z4696,Z992,Z992⟩,⟨(R Z1842 u52 52),(R (R Z5503 u60 60) u124 124),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u49 Z2530 49),Z6690,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3696,Z300,Z300⟩,⟨(R u93 Z1292 93),Z5047,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,(R Z5720 u96 96),Z2044,Z2044⟩,⟨Z2777,Z6946,Z2777,Z2777⟩⟩,⟨⟨Z522,Z3885,Z522,Z522⟩,⟨Z1413,(R (R Z5204 u79 79) u84 84),Z1413,Z1413⟩,⟨Z2233,Z5986,Z2233,Z2233⟩,⟨(R Z2993 u124 124),Z7256,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z671,(R (R (R Z4303 u60 60) u84 84) u124 124),Z671,Z671⟩,⟨(R u29 Z1565 29),(R Z5322 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2338 45),Z6432,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3267,(R Z7543 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R (R Z7805 u52 52) u104 104),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z4723 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1870 u104 104),Z5577,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2587 49),Z6757,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3739,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1330,(R Z5071 u79 79),Z1330,Z1330⟩,⟨Z2145,(R Z5749 u96 96),Z2145,Z2145⟩,⟨Z2815,Z6987,Z2815,Z2815⟩⟩,⟨⟨(R Z559 u79 79),Z4114,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5240 u79 79),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2267 u60 60),Z6062,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3037,Z7318,Z3037,Z3037⟩⟩,⟨⟨(R u16 Z781 16),(R Z4426 u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2394 45),Z6543,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3314 u96 96),(R Z7582 u52 52),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R (R Z7706 u52 52) u104 104),(R u65 Z26 65)⟩,⟨Z883,(R Z4540 u96 96),Z883,Z883⟩,⟨Z1760,(R Z5408 u84 84),Z1760,Z1760⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6606 u52 52) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u72 Z185 72),Z3617,Z7849,(R u72 Z185 72)⟩,⟨Z1148,(R Z4932 u79 79),Z1148,Z1148⟩,⟨Z1945,Z5618,Z1945,Z1945⟩,⟨(R (R Z2679 u84 84) u124 124),Z6834,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z483,Z3827,Z483,Z483⟩,⟨Z1362,(R Z5139 u96 96),Z1362,Z1362⟩,⟨Z2180,(R (R Z5811 u60 60) u124 124),Z2180,Z2180⟩,⟨Z2867,(R Z7087 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z579,(R Z4194 u79 79),Z579,Z579⟩,⟨(R u93 Z1496 93),(R Z5268 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2302 45),(R Z6212 u52 52),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3181,(R Z7495 u52 52),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,(R Z7743 u104 104),(R u65 Z63 65)⟩,⟨Z957,Z4602,Z957,Z957⟩,⟨Z1818,(R Z5460 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2512 113),(R Z6666 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3652,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1200,(R (R Z4999 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u103 Z2016 103),(R Z5662 u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2754,(R Z6870 u52 52),Z2754,Z2754⟩⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,⟨Z1396,Z5183,Z1396,Z1396⟩,⟨Z2211,(R (R Z5867 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u113 Z2933 113),Z7202,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z611,(R (R (R Z4242 u60 60) u79 79) u124 124),Z611,Z611⟩,⟨(R u93 Z1532 93),(R Z5301 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),(R Z6372 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3234,Z7528,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R Z7776 u52 52),(R u1 Z100 1)⟩,⟨(R (R Z1015 u24 24) u52 52),Z4702,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z1848,(R Z5521 u96 96),Z1848,Z1848⟩,⟨(R u113 Z2550 113),Z6705,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3716,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1307,(R (R Z5054 u60 60) u124 124),Z1307,Z1307⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R (R Z5735 u60 60) u96 96) u124 124),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2781,(R Z6951 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z531,(R Z4054 u79 79),Z531,Z531⟩,⟨Z1418,(R Z5215 u79 79),Z1418,Z1418⟩,⟨Z2238,Z5996,Z2238,Z2238⟩,⟨Z2997,(R Z7279 u52 52),Z2997,Z2997⟩⟩,⟨⟨(R Z718 u80 80),Z4336,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5335 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2358 109),Z6500,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3274,Z7549,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z141,Z3566,(R Z7810 u104 104),Z141⟩,⟨(R Z1119 u24 24),(R (R Z4728 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5587 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2591 49),(R Z6773 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3761,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1343,Z1343⟩,⟨Z2156,Z5756,Z2156,Z2156⟩,⟨(R u103 Z2821 103),Z7000,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z563 u79 79),Z4130,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1473 29),(R Z5245 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2273,(R Z6078 u52 52),Z2273,Z2273⟩,⟨Z3043,Z7327,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z789 16),Z4450,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5369 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6550,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3318,(R (R Z7606 u52 52) u104 104),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31348 ok31348)
