import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s37916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 1130534360165761072) (lf 57349)) (node (lf 4362330137) (lf 14362001443) (lf 82470352125974) (lf 4362330137)) (node (lf 1581247) (lf 6715398556030482104350) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 954868681635692608) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7305658333200028598407) (lf 734172511369134104) (lf 138004547928172) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 7822131139562495524888) (lf 792724801801551910) (lf 59926672416781)) (node (lf 57730333745161) (lf 1144001175227334686) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590573) (lf 139653010145376) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14027202701) (lf 864780749256523806) (lf 1062924286769856520) (lf 14027202701)) (node (lf 62126769446957) (lf 918817894384107544) (lf 8781587036667273412678) (lf 62126769446957)) (node (lf 16309215443) (lf 810743597954924590) (lf 16309215443) (lf 16309215443)) (node (lf 14020088513050675216444) (lf 85221547114508) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118208171548823) (lf 98963563241524) (lf 1062927585304739854) (lf 118208171548823)) (node (lf 417835) (lf 810733702350274588) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 9371864822732938641460) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522845) (lf 137998776467478) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3539297) (lf 1130533261996294212) (lf 1335435)) (node (lf 1400995) (lf 963886874261880867) (lf 747687706016137252) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 810734801861902366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 117661166649416) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 10939990040) (lf 8707529810309797806088) (lf 13624254603)) (node (lf 130304812916909) (lf 9297933715856727310360) (lf 1062940779444273190) (lf 130304812916909)) (node (lf 1679437) (lf 9297969755648862617644) (lf 1679437) (lf 1679437)) (node (lf 139654017663206) (lf 9372081019704308629600) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7748434236364146507923) (lf 89620801781790) (lf 792710507210866700) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 9371909843336049639448) (lf 129749620686936) (lf 16308920467)) (node (lf 121510330671253) (lf 9371810776238875213870) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114833121) (lf 882790748645785614) (lf 17114833121) (lf 17114833121))) (node (node (lf 7896026205551422750854) (lf 900825483422752832) (lf 792714905257377812) (lf 7896026205551422750854)) (node (lf 2056363) (lf 8265006121918684200988) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 8265006136212335362102) (lf 1810525) (lf 1810525)) (node (lf 3359023) (lf 891802896575283236) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 1130534361642156102) (lf 9463472261)) (node (lf 3154436103) (lf 1144037459110920227) (lf 882795694837497892) (lf 3154436103)) (node (lf 1630279) (lf 8265006123018195828766) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 9372081006510169096264) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988677) (lf 774708756574732316) (lf 747672311913824264) (lf 11610988677)) (node (lf 61026049777679) (lf 7822230218754297856024) (lf 8781587024572645507120) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 109962706092076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312605488510992464) (lf 1130511267736879112) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516339658901) (lf 11543273516) (lf 8781325797102559870990) (lf 99516339658901)) (node (lf 1499191) (lf 7895918118056491204636) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 138550143057966) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 738675560972320788) (lf 3326211) (lf 3326211))) (node (node (lf 84122707067016) (lf 1144019869408149568) (lf 1071938082557460500) (lf 84122707067016)) (node (lf 12685058221) (lf 117658213859356) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 138550679928886) (lf 16980353237) (lf 16980353237)) (node (lf 3473729) (lf 792724804284579878) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543626759) (lf 3375485) (lf 130849266401307) (lf 1543626759)) (node (lf 3288637449) (lf 7526974227183351070744) (lf 90167873044516) (lf 3288637449)) (node (lf 40136939708425) (lf 10604118046) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 1008918474234003532) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215997190170861574) (lf 963856087936163868) (lf 8781532959386884407304) (lf 1215997190170861574)) (node (lf 131403384938639) (lf 105563317338136) (lf 8781541999571487998020) (lf 131403384938639)) (node (lf 62128917192781) (lf 8265096202707324796972) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826975031351) (lf 137997837058056) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650343447) (lf 13087653934) (lf 792711605648752654) (lf 30238650343447)) (node (lf 12953510069) (lf 9371720694350722990108) (lf 12953510069) (lf 12953510069)) (node (lf 53332287234073) (lf 8264961099116549947444) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 137998642249748) (lf 3162383) (lf 3162383))) (node (node (lf 990895282651873420) (lf 13690830915) (lf 7305703369191469744150) (lf 990895282651873420)) (node (lf 8523341871) (lf 9371954881531346681884) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 9371846814931498893376) (lf 17114587351) (lf 17114587351)) (node (lf 3375437) (lf 91269867929638) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 891820483057057819) (lf 155659)) (node (lf 6509797401) (lf 15033172035) (lf 1071939182069088278) (lf 6509797401)) (node (lf 565315) (lf 7822203200455068467230) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 963875880890449984) (lf 1876163) (lf 1876163))) (node (node (lf 10268778631) (lf 711652308504789016) (lf 138004682162286) (lf 10268778631)) (node (lf 90673421238059478307651596) (lf 9297870665461944008728) (lf 891803991590617126) (lf 90673421238059478307651596)) (node (lf 114912455598217) (lf 7379481350381815316524) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930598572) (lf 963886876006727764) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 936845489046913160) (lf 918841536971112478) (lf 7674512144379207122956) (lf 936845489046913160)) (node (lf 12953460911) (lf 117657945423896) (lf 1062958370959196230) (lf 12953460911)) (node (lf 1744981) (lf 100067235512366) (lf 1744981) (lf 1744981)) (node (lf 1139548160517701820) (lf 1062934733606715404) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 100615985488019) (lf 864791194952532022) (lf 7231862348601457147924) (lf 100615985488019)) (node (lf 1548467) (lf 7527091322972686172188) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 12080513076) (lf 2056413) (lf 2056413)) (node (lf 3211553) (lf 85222218432534) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 138001863573572) (lf 7158066364012550996100)) (node (lf 6778363941) (lf 116559172206676) (lf 792723700276658212) (lf 6778363941)) (node (lf 112713432342661) (lf 7527091324072197799966) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 139651399532616) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 954846689523949592) (lf 8707538817509052563464) (lf 1155085)) (node (lf 130303739076749) (lf 7527055291976643887128) (lf 882802290967740464) (lf 130303739076749)) (node (lf 42336231399437) (lf 8264961094718503436332) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654017630382) (lf 1130480481410842632) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801187861) (lf 1144001175226966046) (lf 882782499758440460) (lf 46732801187861)) (node (lf 64324987412517) (lf 1134990677303492632) (lf 1071986461069115480) (lf 64324987412517)) (node (lf 117112082825364) (lf 8265042160611307880494) (lf 117112082825364) (lf 117112082825364)) (node (lf 2072801) (lf 1130512367651176462) (lf 2072801) (lf 2072801))) (node (node (lf 48929945346069) (lf 12886237248) (lf 7674728321559367811092) (lf 48929945346069)) (node (lf 4362575925) (lf 109961632350236) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 109963377180726) (lf 6510321693) (lf 6510321693)) (node (lf 3391797) (lf 137999715860516) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 114359612014672) (lf 10000375941)) (node (lf 127005875364007) (lf 138546787516483) (lf 8707755005684329529380) (lf 127005875364007)) (node (lf 127008023060679) (lf 109961766567966) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 13691125836) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758734477) (lf 810737553593761820) (lf 7231916385199915925512) (lf 13758734477)) (node (lf 91277957943850287122169870) (lf 9297969744653746339864) (lf 96764942811184) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 112161729380396) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312604388730732592) (lf 74772696489992) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136316053) (lf 963864884029186092) (lf 7305649321597894688782) (lf 117110136316053)) (node (lf 11437260579116744491030) (lf 9371657643955939688476) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060220809366) (lf 954858786031042606) (lf 122060220809366) (lf 122060220809366)) (node (lf 3514795) (lf 792718756500865044) (lf 3514795) (lf 3514795))) (node (node (lf 221195) (lf 13422362691) (lf 7231862349700968775702) (lf 221195)) (node (lf 16980091053) (lf 139648446742556) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 963870383332311094) (lf 16980353181) (lf 16980353181)) (node (lf 3178821) (lf 1130511269750145062) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 3473789) (lf 16845291608) (lf 4764917767)) (node (lf 1400875) (lf 8264843990133075312664) (lf 90167873175588) (lf 1400875)) (node (lf 57730333745223) (lf 8265096195010743402526) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930667) (lf 9372081008709192351820) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10671480967) (lf 85769423708188) (lf 8707754990291166740488) (lf 10671480967)) (node (lf 8781505959783715651726) (lf 864774698855563288) (lf 8781587035567761784900) (lf 8781505959783715651726)) (node (lf 1513271052884082760) (lf 9298122878036193493036) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13798732086115580952630) (lf 738675560435449868) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 47832446984211) (lf 95668451278894) (lf 7305793436785970806798) (lf 47832446984211)) (node (lf 1581239) (lf 7527055294175667142684) (lf 1581239) (lf 1581239)) (node (lf 12691792317210438467608) (lf 7822284277342989189172) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326223) (lf 85222084231188) (lf 3326223) (lf 3326223))) (node (node (lf 34636696838159) (lf 963882481382768716) (lf 8707655918795945803798) (lf 34636696838159)) (node (lf 12953575583) (lf 6420241643651337650206) (lf 12953575583) (lf 12953575583)) (node (lf 6510338137) (lf 8265060184905422045248) (lf 6510338137) (lf 6510338137)) (node (lf 3490125) (lf 882802294390292528) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 936856485035114564) (lf 1204357)) (node (lf 1297089471254331416) (lf 1597552) (lf 7231871364596804927524) (lf 1297089471254331416)) (node (lf 1614019) (lf 9297942726354516951070) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 9298167925027583557696) (lf 1892547) (lf 1892547))) (node (node (lf 13490004101) (lf 810731500307120152) (lf 639585920856735752) (lf 13490004101)) (node (lf 97318390292621) (lf 6715389545532692463640) (lf 8707800042780114944038) (lf 97318390292621)) (node (lf 110514207752328) (lf 8264925065921484406828) (lf 110514207752328) (lf 110514207752328)) (node (lf 1135037413527748780) (lf 9298167936022699835476) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1204243) (lf 954849988058832926) (lf 7231862344203410636812) (lf 1204243)) (node (lf 3691421747) (lf 139648178307096) (lf 1062958371630317638) (lf 3691421747)) (node (lf 64327403610133) (lf 819750797209681966) (lf 64327403610133) (lf 64327403610133)) (node (lf 14093884496544902529118) (lf 137998105477132) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118208171532423) (lf 13087719478) (lf 738671709728833556) (lf 118208171532423)) (node (lf 1564851) (lf 8264961085922410414108) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 9298167918430513791028) (lf 2056415) (lf 2056415)) (node (lf 3227943) (lf 747687708499165220) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3260777) (lf 1130517868967493702) (lf 2483101701)) (node (lf 125905692565637) (lf 117655261069379) (lf 792723702155706404) (lf 125905692565637)) (node (lf 125908377247941) (lf 819742001116659742) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 9298113886230101524552) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797112474035109892) (lf 1008889885857701912) (lf 738665111585325064) (lf 9887797112474035109892)) (node (lf 8707709976289488486540) (lf 8264925054926368129048) (lf 891809489148756016) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 7527136367765052981292) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946225) (lf 698140414741495816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 83418980840616371656237060) (lf 819749694678155308) (lf 936825696092291084) (lf 83418980840616371656237060)) (node (lf 11363716799950764785684) (lf 6420178592157042720796) (lf 130849803452520) (lf 11363716799950764785684)) (node (lf 52232775720983) (lf 8265060175009817395246) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 85221681463310) (lf 3162371) (lf 3162371))) (node (node (lf 1677893641) (lf 963875879145463872) (lf 891794097059708948) (lf 1677893641)) (node (lf 4094074925) (lf 112160655638556) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 7896125297933001785398) (lf 8389369933) (lf 8389369933)) (node (lf 3424567) (lf 137999715991588) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3162487) (lf 1130534362313244752) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1144052852273938499) (lf 936838889426518052) (lf 1035927981061849222)) (node (lf 963880284776317062) (lf 7896125284738862252062) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15503777959) (lf 8265096220299510841420) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552966797) (lf 878307490923020316) (lf 792708308187611144) (lf 112711552966797)) (node (lf 105015240155303) (lf 100065759117336) (lf 8781713125362212110384) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 918828889500385324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329300565) (lf 137997836943368) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 6641530511650192507012) (lf 94565516730412) (lf 8707601871202370748430) (lf 6641530511650192507012)) (node (lf 11437512784544503480342) (lf 7379472334386467536924) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287348821) (lf 9298122879135705120814) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 1130511268542185492) (lf 3227913) (lf 3227913))) (node (node (lf 1269899) (lf 963880282359513160) (lf 738672809240461334) (lf 1269899)) (node (lf 4362592311) (lf 9298113862040845713436) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 9298167919530025418806) (lf 8523620447) (lf 8523620447)) (node (lf 3293509) (lf 1130517866820010022) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 138004682096744) (lf 11208302727)) (node (lf 11611234443) (lf 6346391613663047041048) (lf 7231916401692590342182) (lf 11611234443)) (node (lf 57729796874309) (lf 8265105202209998159902) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930605) (lf 138552693194836) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722761) (lf 1144003926019784732) (lf 8707800026287440527368) (lf 9597722761)) (node (lf 3288719405) (lf 7822320290746845429784) (lf 1062957271447568452) (lf 3288719405)) (node (lf 14027432137) (lf 9371954890327439704108) (lf 14027432137) (lf 14027432137)) (node (lf 1007723) (lf 1130494775330652172) (lf 1007723) (lf 1007723))) (node (node (lf 84023517438318590189256710) (lf 864790088998453300) (lf 891790797451083790) (lf 84023517438318590189256710)) (node (lf 1581209) (lf 783712104586002460) (lf 1581209) (lf 1581209)) (node (lf 761931) (lf 9298023803242437673012) (lf 761931) (lf 761931)) (node (lf 3162391) (lf 1130500273559961622) (lf 3162391) (lf 3162391))) (node (node (lf 855771350710796430) (lf 112157702848579) (lf 882787997316579350) (lf 855771350710796430)) (node (lf 17114325175) (lf 7527046288075924013086) (lf 17114325175) (lf 17114325175)) (node (lf 15101321425) (lf 116561118134336) (lf 15101321425) (lf 15101321425)) (node (lf 3375445) (lf 936845489918836784) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 138001863344196) (lf 1204359)) (node (lf 352291) (lf 16913031292) (lf 747687705076613156) (lf 352291)) (node (lf 1613893) (lf 98966650126366) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 9372081002112122585152) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 878307490654584856) (lf 7305577260705321746440) (lf 1138699)) (node (lf 103915728511141) (lf 7822194189957278826520) (lf 1062940778773151782) (lf 103915728511141)) (node (lf 15772262603) (lf 7527082324569524437036) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 1008923971792142422) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 963877533244899358) (lf 738667311682322444) (lf 14161191059)) (node (lf 12148170899) (lf 9298113859841822457880) (lf 1062963868517335120) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 7822284274044454305838) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 115457101795695841518534718) (lf 738675560569667598) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7895918115861830975622) (lf 100066497790006) (lf 7674593213570546450452) (lf 7895918115861830975622)) (node (lf 1466539) (lf 7527136358968959959068) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 7527136373262611120182) (lf 1728667) (lf 1728667)) (node (lf 3391789) (lf 792723702625468452) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 108862053875782) (lf 4630618117)) (node (lf 1026919682161262724) (lf 123156241973344) (lf 882795692824231972) (lf 1026919682161262724)) (node (lf 7822338331541218279556) (lf 7527136360068471586846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 9298167929425630068808) (lf 1892455) (lf 1892455))) (node (node (lf 13758472331) (lf 1134996726496591896) (lf 738665113464373256) (lf 13758472331)) (node (lf 26941189316623) (lf 6715425574329711493144) (lf 891809491162021936) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 8265006130714777223212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722695761) (lf 1130494775062216712) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339626131) (lf 918828892922937388) (lf 1062926485793112076) (lf 99516339626131)) (node (lf 12685058213) (lf 7379409283991684235292) (lf 12685058213) (lf 12685058213)) (node (lf 65426780905495) (lf 116559910174766) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 1130534357884059662) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 105564055928896) (lf 81370840498196) (lf 84122774184073)) (node (lf 8389107757) (lf 918820093407363100) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 116560447045686) (lf 15101305037) (lf 15101305037)) (node (lf 3522875) (lf 137999716089892) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 3342711) (lf 16845176920) (lf 1006706695)) (node (lf 7046750245) (lf 6641530511643681980440) (lf 90166933520420) (lf 7046750245)) (node (lf 1646665) (lf 9371864810638310735902) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 8265105227498765598796) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750407) (lf 13087506460) (lf 7674728314962298044424) (lf 25840603750407)) (node (lf 131403519221903) (lf 9297978751853001097240) (lf 7674737355146901635140) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 123156845821996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13724904574675183108148) (lf 1130534357481406472) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957683957892) (lf 810743601377476654) (lf 747675609374965774) (lf 7822230220957683957892)) (node (lf 12819292327) (lf 7895981168451274506268) (lf 12819292327) (lf 12819292327)) (node (lf 48934106505241) (lf 9371954891426951331886) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 1130517865612050452) (lf 3195149) (lf 3195149))) (node (node (lf 103914386137229) (lf 109958679560227) (lf 6494001593950499291158) (lf 103914386137229)) (node (lf 4228309039) (lf 9298122869240100470812) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 109964048269376) (lf 8523603999) (lf 8523603999)) (node (lf 3227975) (lf 137999850209318) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 16845291624) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 7084261376612771282968) (lf 792724800862027814) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 1008893185466564638) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630956) (lf 138552827412566) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14026924169) (lf 783715955963707422) (lf 1071931485487562760) (lf 14026924169)) (node (lf 7583703087) (lf 112160387203096) (lf 1062957272118689860) (lf 7583703087)) (node (lf 5839167571) (lf 7084360467899201519662) (lf 5839167571) (lf 5839167571)) (node (lf 2056427) (lf 891797947766325260) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 963869282075697204) (lf 78072305614862) (lf 100615582834835)) (node (lf 1007677) (lf 7527082315773431414812) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 112162266251316) (lf 778315) (lf 778315)) (node (lf 3375389) (lf 1130517865746268182) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140077751713934) (lf 1144026463994478659) (lf 891795196571336726) (lf 8191210140077751713934)) (node (lf 9371810785588483047582) (lf 8264916051025648255006) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876645) (lf 138551351017536) (lf 876645) (lf 876645)) (node (lf 3408215) (lf 96767425970224) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 138000521396272) (lf 155653)) (node (lf 6509813785) (lf 14362001475) (lf 1062931982679998486) (lf 6509813785)) (node (lf 1581245) (lf 7084333437505344225310) (lf 1581245) (lf 1581245)) (node (lf 1892581) (lf 9298113881832055013440) (lf 1892581) (lf 1892581))) (node (node (lf 1122313) (lf 702645109250031640) (lf 129752774918252) (lf 1122313)) (node (lf 59926403915789) (lf 7895918115857467949080) (lf 7674728331454972461094) (lf 59926403915789)) (node (lf 114912455614661) (lf 9372080983420424912926) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497500845) (lf 16912449648) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14027202697) (lf 864777994370547742) (lf 6051171644292049518604) (lf 14027202697)) (node (lf 7583834161) (lf 9298077831044803428376) (lf 108858631192646) (lf 7583834161)) (node (lf 14430134419) (lf 9371756733043346669614) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050138345532) (lf 137998105247756) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100615582834823) (lf 1135006073083625524) (lf 7674521155976508391444) (lf 100615582834823)) (node (lf 417819) (lf 9297969746852769595420) (lf 417819) (lf 417819)) (node (lf 1827037) (lf 116560312827956) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 1062934734277804054) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3162467) (lf 1071964473856475204) (lf 1597579)) (node (lf 1466531) (lf 963886874261880899) (lf 7231916400593078714404) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 9297969747952281223198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 123158724870216) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 10201096216) (lf 8781316786604770230280) (lf 11476787339)) (node (lf 130304007577741) (lf 9371720692151699734552) (lf 7305793455477668479024) (lf 130304007577741)) (node (lf 44535388921925) (lf 7084369473998944649260) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144045712696983726) (lf 1144052852273938544) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 1134996726899245086) (lf 8707655913298387664908) (lf 1220629)) (node (lf 8929043885775664726162) (lf 1008889886931681304) (lf 130849266532440) (lf 8929043885775664726162)) (node (lf 120960574963908) (lf 7527172397661583638574) (lf 120960574963908) (lf 120960574963908)) (node (lf 17114833089) (lf 882783600545136654) (lf 17114833089) (lf 17114833089))) (node (node (lf 1253401) (lf 900827140743299136) (lf 8707655917696434176020) (lf 1253401)) (node (lf 2056347) (lf 864776897878818844) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 864791191529979958) (lf 6510321749) (lf 6510321749)) (node (lf 3408175) (lf 1130512369127571492) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 138001997791302) (lf 10000343173)) (node (lf 3691307015) (lf 1144037461594194016) (lf 7674737337554715590692) (lf 3691307015)) (node (lf 12027736550504451858498) (lf 864777997390446622) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986864231) (lf 116561923440716) (lf 7986864231) (lf 7986864231))) (node (node (lf 13758472325) (lf 878296495806578716) (lf 8707610875103090622472) (lf 13758472325)) (node (lf 91276186993368266130636814) (lf 7896017195049270280216) (lf 96764003287088) (lf 91276186993368266130636814)) (node (lf 114912724082829) (lf 7822320301741961707564) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992432) (lf 891797947497889800) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117108525703317) (lf 13087637548) (lf 6125057700878335901710) (lf 117108525703317)) (node (lf 65424633258023) (lf 8264852999531353325596) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 139649654702126) (lf 122609976533143) (lf 122609976533143)) (node (lf 3449251) (lf 1130493676355878932) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 1144019866924638272) (lf 1062930883839623188) (lf 1269787)) (node (lf 12685058205) (lf 123155772080156) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 139650191573046) (lf 14832803997) (lf 14832803997)) (node (lf 3506497) (lf 792724802137096230) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 138004682096728) (lf 2617368583)) (node (lf 7046832165) (lf 85772107743256) (lf 1062939679261524004) (lf 7046832165)) (node (lf 48933703852103) (lf 138549069316126) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943819) (lf 9298167931624653324364) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448981879698046982) (lf 1008895937198424092) (lf 7674737322161552801800) (lf 9961448981879698046982)) (node (lf 7010555477762724118670) (lf 7822284261949826400280) (lf 936856480538820676) (lf 7010555477762724118670)) (node (lf 62128917192777) (lf 954857686519414828) (lf 62128917192777) (lf 62128917192777)) (node (lf 13798732086116386390070) (lf 698139315498287116) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47830836387863) (lf 954870335063883822) (lf 792711606722494478) (lf 47830836387863)) (node (lf 12282405017) (lf 6641611578635998052380) (lf 12282405017) (lf 12282405017)) (node (lf 12691792317210438565960) (lf 819754095744565300) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211535) (lf 1062934734143586324) (lf 3211535) (lf 3211535))) (node (node (lf 8117414155484147122316) (lf 13691805772) (lf 7674638250666331865110) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 1134992876326748188) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 112163071557696) (lf 14967038111) (lf 14967038111)) (node (lf 3391821) (lf 137999850307622) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 891820488761327684) (lf 77978150488493595035746308)) (node (lf 6510092317) (lf 15033983072) (lf 82471291781142) (lf 6510092317)) (node (lf 581699) (lf 7895990176750040891422) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 9298122889031309770816) (lf 1876131) (lf 1876131))) (node (node (lf 13490004103) (lf 878288798956634136) (lf 6051162634893771505672) (lf 13490004103)) (node (lf 90673421238057828838834188) (lf 9371657641756916432920) (lf 891803992664358950) (lf 90673421238057828838834188)) (node (lf 114362699792580) (lf 7527055302971760164908) (lf 114362699792580) (lf 114362699792580)) (node (lf 1067481769849749676) (lf 9298122900026426048596) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114361021612172) (lf 10940039198) (lf 6051207673089068548108) (lf 114361021612172)) (node (lf 12953460909) (lf 123155503644696) (lf 1071965570348154950) (lf 12953460909)) (node (lf 48933972369477) (lf 7822239238048180518958) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089087) (lf 1130533258238197772) (lf 2089087) (lf 2089087))) (node (node (lf 118208171532435) (lf 918834390481076278) (lf 7305649324896429572116) (lf 118208171532435)) (node (lf 1548459) (lf 100066027552796) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 138550545711156) (lf 1810587) (lf 1810587)) (node (lf 3244321) (lf 137998776565782) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3178857) (lf 107762542362692) (lf 1089541)) (node (lf 29140078338053) (lf 116555749425219) (lf 792723701350400036) (lf 29140078338053)) (node (lf 125908377215173) (lf 100066161770526) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 7896161336625625464904) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217674757) (lf 954870333587488792) (lf 8781325793804024987656) (lf 42334217674757)) (node (lf 6936768500368374268044) (lf 95667712540696) (lf 8707746005082144538672) (lf 6936768500368374268044)) (node (lf 59928551710733) (lf 9297978762848117375020) (lf 59928551710733) (lf 59928551710733)) (node (lf 1144045712696983726) (lf 698136016694919176) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801122309) (lf 783720904101576748) (lf 891789699013197836) (lf 46732801122309)) (node (lf 64324987297813) (lf 1143997876692451352) (lf 129750291808344) (lf 64324987297813)) (node (lf 990909030104334484) (lf 112161863598126) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072769) (lf 936833944174329870) (lf 2072769) (lf 2072769))) (node (node (lf 1677910025) (lf 12885450816) (lf 882786897804951572) (lf 1677910025)) (node (lf 4362575917) (lf 7822320292945868685340) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 8265042165009354391606) (lf 6241820749) (lf 6241820749)) (node (lf 3424565) (lf 90166933094427) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3195253) (lf 138002668781648) (lf 11074117765)) (node (lf 819750800901554310) (lf 139648916504688) (lf 8781541981979301953572) (lf 819750800901554310)) (node (lf 118210990497927) (lf 7896107270340352737310) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 138552156323916) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049477) (lf 819744752848519196) (lf 7305703361494888349704) (lf 95118293049477)) (node (lf 91277957943850287122137102) (lf 9371756720948718764056) (lf 1062946276331290672) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 7822338316140471222316) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 85221278679048) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626117) (lf 1008900885470511148) (lf 7674584203072756809742) (lf 99516339626117)) (node (lf 11437512784544503578662) (lf 6420241642551826022428) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118211594469526) (lf 9298113871936450363438) (lf 118211594469526) (lf 118211594469526)) (node (lf 3547567) (lf 1130500273425743892) (lf 3547567) (lf 3547567))) (node (node (lf 1286299) (lf 13423370312) (lf 7305649325995941199894) (lf 1286299)) (node (lf 16980091037) (lf 7896161312436369653788) (lf 16980091037) (lf 16980091037)) (node (lf 9298167940976408625308) (lf 9298122883533751631926) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195205) (lf 891803996086911014) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 129752774836328) (lf 4765048839)) (node (lf 3154485291) (lf 702645112269930520) (lf 1062939679798427684) (lf 3154485291)) (node (lf 48933166964745) (lf 954849989938020382) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722712141) (lf 117661971955796) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 107212853608476) (lf 8781541966586139164680) (lf 11745222791)) (node (lf 8781505959783715618958) (lf 9298023787849274884120) (lf 107759119564868) (lf 8781505959783715618958)) (node (lf 1513271053890756680) (lf 9371909854331165917228) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056315) (lf 738667312957390860) (lf 2056315) (lf 2056315))) (node (node (lf 47832447049751) (lf 1135002774548742190) (lf 882783598196326414) (lf 47832447049751)) (node (lf 1499289) (lf 95667980976156) (lf 1499289) (lf 1499289)) (node (lf 12691792317210304249880) (lf 7896071253637961613364) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178773) (lf 738675561106538518) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572064459407374) (lf 963882476215304259) (lf 8781442895090918227990) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 6641602572536254922782) (lf 17114341567) (lf 17114341567)) (node (lf 6510321753) (lf 918839884616663104) (lf 6510321753) (lf 6510321753)) (node (lf 3178833) (lf 1130511270421233712) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1130517868833275972) (lf 1335429)) (node (lf 1297089473536049176) (lf 16912449571) (lf 7305658340891777351716) (lf 1297089473536049176)) (node (lf 1630403) (lf 9371729702649489375262) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 9371954901322555981888) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370117) (lf 819738699561877528) (lf 5534689829625983565832) (lf 110511187370117)) (node (lf 130304007577771) (lf 7084324427007554584600) (lf 91266445148198) (lf 130304007577771)) (node (lf 114362699792520) (lf 783720900679024684) (lf 114362699792520) (lf 114362699792520)) (node (lf 1957999) (lf 9371954912317672259668) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 954870333990141982) (lf 7305649320498383061004) (lf 1543675923)) (node (lf 3691405331) (lf 7896161310237346398232) (lf 114356189331536) (lf 3691405331)) (node (lf 64327135043605) (lf 9371765740242601426990) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093884496544902529086) (lf 85221547360268) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118209782210711) (lf 954863182198366262) (lf 8707601874500905631764) (lf 118209782210711)) (node (lf 1564843) (lf 9297978754052024352796) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1135006070466281524) (lf 1826971) (lf 1826971)) (node (lf 3309863) (lf 1130494776941264932) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 108857557303323) (lf 4630585349)) (node (lf 810742502000967812) (lf 117660831318102) (lf 792723702289924132) (lf 810742502000967812)) (node (lf 117111747289221) (lf 9297978755151535980574) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 8265105225299742343240) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270128132100) (lf 1008913529116033048) (lf 738665112659066888) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 783709905562746904) (lf 891809490222497840) (lf 8707709974640019669132)) (node (lf 59929625468997) (lf 105564659515436) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856913489) (lf 738675560167014408) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321931657363) (lf 864785697394393132) (lf 76972793987084) (lf 86321931657363)) (node (lf 11363716799950764670996) (lf 6641539521041959993372) (lf 1071986461606002796) (lf 11363716799950764670996)) (node (lf 65426915254343) (lf 918829989012013102) (lf 65426915254343) (lf 65426915254343)) (node (lf 3187075) (lf 137998239596558) (lf 3187075) (lf 3187075))) (node (node (lf 5972893717) (lf 1008911880586788928) (lf 936830092259754004) (lf 5972893717)) (node (lf 4094074909) (lf 7822338307344378200092) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 8265060179407863906358) (lf 6241755165) (lf 6241755165)) (node (lf 3359035) (lf 1062939682415673380) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 138002668879952) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 5829873772398985314328) (lf 8781587017975575740452) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 8265060166213724373022) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857387475110) (lf 954875278705459276) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 7527046286980775231620) (lf 918841536836894748) (lf 8707655911099364409352) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 7822239225953552613400) (lf 1062946276868194352) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 9371864818334892130348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329169461) (lf 1062934733338279944) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822122132367603810436) (lf 1135001675037114412) (lf 8781388847497343172622) (lf 7822122132367603810436)) (node (lf 93696104730988573316399126) (lf 7527046286976412385308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603545) (lf 9371909855430677545006) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260681) (lf 891797948303196180) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 963880284506996808) (lf 8707601875600417259542) (lf 1286173)) (node (lf 4362592303) (lf 9371900838335818137628) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 9371954895824997842998) (lf 6510338079) (lf 6510338079)) (node (lf 3342661) (lf 91269867700262) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 10402824296) (lf 13355786375)) (node (lf 15772000427) (lf 6420178589958019465240) (lf 7305703377987562766374) (lf 15772000427)) (node (lf 44535120437257) (lf 963857189192777758) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722466349) (lf 139652204838996) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11879440525) (lf 1144000075715338268) (lf 8781587002582412951560) (lf 11879440525)) (node (lf 35737416622125) (lf 7896107267041817853976) (lf 1071964470836527172) (lf 35737416622125)) (node (lf 15101206733) (lf 1135001672419770412) (lf 15101206733) (lf 15101206733)) (node (lf 2072827) (lf 792718755963994124) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546404981246148614) (lf 918833285130903604) (lf 891790798524825614) (lf 84023517546404981246148614)) (node (lf 105565331554456) (lf 9297942725255005323292) (lf 105565331554456) (lf 105565331554456)) (node (lf 1007709) (lf 9371810779537410097204) (lf 1007709) (lf 1007709)) (node (lf 3211543) (lf 882790749182656534) (lf 3211543) (lf 3211543))) (node (node (lf 999886538786652302) (lf 1135019267223158860) (lf 8781532967083465801750) (lf 999886538786652302)) (node (lf 12819226783) (lf 94568603549726) (lf 12819226783) (lf 12819226783)) (node (lf 15101305041) (lf 117660629778496) (lf 15101305041) (lf 15101305041)) (node (lf 3391829) (lf 1130517867491098672) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 107762542248004) (lf 1335431)) (node (lf 417827) (lf 17046986878) (lf 8707610890496253411364) (lf 417827)) (node (lf 46734412161093) (lf 7822230222052832739358) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 112163608428616) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 900803493190197272) (lf 7674512142180183867400) (lf 1006739467)) (node (lf 97318390243469) (lf 7895981166252251250712) (lf 1071947978162110502) (lf 97318390243469)) (node (lf 13758980235) (lf 98967589650476) (lf 13758980235) (lf 13758980235)) (node (lf 13503521126143666995246) (lf 1135024762163953750) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013723795) (lf 1008895937332641822) (lf 7231916387398939181068) (lf 12013723795)) (node (lf 16308936883) (lf 9371900836136794882072) (lf 1071971067906293840) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 7896071250339426730030) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718399) (lf 1130494775464869902) (lf 17114718399) (lf 17114718399))) (node (node (lf 7896026205551489900690) (lf 1135007172595253302) (lf 747678908983590932) (lf 7896026205551489900690)) (node (lf 1466523) (lf 105563585773596) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 105565330604086) (lf 2056395) (lf 2056395)) (node (lf 3440941) (lf 1130500274499485732) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630683653) (lf 3260781) (lf 138001997692998) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 123158389456992) (lf 882795693897973796) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 105563719991326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 9371954905720602493000) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 1143997876692082712) (lf 6494001586253917896712) (lf 95118293049483)) (node (lf 61026184060967) (lf 7084360455804573614104) (lf 936845485422542896) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 864785693971841068) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722695729) (lf 792718755695558664) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525670547) (lf 918828887084392492) (lf 6051207674188580175886) (lf 117108525670547)) (node (lf 12685058197) (lf 7526983236581629083676) (lf 12685058197) (lf 12685058197)) (node (lf 103367511432038939215151174) (lf 117659421818926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3285391) (lf 85221681561614) (lf 3285391) (lf 3285391))) (node (node (lf 10268893333) (lf 105560633008192) (lf 1062930883168370708) (lf 10268893333)) (node (lf 8389107741) (lf 9298077833243826683932) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 117659958689846) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 90170356318244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 129749620555803) (lf 1543577607)) (node (lf 3288653833) (lf 6715317487938654404632) (lf 1062939679261392932) (lf 3288653833)) (node (lf 44535120453701) (lf 116558836432926) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261412394) (lf 963882477960216652) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9961448981879698046982) (lf 954870333855924252) (lf 882780299661443080) (lf 9961448981879698046982)) (node (lf 131403384971431) (lf 9371765728147973521432) (lf 891820484265033796) (lf 131403384971431)) (node (lf 1712209) (lf 11543642156) (lf 1712209) (lf 1712209)) (node (lf 13724936101521842143284) (lf 85221278908424) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7822230220957885309060) (lf 819750800632234030) (lf 747675610448707598) (lf 7822230220957885309060)) (node (lf 12819292311) (lf 8264916049926136627228) (lf 12819292311) (lf 12819292311)) (node (lf 53332287332425) (lf 1135002771931398190) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 85222083985428) (lf 3244301) (lf 3244301))) (node (node (lf 846763051944411276) (lf 109964249923656) (lf 747680008495218710) (lf 846763051944411276)) (node (lf 4228309023) (lf 9371909845535072895004) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 7896107289032050409536) (lf 15101321431) (lf 15101321431)) (node (lf 3260743) (lf 1062940781927301158) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 1071986464089030764) (lf 11208417415)) (node (lf 1417261) (lf 7379409281792660979736) (lf 8707655927592038826022) (lf 1417261)) (node (lf 57730333810761) (lf 9298167906335885885470) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016382146554406048989228) (lf 139652339056726) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14027202703) (lf 810737553727979550) (lf 1062924286098735112) (lf 14027202703)) (node (lf 62126769446959) (lf 7822338305145354944536) (lf 936857580050448454) (lf 62126769446959)) (node (lf 14430150867) (lf 7527082325669036064814) (lf 14430150867) (lf 14430150867)) (node (lf 2072701) (lf 1130512367516958732) (lf 2072701) (lf 2072701))) (node (node (lf 118207768879251) (lf 1008905283517022260) (lf 1071934784022446094) (lf 118207768879251)) (node (lf 516147) (lf 98966515908636) (lf 516147) (lf 516147)) (node (lf 778267) (lf 8265060178308352278580) (lf 778267) (lf 778267)) (node (lf 3391773) (lf 85222218203158) (lf 3391773) (lf 3391773))) (node (node (lf 2080612377) (lf 14228414548) (lf 936831191771381782) (lf 2080612377)) (node (lf 1581121) (lf 774706004842872862) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 139650862661696) (lf 942181) (lf 942181)) (node (lf 3424599) (lf 138000521297968) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 96767426084912) (lf 286725)) (node (lf 6510092319) (lf 14362894422) (lf 1071939182068957206) (lf 6510092319)) (node (lf 1581233) (lf 7527055295275178770462) (lf 1581233) (lf 1581233)) (node (lf 1925349) (lf 9371900858127027437632) (lf 1925349) (lf 1925349))) (node (node (lf 4899151881) (lf 878287699444989976) (lf 138004547944556) (lf 4899151881)) (node (lf 90673421238059478307651620) (lf 8264852997332330070040) (lf 882796792335859750) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 6715398563727063498796) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127393965) (lf 17046683760) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96766553849992) (lf 878307491057238046) (lf 6051198665889813790732) (lf 96766553849992)) (node (lf 106114751783085) (lf 9371864807339775852568) (lf 1062958370959065158) (lf 106114751783085)) (node (lf 16309182611) (lf 7084369475098456277038) (lf 16309182611) (lf 16309182611)) (node (lf 114852565098911132447113276) (lf 85221547245580) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118207768879239) (lf 1144013272338382900) (lf 675621313871790100) (lf 118207768879239)) (node (lf 94905178124558540946620442) (lf 9371756723147742019612) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 117659824472116) (lf 1810643) (lf 1810643)) (node (lf 3490079) (lf 1130533258909286422) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3195235) (lf 1130534361507938372) (lf 1335443)) (node (lf 1351717) (lf 963886881576763476) (lf 7305703376888051138596) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9371756724247253647390) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 13422690376) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 13087473688) (lf 6051207670890045292552) (lf 13624270987)) (node (lf 103915460010125) (lf 6715398552731947221016) (lf 7674728336952530599984) (lf 103915460010125)) (node (lf 44535388921869) (lf 7527091331768779194412) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877742) (lf 138002668584987) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 1134993975838007326) (lf 7305793435686459179020) (lf 29139004497941)) (node (lf 1482805) (lf 9298167903037351002136) (lf 7785480280) (lf 1482805)) (node (lf 990909030104334484) (lf 109962840309806) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2089185) (lf 1130511268139532302) (lf 2089185) (lf 2089185))) (node (node (lf 1677910037) (lf 918839888039215168) (lf 8781442893991406600212) (lf 1677910037)) (node (lf 9224227824150015983770) (lf 9298023790048298139676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 9298023804341949300790) (lf 6510321741) (lf 6510321741)) (node (lf 3457327) (lf 936838892849070116) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 138001997807686) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 1144037459110920259) (lf 891802892078989348) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 9298023791147809767454) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 117661435084876) (lf 7449927751) (lf 7449927751))) (node (node (lf 11611119757) (lf 783715955829489692) (lf 8781397851398063046664) (lf 11611119757)) (node (lf 91277957943850287122169894) (lf 8264952076524132401176) (lf 1062946276331159600) (lf 91277957943850287122169894)) (node (lf 130305886871693) (lf 8265042159511796252716) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577312605488510795824) (lf 1130512367248523272) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190661) (lf 954857684640227372) (lf 6493992582353198022670) (lf 99516071190661)) (node (lf 65424633258007) (lf 711654510547943452) (lf 65424633258007) (lf 65424633258007)) (node (lf 122060220809414) (lf 7896161322331974303790) (lf 122060220809414) (lf 122060220809414)) (node (lf 3457285) (lf 747682760227078164) (lf 3457285) (lf 3457285))) (node (node (lf 237595) (lf 918844286085726280) (lf 6125057705276382412822) (lf 237595)) (node (lf 16980091061) (lf 10469900316) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 8265096208204882935862) (lf 16980353229) (lf 16980353229)) (node (lf 3522881) (lf 1130500274633703462) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 10402824280) (lf 4764852231)) (node (lf 7046733833) (lf 7822122132363240767512) (lf 1071946878650482724) (lf 7046733833)) (node (lf 57729796874311) (lf 139648580960286) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 9371954907919625748556) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 1008913529384468508) (lf 891787498916200456) (lf 10671480971)) (node (lf 8781505959783715651750) (lf 7896071238244798824472) (lf 936856481612562500) (lf 8781505959783715651750)) (node (lf 12396716473473078755400) (lf 8265105209906579554348) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13798732086116386258998) (lf 698140415009931276) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 47832447000599) (lf 1008901984982138926) (lf 8707655914397899292686) (lf 47832447000599)) (node (lf 1499317) (lf 6715398554930970476572) (lf 1499317) (lf 1499317)) (node (lf 12691792317210438565912) (lf 7527136372163099492404) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3244303) (lf 85222084214804) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 954875276826345539) (lf 792716003695263766) (lf 1302559)) (node (lf 12953575607) (lf 1144000075715706908) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 7822338327135587500096) (lf 17114587295) (lf 17114587295)) (node (lf 3440973) (lf 91269867946022) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 891820486613844036) (lf 1106053)) (node (lf 6510092313) (lf 1335408) (lf 1062931983351250966) (lf 6510092313)) (node (lf 614467) (lf 8264925058224903012382) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 9371909865326282195008) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 774708756306296856) (lf 6124958618387998687240) (lf 110511187370119)) (node (lf 90673421238059478307602444) (lf 6420241640352802766872) (lf 936839987864404006) (lf 90673421238059478307602444)) (node (lf 936859236700815496) (lf 95669054717996) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135037413930401964) (lf 9371909876321398472788) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114361021612168) (lf 10603749406) (lf 6125057699778824273932) (lf 114361021612168)) (node (lf 105564995961004) (lf 10201464856) (lf 108859570847814) (lf 105564995961004)) (node (lf 64327403610181) (lf 7896026214343152943150) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975227999) (lf 1130534357749841932) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 118209782145171) (lf 918834384642531382) (lf 7674584206371291693076) (lf 118209782145171)) (node (lf 1548443) (lf 7822239228152575868956) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 139650057355316) (lf 1827027) (lf 1827027)) (node (lf 3277089) (lf 85222218448918) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3211625) (lf 138001863589956) (lf 872488965)) (node (lf 99517413499013) (lf 1135023662652096579) (lf 8707655926492527198244) (lf 99517413499013)) (node (lf 117111478853765) (lf 7822239229252087496734) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 8265096218100487585864) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 963853888912908312) (lf 6493992579054663139336) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 7822203197156533583896) (lf 8781532981377116962864) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 9371765739143089799212) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946281) (lf 698139315229851656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980732527781374738436) (lf 810742501865848876) (lf 8707754992490189996044) (lf 83418980732527781374738436)) (node (lf 11363464594523139899412) (lf 9372080980121890029592) (lf 1071986461069115496) (lf 11363464594523139899412)) (node (lf 120960574849172) (lf 7822338317239982850094) (lf 120960574849172) (lf 120960574849172)) (node (lf 1843393) (lf 1130517865209397262) (lf 1843393) (lf 1843393))) (node (node (lf 5972893719) (lf 13087801408) (lf 8781532965983954173972) (lf 5972893719)) (node (lf 4362575901) (lf 8265042150715703230492) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 900819988549009462) (lf 8389369941) (lf 8389369941)) (node (lf 3522869) (lf 90170356203556) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 1062963871671484496) (lf 13221601413)) (node (lf 1035927981531652258) (lf 139651063988336) (lf 891802894092255268) (lf 1035927981531652258)) (node (lf 127008023044231) (lf 112160789856286) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 139651667968076) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 864780749122306076) (lf 7674638242969750470664) (lf 112710479093893)) (node (lf 97318524510375) (lf 7084369463003828371480) (lf 1071953475720249392) (lf 97318524510375)) (node (lf 130305886822541) (lf 7896125292435443646508) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 137997836812296) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670533) (lf 1008900880973979692) (lf 738668410120208398) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 6715389547731715719196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060220711062) (lf 9371900848231422787630) (lf 122060220711062) (lf 122060220711062)) (node (lf 3178761) (lf 882786895388696596) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 954873077803057187) (lf 7674584207470803320854) (lf 1302683)) (node (lf 9298023808193998979228) (lf 8265096193911231774748) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826911) (lf 9371909859828724056118) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 1130512369261789222) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 138004547862632) (lf 9597689991)) (node (lf 7181033515) (lf 9297861658262689251352) (lf 1062939679932645412) (lf 7181033515)) (node (lf 57729259986953) (lf 9298113863140357341214) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 123159530176596) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745353871) (lf 1134996726765027356) (lf 936823495189987336) (lf 11745353871)) (node (lf 8781505959233624260750) (lf 9371810764144247308312) (lf 1062957271447437380) (lf 8781505959233624260750)) (node (lf 12396716473473078755400) (lf 1008900882047959084) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1024123) (lf 1130493675819008012) (lf 1024123) (lf 1024123))) (node (node (lf 47832446984199) (lf 1144009973803499566) (lf 882783599270068238) (lf 47832446984199)) (node (lf 1581237) (lf 7895990175650529263644) (lf 1581237) (lf 1581237)) (node (lf 778333) (lf 8265006135112823734324) (lf 778333) (lf 778333)) (node (lf 3195157) (lf 747682760361295894) (lf 3195157) (lf 3195157))) (node (node (lf 105014031999119) (lf 1008918473160097859) (lf 792716005708529686) (lf 105014031999119)) (node (lf 12819292335) (lf 6715389548831227346974) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 9298077853035035983936) (lf 6510288977) (lf 6510288977)) (node (lf 3244369) (lf 891809493645049904) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 107758045659163) (lf 1597573)) (node (lf 1297089473536032792) (lf 16912769148) (lf 7674593222366639472676) (lf 1297089473536032792)) (node (lf 1663171) (lf 7084360459103108497438) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1135012667536048192) (lf 1990891) (lf 1990891))) (node (node (lf 13490135177) (lf 864780748853870616) (lf 6051198663690790535176) (lf 13490135177)) (node (lf 130303739125925) (lf 7527046284777389129752) (lf 1062940778773020710) (lf 130303739125925)) (node (lf 114362699776136) (lf 9297942734051098345516) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129856929839) (lf 1135023662652325972) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659219) (lf 963857187447529502) (lf 7674584201973245181964) (lf 10134659219)) (node (lf 7717969971) (lf 8265096191712208519192) (lf 1062963868517204048) (lf 7717969971)) (node (lf 102762974726248130400632900) (lf 7527136368864564609070) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14093884496544902398014) (lf 698139315632504846) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118209782145159) (lf 1008906383028650038) (lf 738671710668357652) (lf 118209782145159)) (node (lf 1564827) (lf 9371765730346996776988) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 1144013269855240244) (lf 1728715) (lf 1728715)) (node (lf 3326247) (lf 792723697592205339) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3359083) (lf 108862053744710) (lf 1409392645)) (node (lf 1026919682631049378) (lf 1144031961552699427) (lf 7305793448880598712356) (lf 1026919682631049378)) (node (lf 125908377182341) (lf 9371765731446508404766) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 963880278936961096) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537246859) (lf 89620399128600) (lf 8707601867903835865096) (lf 10537246859)) (node (lf 8707709976289488437388) (lf 9297942723055982067736) (lf 8707755012281399296048) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 7822284272944942678060) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913457) (lf 1130493675550572552) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516071190675) (lf 864785690951942188) (lf 1062926485121859596) (lf 99516071190675)) (node (lf 12148170917) (lf 6715326497336932417564) (lf 129750291873900) (lf 12148170917)) (node (lf 48934106488855) (lf 9298077843139431333934) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 1062934733740933134) (lf 3195139) (lf 3195139))) (node (node (lf 48929945329673) (lf 1008911876090257472) (lf 936830093333495828) (lf 48929945329673)) (node (lf 8389107765) (lf 7896125283639350624284) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 918834387058524214) (lf 8389369885) (lf 8389369885)) (node (lf 3391803) (lf 1130533259848810532) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3277175) (lf 138002668896336) (lf 7231862348606289805445)) (node (lf 3288653861) (lf 6346382606463792283672) (lf 936838890231824420) (lf 3288653861)) (node (lf 8486466154191170060422) (lf 918821192918990878) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161865) (lf 9298113888429124780108) (lf 7584161865) (lf 7584161865))) (node (node (lf 1171471) (lf 10940022812) (lf 8781442887394336833544) (lf 1171471)) (node (lf 131403519221927) (lf 8264961083723387158552) (lf 1062946277002412080) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 116559775957036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13724936101522781798484) (lf 1130533257969762312) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7822230220957885309074) (lf 1144008874291871788) (lf 738668412133474318) (lf 7822230220957885309074)) (node (lf 12282388647) (lf 94568469331996) (lf 12282388647) (lf 12282388647)) (node (lf 53332287348809) (lf 1008901981559586862) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 1130512368053829652) (lf 3326217) (lf 3326217))) (node (node (lf 1946329101) (lf 1008916278633300040) (lf 8781388851895389683734) (lf 1946329101)) (node (lf 4362592287) (lf 8265105201110486532124) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 1144014369366868022) (lf 8523604055) (lf 8523604055)) (node (lf 3162439) (lf 137999850078246) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 16845275240) (lf 10134610055)) (node (lf 11745452171) (lf 6641539518842936737816) (lf 7674638259462424887334) (lf 11745452171)) (node (lf 57730333745221) (lf 9298122870339612098590) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792429613) (lf 123159664394326) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14026924173) (lf 774708756708950046) (lf 74773770731528) (lf 14026924173)) (node (lf 62125695688749) (lf 8265042148516679974936) (lf 107760059220036) (lf 62125695688749)) (node (lf 15101206729) (lf 1144008871808729132) (lf 15101206729) (lf 15101206729)) (node (lf 2089211) (lf 1130500272888872972) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546408279848181766) (lf 12080930868) (lf 936826793724870670) (lf 84023517546408279848181766)) (node (lf 499755) (lf 9371729701549977747484) (lf 499755) (lf 499755)) (node (lf 761883) (lf 109963242962996) (lf 761883) (lf 761883)) (node (lf 3277079) (lf 1130511268676403222) (lf 3277079) (lf 3277079))) (node (node (lf 999903581552459926) (lf 1135019264605519939) (lf 7674737329858134196246) (lf 999903581552459926)) (node (lf 17114325167) (lf 7822194193255813709854) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 123158187999296) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424597) (lf 96767425839152) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 138001863475268) (lf 1597575)) (node (lf 1351843) (lf 17046683715) (lf 8781397866791225835556) (lf 1351843)) (node (lf 46734412128261) (lf 7896017198347805163550) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 7822338331533634011208) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 918817891968114712) (lf 666607517547266056) (lf 9597722763)) (node (lf 130304007577765) (lf 8264916047727113371672) (lf 91267250585638) (lf 130304007577765)) (node (lf 15772246155) (lf 8264952087519248678956) (lf 15772246155) (lf 15772246155)) (node (lf 140203773485231) (lf 1135030259722092640) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 1008893184392585246) (lf 7305703363693911605260) (lf 14161207443)) (node (lf 12282388627) (lf 963853890657894424) (lf 8781713142954398154832) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 8265006131814288850990) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1148555359906676926) (lf 792718756098211854) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7896026202252887867526) (lf 1135007169977540662) (lf 8707610881700160389140) (lf 7896026202252887867526)) (node (lf 2056371) (lf 7822284264148849655836) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 7822284278442500816950) (lf 1663131) (lf 1663131)) (node (lf 3457325) (lf 882795697320525860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 1062958374113345606) (lf 4630814725)) (node (lf 1368103) (lf 1135030262339436640) (lf 8781532974780047196196) (lf 1368103)) (node (lf 8412670170696942895236) (lf 7822284265248361283614) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 1135017065582559304) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 734173611149213724) (lf 7674593206973476683784) (lf 112710479093899)) (node (lf 61026184060943) (lf 7527082313574408159256) (lf 936845486496284720) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 9298023798844391161900) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722499121) (lf 1130500272620437512) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136283283) (lf 918841537910636588) (lf 6124994650483552600078) (lf 117110136283283)) (node (lf 12148056213) (lf 86871887822876) (lf 12148056213) (lf 12148056213)) (node (lf 103366625961301253300994070) (lf 123156980039726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3293443) (lf 137998239694862) (lf 3293443) (lf 3293443))) (node (node (lf 10268893321) (lf 1135012670153392192) (lf 1071938082557329428) (lf 10268893321)) (node (lf 12953559213) (lf 9371864809538799108124) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 123157516910646) (lf 15101304989) (lf 15101304989)) (node (lf 3375425) (lf 137999716106276) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 129752774836312) (lf 2617319431)) (node (lf 7046832167) (lf 7084252369413516525592) (lf 1071946878650351652) (lf 7046832167)) (node (lf 48933166964805) (lf 117658348077086) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 9298122895628379537484) (lf 16040960235) (lf 16040960235))) (node (node (lf 1215988393071165446) (lf 963856087935901724) (lf 882780300735184904) (lf 1215988393071165446)) (node (lf 131403384971407) (lf 7379562404179991855128) (lf 891820485338775620) (lf 131403384971407)) (node (lf 53331750395977) (lf 138550008840236) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975260759) (lf 137997837041672) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1237015) (lf 864786796906020910) (lf 7231916388498450808846) (lf 1237015)) (node (lf 12282290327) (lf 774704905331245084) (lf 12282290327) (lf 12282290327)) (node (lf 53332287332377) (lf 1144009971320356910) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260685) (lf 137998642118676) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 1144024264971190339) (lf 8707610882799672016918) (lf 990878240020267148)) (node (lf 8523341879) (lf 1008892085954936860) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 8265042170506912530496) (lf 17114603743) (lf 17114603743)) (node (lf 3293511) (lf 1130533259983028262) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 107212852977692) (lf 1130534364192292972) (lf 13355901063)) (node (lf 26941055082509) (lf 7526983234382605828120) (lf 8781442903887011250214) (lf 26941055082509)) (node (lf 48933703852041) (lf 9371954882630858309662) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127639725) (lf 15033303136) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11879424137) (lf 810734798842003486) (lf 1071931485487693832) (lf 11879424137)) (node (lf 4362477613) (lf 7896125281440327368728) (lf 936857581124190278) (lf 4362477613)) (node (lf 16309199059) (lf 98967723868206) (lf 16309199059) (lf 16309199059)) (node (lf 68727329366077) (lf 936833944040112140) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87421443301511) (lf 1008905279020490804) (lf 1062927584633618446) (lf 87421443301511)) (node (lf 516139) (lf 7896017197248293535772) (lf 516139) (lf 516139)) (node (lf 680011) (lf 918833287546896436) (lf 680011) (lf 680011)) (node (lf 3440925) (lf 137998776336406) (lf 3440925) (lf 3440925))) (node (node (lf 4362330141) (lf 14227767363) (lf 936831192845123606) (lf 4362330141)) (node (lf 1441187619047702576) (lf 9297933719155262193694) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942183) (lf 7896161332227578953792) (lf 942183) (lf 942183)) (node (lf 3490135) (lf 1062946279485440048) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548871) (lf 3293529) (lf 138000521412656) (lf 548871)) (node (lf 4362313753) (lf 15033720928) (lf 1062931982680129558) (lf 4362313753)) (node (lf 1597507) (lf 95668115193886) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 8265105220901695832128) (lf 1990885) (lf 1990885))) (node (node (lf 9740205143286557491204) (lf 734173610880778264) (lf 138004682145902) (lf 9740205143286557491204)) (node (lf 90673421184014633310388236) (lf 711652311524687896) (lf 882796793409601574) (lf 90673421184014633310388236)) (node (lf 114912455614601) (lf 7084333445201925619756) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930598604) (lf 139654889193596) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114358739894408) (lf 918821190502998046) (lf 6493920523659648335884) (lf 114358739894408)) (node (lf 11879702701) (lf 116558433779736) (lf 1071965570348023878) (lf 11879702701)) (node (lf 8929188018558074372242) (lf 7527091332868290822190) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980484317) (lf 137998105378828) (lf 16980484317) (lf 16980484317))) (node (node (lf 118209782161559) (lf 1144013269854871604) (lf 6493992585651732906004) (lf 118209782161559)) (node (lf 1564861) (lf 7084369465202851627036) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 123157382692916) (lf 1810635) (lf 1810635)) (node (lf 3178785) (lf 1071941933532561430) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3228003) (lf 107762542346308) (lf 1597587)) (node (lf 3557138469) (lf 1008922871206674499) (lf 7674638258362913259556) (lf 3557138469)) (node (lf 117111747322053) (lf 7084369466302363254814) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 138551887888456) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 954852741401444376) (lf 675614716802023432) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 7084333434206809341976) (lf 882802289893998640) (lf 130304812884133)) (node (lf 59928551710789) (lf 100067101294636) (lf 59928551710789) (lf 59928551710789)) (node (lf 139654017663150) (lf 698134917183275016) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801155093) (lf 1144003926154002462) (lf 882782498684698636) (lf 46732801155093)) (node (lf 29140480991253) (lf 9371954879332323426328) (lf 7919698008) (lf 29140480991253)) (node (lf 120960574963860) (lf 7896107279136445759534) (lf 120960574963860) (lf 120960574963860)) (node (lf 2089153) (lf 891797947900542990) (lf 2089153) (lf 2089153))) (node (node (lf 13745439023113) (lf 918839882200670272) (lf 7305793440084505690132) (lf 13745439023113)) (node (lf 1548349) (lf 9371810766343270563868) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 9371810780636921724982) (lf 8389402717) (lf 8389402717)) (node (lf 3375413) (lf 90170356072484) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 138002668650576) (lf 13221568645)) (node (lf 100617059360903) (lf 138549404860528) (lf 891802893152731172) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 9371810767442782191646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 123158993305676) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758603405) (lf 878297595318222876) (lf 747672312719130632) (lf 13758603405)) (node (lf 91277957880799342247591950) (lf 810731503327019032) (lf 1071953475720118320) (lf 91277957880799342247591950)) (node (lf 130306155323589) (lf 900814490990870572) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488242360368) (lf 1130517864806744072) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108257235077) (lf 963864884028997667) (lf 7231862345302922264590) (lf 117108257235077)) (node (lf 65424633159703) (lf 9297870667660967264284) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 8265096203806836424750) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3482023) (lf 1130494775867523092) (lf 3482023) (lf 3482023))) (node (node (lf 253979) (lf 918844288233209928) (lf 6493992586751244533782) (lf 253979)) (node (lf 12684992669) (lf 138548935098396) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 8265105215404137693238) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 882796796832153638) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3441021) (lf 16845275224) (lf 2617434119)) (node (lf 7046832137) (lf 7895909108658213191704) (lf 90167738957860) (lf 7046832137)) (node (lf 44535120453641) (lf 7896161313535881281566) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 1144026463994773580) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 89620667564060) (lf 891787499989942280) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 8265006119719660945432) (lf 8707800059272789360708) (lf 8781442908838841073806)) (node (lf 1513262256791060552) (lf 963864885774172204) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13798700558169410289718) (lf 738667307118845964) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238650327059) (lf 1008901980485607470) (lf 8781442890692871716878) (lf 30238650327059)) (node (lf 12953510041) (lf 7084333436405832597532) (lf 12953510041) (lf 12953510041)) (node (lf 12691760790363645214744) (lf 105565196386356) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260687) (lf 137998642348052) (lf 3260687) (lf 3260687))) (node (node (lf 2080563215) (lf 954875284275494988) (lf 792716004769005590) (lf 2080563215)) (node (lf 12953575599) (lf 9372080982320913285148) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 7896125303430559924288) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 137999850324006) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1130512371275055172) (lf 1138821)) (node (lf 1297071879068287000) (lf 917571) (lf 6494001601647080685604) (lf 1297071879068287000)) (node (lf 680003) (lf 783713204097630238) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1008911877164236864) (lf 1990887) (lf 1990887))) (node (node (lf 10268778629) (lf 774702703288090648) (lf 6493893499862860808200) (lf 10268778629)) (node (lf 97318390292645) (lf 6641602569237720039448) (lf 936839988938145830) (lf 97318390292645)) (node (lf 936859236700815496) (lf 7895990184446622285868) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298226494919463764140) (lf 1008922872280514644) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114361021595784) (lf 13087522846) (lf 6493992581253686394892) (lf 114361021595784)) (node (lf 1466419) (lf 138548666662936) (lf 8781713137456840015942) (lf 1466419)) (node (lf 48933972254741) (lf 8264961095818015064110) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975227967) (lf 85221547343884) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 100615985488007) (lf 12214362166) (lf 738671708655091732) (lf 100615985488007)) (node (lf 2056381) (lf 7896026204447548293148) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 8265096207105371308084) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 137998776582166) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 936857584546742342) (lf 1409359877)) (node (lf 125906229502117) (lf 1144030862041055299) (lf 8781442902787499622436) (lf 125906229502117)) (node (lf 125907571875973) (lf 8264961087021922041886) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 954873079682203720) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652997285959254020) (lf 1008895936929988632) (lf 7674584199774221926408) (lf 9887652997285959254020)) (node (lf 8707655931444491223180) (lf 7895990173451506008088) (lf 7674737344151785357360) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 7379562415175108132908) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 1130484879457419272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83418980840614172431630340) (lf 810742495423397932) (lf 936825694213242892) (lf 83418980840614172431630340)) (node (lf 11363716799950764785700) (lf 6346391615862070296604) (lf 129750291808360) (lf 11363716799950764785700)) (node (lf 1761367) (lf 7896125293534955274286) (lf 1761367) (lf 1761367)) (node (lf 139654889996480) (lf 85221681332238) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 48929945346057) (lf 954868679756505152) (lf 891794095985967124) (lf 48929945346057)) (node (lf 8389140541) (lf 900805694897848348) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 112162400469046) (lf 6241820701) (lf 6241820701)) (node (lf 3359031) (lf 90168208719908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 1130533262801600592) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1144052854756982908) (lf 936838888352776228) (lf 1035923583015338118)) (node (lf 1035945575462789314) (lf 7822338308443889827870) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 7896161338824648720460) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 864776894858919964) (lf 792708307113869320) (lf 112711552835717)) (node (lf 97318524510351) (lf 7527091320773662916632) (lf 96764808724528) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 8265060173910305767468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 137455262646450) (lf 85221278810120) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 117110136348821) (lf 94568939651116) (lf 738668411193950222) (lf 117110136348821)) (node (lf 11437512780695877238806) (lf 7084324429206577840156) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999917328870719638) (lf 963865985285799982) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211529) (lf 882790749048438804) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 954873085252239432) (lf 738672808166719510) (lf 1269907)) (node (lf 1564735) (lf 954848890426392604) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1008906379606097974) (lf 6510338135) (lf 6510338135)) (node (lf 3260741) (lf 936839992360697894) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 130852286480488) (lf 10134560903)) (node (lf 11745468587) (lf 9371648634557661675544) (lf 1071946879187402788) (lf 11745468587)) (node (lf 48933703852101) (lf 9371900839435329765406) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727060930637) (lf 14227996756) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783713206178758790) (lf 1134992876326379548) (lf 936823496263729160) (lf 783713206178758790)) (node (lf 1450033) (lf 109961363914776) (lf 1071964470836396100) (lf 1450033)) (node (lf 123709085556937) (lf 9298167914032467279916) (lf 123709085556937) (lf 123709085556937)) (node (lf 1040507) (lf 747682759690207244) (lf 1040507) (lf 1040507))) (node (node (lf 84022336846697872777953286) (lf 864790095440904244) (lf 7674737325460087685134) (lf 84022336846697872777953286)) (node (lf 1482905) (lf 8264925057125391384604) (lf 1482905) (lf 1482905)) (node (lf 761939) (lf 864790092018352180) (lf 761939) (lf 761939)) (node (lf 3277077) (lf 792718756635082774) (lf 3277077) (lf 3277077))) (node (node (lf 122608365592719) (lf 112161125695564) (lf 7305793441184017317910) (lf 122608365592719)) (node (lf 12819292319) (lf 7084324430306089467934) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 9371864829330008408128) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342673) (lf 1130512369932877872) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 107762542116932) (lf 1138823)) (node (lf 319523) (lf 16912449603) (lf 747687704002871332) (lf 319523)) (node (lf 1728707) (lf 7527082316872943042590) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1144019866925006912) (lf 1925315) (lf 1925315))) (node (node (lf 900803497552822404) (lf 864774695835664408) (lf 6124985639985762959368) (lf 900803497552822404)) (node (lf 130303739125901) (lf 94568200896536) (lf 1071947978161979430) (lf 130303739125901)) (node (lf 7181279307) (lf 7084360466799689891884) (lf 7181279307) (lf 7181279307)) (node (lf 62129856897071) (lf 9372081013107238862932) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013707411) (lf 963857187447791646) (lf 738667310608580620) (lf 12013707411)) (node (lf 12282405043) (lf 954846691403137048) (lf 1071971067906162768) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 105564793733166) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14093884496544365527102) (lf 698140415144149006) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6715326495144419672198) (lf 1008906378532118582) (lf 6494001592850987663380) (lf 6715326495144419672198)) (node (lf 2056383) (lf 7379562406379015110684) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 7379562420672666271798) (lf 2056403) (lf 2056403)) (node (lf 3375405) (lf 792723704772952100) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 138001997561926) (lf 2483134469)) (node (lf 1026915284114751620) (lf 1144031961552699459) (lf 7674728330355460833316) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 7379562407478526738462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 129757741613220) (lf 1008916275210747976) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 11610988683) (lf 83570400452632) (lf 8781388844198808289288) (lf 11610988683)) (node (lf 1433647) (lf 9371729699350954491928) (lf 8781541988576371720240) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 7896071249239915102252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856716849) (lf 747682759421771784) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235091) (lf 900827139401121836) (lf 8781713105571002810380) (lf 117108257235091)) (node (lf 12148170901) (lf 7084261378811794538524) (lf 12148170901) (lf 12148170901)) (node (lf 65426915254295) (lf 9371864819434403758126) (lf 65426915254295) (lf 65426915254295)) (node (lf 3219847) (lf 1071941932995690510) (lf 3219847) (lf 3219847))) (node (node (lf 5972893705) (lf 1008913531800387648) (lf 8781587009179482718228) (lf 5972893705)) (node (lf 4094009373) (lf 8265060165114212745244) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 9371864823832450269238) (lf 15101305045) (lf 15101305045)) (node (lf 3506491) (lf 1071946881670430756) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3309943) (lf 10402725976) (lf 1105927)) (node (lf 2617548809) (lf 6420169582758764707864) (lf 936838890366042148) (lf 2617548809)) (node (lf 1035945575395639430) (lf 9298077834343338311710) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040712) (lf 9371900864724097204300) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25840603750411) (lf 10469531676) (lf 7305793433487435923464) (lf 25840603750411)) (node (lf 105015240155279) (lf 819738702581776408) (lf 1071953476122951728) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 117659287601196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724936101522781667380) (lf 1071941932593037320) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7822230218758660702340) (lf 1144008871808360492) (lf 6494001589552452780046) (lf 7822230218758660702340)) (node (lf 12282388631) (lf 7822194192156302082076) (lf 12282388631) (lf 12282388631)) (node (lf 53332287348761) (lf 9298167915131978907694) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 936833944576983060) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663780156267462668) (lf 1008916280780783688) (lf 738672810179985430) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 963856089681149980) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 9372080996614564446262) (lf 6376054815) (lf 6376054815)) (node (lf 3211591) (lf 91269867831334) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 10402840680) (lf 11208351879)) (node (lf 15772016811) (lf 6715326495137909162008) (lf 792724799788285990) (lf 15772016811)) (node (lf 48933166948361) (lf 9371909846634584522782) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792233005) (lf 14362214486) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11879440521) (lf 774706001822973982) (lf 1062924286098604040) (lf 11879440521)) (node (lf 4362477615) (lf 900803495874592792) (lf 8781713136357328388164) (lf 4362477615)) (node (lf 123159329734856) (lf 9372080991117006307372) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056435) (lf 882790748511567884) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301523) (lf 12080144436) (lf 936826794798612494) (lf 87421443301523)) (node (lf 499739) (lf 7084360458003596869660) (lf 499739) (lf 499739)) (node (lf 778323) (lf 8265042163909842763828) (lf 778323) (lf 778323)) (node (lf 3326231) (lf 891797948437413910) (lf 3326231) (lf 3326231))) (node (node (lf 999903581552459918) (lf 1144026466477916236) (lf 891795195497594902) (lf 999903581552459918)) (node (lf 17114325151) (lf 7895981169550786134046) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 12885819456) (lf 843877) (lf 843877)) (node (lf 3359063) (lf 138000521166896) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1062957274601717828) (lf 1204363)) (node (lf 1368227) (lf 17047249022) (lf 747687705881919524) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 8264952079822667284510) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 918844282663174216) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 918841536568459288) (lf 666607518621007880) (lf 11476770955)) (node (lf 103915728511117) (lf 774702706307989528) (lf 8781713119864653971494) (lf 103915728511117)) (node (lf 1053954476615417994) (lf 810742498443296812) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773452463) (lf 1144037459111051360) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161436819) (lf 1008913529518686238) (lf 792710506137124876) (lf 14161436819)) (node (lf 16308953267) (lf 9298122867041077215256) (lf 1062963869188456528) (lf 16308953267)) (node (lf 117112149942421) (lf 864786793483468846) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089213) (lf 1130500273023090702) (lf 2089213) (lf 2089213))) (node (node (lf 7896026205551489900678) (lf 1144014371850010678) (lf 7674638249566820237332) (lf 7896026205551489900678)) (node (lf 1400987) (lf 7896071240443822080028) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 7896071254737473241142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3506477) (lf 1130511269615927332) (lf 3506477) (lf 3506477)))) (node (node (node (lf 78582687194285503361908741) (lf 3162479) (lf 1130533262130511942) (lf 78582687194285503361908741)) (node (lf 3691372583) (lf 1135030259721961539) (lf 882795694703280164) (lf 3691372583)) (node (lf 8412670172895966150788) (lf 7896071241543333707806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 1144024264971518024) (lf 7047274567) (lf 7047274567))) (node (node (lf 10537246853) (lf 878288799225069596) (lf 747672310840082440) (lf 10537246853)) (node (lf 25841409253391) (lf 98966247473176) (lf 8707800048277673082928) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 9371810775139363586092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454063665) (lf 882790748243132424) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86321931657349) (lf 11544059948) (lf 6493929531958414721038) (lf 86321931657349)) (node (lf 846776247694688404) (lf 7822131141761518780444) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038939215151126) (lf 11677859886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 698140415546802196) (lf 3318163) (lf 3318163))) (node (node (lf 10268876937) (lf 1135012667535679552) (lf 1062930883168501780) (lf 10268876937)) (node (lf 12953559197) (lf 116558702215196) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 12214730806) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 792724797103849499) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 138004547862616) (lf 4764803079)) (node (lf 7046750217) (lf 7379400274593406222360) (lf 90167738826788) (lf 7046750217)) (node (lf 57729259987013) (lf 123155906297886) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 9371909871923351961676) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215997189164187654) (lf 963859940924637212) (lf 8707745983091911983112) (lf 1215997189164187654)) (node (lf 131404458746023) (lf 7527136356769936703512) (lf 8707755023276515573828) (lf 131404458746023)) (node (lf 62127843418185) (lf 139649520484396) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826975260727) (lf 85221278924808) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 17044108140563) (lf 11678277678) (lf 7305703364793423233038) (lf 17044108140563)) (node (lf 855784546461073558) (lf 9297933718055750565916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48933972287513) (lf 9372080992216517935150) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326221) (lf 85222084116500) (lf 3326221) (lf 3326221))) (node (node (lf 990895282651873428) (lf 13691543628) (lf 8781397859094644441110) (lf 990895282651873428)) (node (lf 4228243487) (lf 9298167905236374257692) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 900825486107148352) (lf 15101321375) (lf 15101321375)) (node (lf 3342663) (lf 1130534359494672422) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 13087146019) (lf 129752774901868) (lf 13356032135)) (node (lf 59926672416805) (lf 86871619387416) (lf 792724801667334182) (lf 59926672416805)) (node (lf 57729796874249) (lf 1134993975838375966) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 138553498501216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14026907785) (lf 819741998096760862) (lf 74774576168968) (lf 14026907785)) (node (lf 7583703085) (lf 8265060162915189489688) (lf 8707800060372300988486) (lf 7583703085)) (node (lf 14295916691) (lf 8264952088618760306734) (lf 14295916691) (lf 14295916691)) (node (lf 14020088513050675347516) (lf 1130517865075179532) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100615985504407) (lf 98966986162228) (lf 1071934784022577166) (lf 100615985504407)) (node (lf 516123) (lf 8264952078723155656732) (lf 516123) (lf 516123)) (node (lf 1007691) (lf 9298077846437966217268) (lf 1007691) (lf 1007691)) (node (lf 3490077) (lf 85222218334230) (lf 3490077) (lf 3490077))) (node (node (lf 6509813789) (lf 14228676692) (lf 8781587010278994346006) (lf 6509813789)) (node (lf 12953575601) (lf 9371720695450234617886) (lf 12953575601) (lf 12953575601)) (node (lf 942147) (lf 8265096213702441074752) (lf 942147) (lf 942147)) (node (lf 3178841) (lf 1130533260654116912) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p37916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161429648078a1e00ec2b38801100e217c40a87cb10ae10942fd86e6a9271cfc36c54918226143c0b985670eee1eec404548f8086025aa46d1cd1f4a452c0f881e71895522e0d9918ca91306cc9275487835a493aa42c53324ad520e01c81130a1e0754096548180ca102c29a81e7088e51043ec800910a61d9406d443d882210f2a3fc44528fb037ca2387d8a8f7170c0ee54798c0a1a92a3bc5950b1e1512a3ac39905c551ae01d850f022610940b987c90ee321743b8433b88220134a35433786760cdc1d254738f96143c42f88010ad551c632c867aa677196499d54638fa2518c372546f8c22184c014546d86ae0e92a35c4cd087551a692994678c8a1112a32c05f28ad209642f88250c01518e40a88568e7f1cfc3e8485190ba21429fbd3f7010d518632e868aa8bf10240198424a8bb197435253cd83764f3213bc27707494fde9fb87ca8dd307640ac46e58dd217f4372545b80664fbaa2cc21f04a1026604c8028a8af102c3248533088d51561fb94538bca07d214fc34724ad0a4614f8291074951463ee8657102a20ca9f7c4090c5a1434212454d882612149f7454b8a9616342a653a780fe4e9aa27c4fb0a9151362878424a883102c223817128821f6a579c1af0a6a2bcaa25c6490a72111aa24c06f012d1e4606d8791288f214c3b25445802200340cb5443801a0662227c413089d51064208774a87f01e4229543d8b6e50ee2ed85f4a71301fc9c454398302178c2a454378286170c293419f875e0ea41d58ca08337067c00c819a8dc718f431186cb0cae20ac42e88510dc550d610e804b046550ce08a8150a86316dc2fa4691803e02f49a7468d8d221814346542f90d21e76424879ca85b077408a934ea85709ac16454298c6a08eaa13c51f0b3d50961c683870bbe07daa11c1150331506e31884cd0d214d3616486ef26991e66a0d8798a84318c49ba541f822a055aa0ed2bf25821ab495e53ed870a4fb4430541b90ca21ca9afc1cd26be167aa09c13b2825506620885b70b7210fa3dcc87b070a1f1c3dc5417869a505643a87b190b61ec2a09c5c3266d07860e581e0a8231c6c1f386a2a81f177c2fa540d89fa1b3aa05c7d72813217c4255407866e0542a02c22104e200a2a01c64b088b102c2225401881601ac223484d908221329ffc05102a54ff610f864f0c394fee3278071049d4fe6036810aa7ef217c3a753f5a7d21faa9f9c51527e3219c3fac85b0fe94d0e3769342a7df011c21e53ed90e21eca9f5c3d307f91bfe1d786fe8847102421144438816110a9f4c85d0fa92ce65cb8b390402297a37fc6ed0dfd4f9e204862508e2108a9f2c1d514c94f8e0d9850f16294f86352826f07494f7e08a81528f1f0fbc3c753dd8b7e109c26844c1877219dc38141f5839a07d225dc4bb0ae213029edc5a30ab617ba9dcc6f30b821c220adc5b10cde4d0a0aac1550022056a39bc05108711cd600587370e69001e99f88168003001c00093b8a7b30fd438e4753a76e1d4a9ebc21f049d4f4610f93d0a7ab0b4c9e9c21f0ca2093a9e8c35d04a14f3e18f83a4900b01440ab473b8e7620142b353b583964ed29e6c11503391c7637a871ca797087c12553c9882208740298028a78f13ec2cf484f8a12159a265c631099610fa3b6c85f0ed920fe42e883e8e7f1cfc4274f379e723cdc2cf53c58c6a014c21d53c3902a1f429e0c50f15e14efe08b83a4a77b00a4053c1d1014d4eee16882cd07494ee62b3937b08494ede4208804a76b167c1c781e288a3104c22853b38826114a9d8c65105c94ebe10f93aea74f104c9d353af84a2194424853ad8d260ba29d5c01f032d4ea632e86a084a71bd4129864f0e394e9e3288452a74b046c0cb53a3822a065a9d0c6ad256d13be27785f4a73f0f1c0ef539d829a04ec014539b826e051c01441df8b86077a9ccc5bf0a494e5e2098456a72b104c3288456a707072c9c15393843e194412953918b7213bc268538f8f9a1d6e429875aa71b170c0a1852ca703072c9c048398f9e1dbe420876e8f5b214c41c474b8e961eb29c5c85f0f954e2632882508fef21c43fb538790ca1e629c2c86310311ff63fb887110c11fee40f87fc8e871d0c3fd537783964dda9c1c5c727030efc0f0537f877a4d929bec56726f71f2c42f880081a3171c068533b8c024cec3e453778b924dda9bcc7cb10be20b29bbc3cb03c14dd632e8688908f211c36253738f56216c433537184de0b929b7c60f0c2a1a82437c6030c0a1a82423c86f10e2210a3a3c747108d4d5e1db9356a6db4cfc430536b86be0e641765369819a07829b3c22104460e929b2c26f05611a1637983c90d0a1c229b1c33703811dee432877aa6c34d4c1fe535f823a07d29aec7bf0f5321943d4535b89f214fa9a0d3410d914d663388288a6af16d43388702862f0c5c9aac26f07820e929a9c8630f7d4d461e18141266d4d3e0f081dd0786055a3c7c1cd02fe07d2354c85d0f1d1a9e353860d0d51208e43d83fd0f8b1d2c3e247338e66208c300534d8e2e4d2e43b87a590921e923d0c8710f414d2608a8028a68f07340fb534589f6149a9a1c6c50e064d06422886390ca218a3c1c8710f051e1643c881f0f094cfe438886ea67b0f04156533b90ba208a99cc86f10e21ef2068c1cb01a20f1c0f047498e921dfa0efc1cb0286077a99bc1cb03bd) (ReplayFast.packedGroup 6 0x600092152966019a000d25103ee0b4424292370c4a493c22c829f04860abc031914b07fe14bc00043ff80ce04541688043082601bc22b94230c260ad60728028855f0b4492b829f24a2190410b825d244e03dc07e914b222a026c01c82af0a5e536c3e888150f26215c12286e5056e0b0438586a724a50abe9288641042e104c168806700de115ca11864d03ca494c16087910489090e9288641042e07dc1688485246e493c22c918d289a1f4440a8793055e09140318242855f104c168806700de07dc9278485246e1164204925724a219048c688070a5e115c32692530582090ea6b914a83ef0d04a5b824305a2493c242923700ce495c14f834100de535c157918d279a150c1a082d100ce01bc9d181e5229649443128fa504ba08fc91380fd03ee44541ff83f307ee026c1b98ab701b60c9436f876324aa217c286884b0db10abe1a0806729ae452c22c82d1249e121491b9251053e143ca2687c90f9608fc42e885f0ec220042b3852f15e50a7e03381bd05a105d6038821f05a6093a071c2af07160ad2033d24f239a06b492891cd01c6019c168807100d2490c32892570a6e4ecc22c8485246e1894000c0010a1a4952071d1cd035a4734168806724ae14dc10f82df27120d040388651049e0adc14f9251290a1164242923729224634021863d0c4a42bc8a580e3244e079c0ba87750eee21043dd883110b2521a071c2d101fa44540f3809b01c542be16f841305a2019c038821f239a494416982e101ce489c92980290d6a044432b90af02e50a7e03382d1043e0b7c9c4834100e2194492b91cd0a6e49440df918d28d648dc24293b280cf473492781ad242a4944a44829f239a4854a6b914b05a2493c033925701fa14dc88a81e7013605d43ba88410ece037214fd1cd053e4852a6fd3ef26f615aaa6dd3ef24a9535e928948901ee0b42a69c073272d52d635686568f6f16041c287b71025521616f948505a201cc928948f012e4634023923728d71024312847528d5521629b925681c705d43ba88410ece038aa26c03b289950b603987d58c9a4eca3b2c65d0d0d0b7ea5a924f2916534c8e682d1008601bc16f92512486493c23494b5034618fc2058fa501fa03dca4291152296111c04d87d50fb2217442987ff0eca50b4284856304060372a16c11502ae054c1b2942d033a53562c285830a89534e92781ad29690b7e16f925129130974913433b8c620cea18bc3ed062d1dfe3bf83850f6f207c3db42dfa42a52d4a4482df2319521e168925700e2087c92892550c461b2c32b86e70d6a0d04a6b925285bf0b44038948f091610440d180431f4a521ca6a91cc85b701c410f93fb0c9e0b6c16f94d2a9b309ec0575489a91252d2a65c6b50cad1e563dd8794a96b52d416881bf29b24944921924f08d218fc20594db239a14d422387db10821dd4a65922705a203dc8a581e7053e05d2a6dd4d924a2490c927846905a252d4021863f08163e940378115290a111c3ea885d0ffe159c28493df02ae0d949e693a30bc6097491380fd269e16142a254d985a2485403892512486493c23494b5008618fc7d2809724ae122c299945708221f743ec881510a620cc3b294d5239a152ca6d865729b2489c07b80fd22964454a6ec1e701360372a6dd2510c464952a6cc2d100e2087c92883030d6a2b94929836929af193c12854d5843e0d7408a93cd2746092c01485e301ca0fcc0fb54d384a253461aa83a4a99f1f64429876501b953360ea80b0a96b490c927918d296a495aa65c25d24a152d6a5a9250a97703dc8a554b588d214cca2b87d510ba1ffc2b3851124a9527e2f093d8a8d301c404b54418e6a1f5a857c77110550b4685782d100be52d492142d1a4a242bc12f9215043e52ec9138fa505a252cc03f865127124734127835905a6452c92781af288207c40f38a7ea88342bc928825f242a0b4410f836b27110b46857924f036e51048c6946905a1523603d854aa8d3494424990af248611b42a581bb15dd5106857802f0362490c928863f081642bc23682d10a5e531c22342d1a4a242bc921846d04be485410f94bb244e0b441ae807b279a092c8c69469005e1f543ec885d10a61d343b294410346021aa20d4bb244e4944857825f242a01ec10f835d04960b4c8a582b715e7066c0f280e085a34944857924308da18fc205825f242a473416880772296493c0d78535088e1f5442e81e70e9a527ca2042d1a39a4944857924308da097c90a821f2976489c92b8539249e124c579836b04960b44169948ca993087c128824f06aa4eea348c5c70d21531e3ea885d0e9a021a3f9c8650fe551362048625289952e620594b8a98b01f49ca54c380fe4e52a13c1190b3d14862909426a98314d471054bf8a2610962048424a97b18fc222546985aa51a2a5dd25104ce42baa59c21f296552e629a8446a96f525490a54b580ba52d410f9214a96b017402d9215239a52ce1ae9388a96302842cf54af80f24e5aa56c65f0b3d523e0df948ea95716fc2934453882601cc229483790be20daa54c62d0a261b62a53c1e50331529642e8760a9470a0431584b528e1528613a82e28f6721c43d98384a93f000c0435481835a5202a4ec1130352143c01d812ea93706d4288856685230a440835499a8fa519aa4bc6150d49525610f93888a5b06e404b45298a52)) (q (ReplayFast.packedGroup 6 0x84c10884e70ad615a41d685b303ae128c2858531299d441607e8063042e44148e8919129764462882d111280644128c4c07301fa104c8c48043279a0454a11835b268e4e5c2c685830b1e184c01480a70716078429193dea31301cc07e8063042e472407e9188a39352dc88c518991624414888c5ed036651ca458c40901363e9401c94a30f91220e0318849090a1164000923b29ae03f4888809b110647240f381ad0bda03743b393b70ad214dc920488380e603f4888809b00c6220ca1181e50bda4e5c06e864d294a48f43f586b309d5220e03980fd2222462401a809b00c6085c2f681b303aa1fbca5187ff0ad6144491f47ef9106215c458475f89ce02c43af87eea96f12bc01c809b081252dca5185090a1e1d5c8c880b10086074c9ef54b78812026c25794a3296d535e04a8848a97700ec04d84af2975533e3c98778a8e751cc3e354bb8812044c2878731296f1f2421054a78c9a4e5aa51d4a50e62037408894a6a72718e49cb525187ee38862f2934698971d9c9db856a9093312c9c9925110923882a48c13d02413e9601c8fa49c43388489d54678c5a1092710caef1c4205940b18da928ce3122a45d2290a6e48caa44c6410c96491a3b4c7690fdd521e922934f035a2c2c9b58a7ea90b07c41f783f32795520e1df9336a8f70fa40f85393a4ae49440d188490002312c89d914f27264532625d25724a221240008c4b1c42475ca6092618a7249828ebd1cf0a66475a625d1cb248a4d3ca0381e71c664dac625546b8fb64edc2b451c5a38a474412e91c6a8cf0fbc0f8546586320482a26c31d0241209e4138000a897533c222543f8b721344a14c58f0be950360388852a80f14d429b924ca80717b49fdc4af278b00e47d284e7277b1f443e65393a29201a429a863f088e1f6c9db85ed0ad149560f9858d24a94e262938438a6d7177c0f95369a22607548c55359a22e53748e753579056195a9a7c5ed2489495e0398450a4ab07c40f983910726163c09093bca4a717940fc5251800249440398826a4a300042288826a49f126c0534fa39f423e8c2cf524387da4daa913c1e723a12126913806f239a00440ce819907de000402380411092010c57793470b06177c0ee8e2304122ea291bd247242609749125227811e4732424c06f1091485688684af242121262288848a39b01bc0de8096a31b193421d514b8c7e1afc2229115a7ea13aa857c6bf0d6e49927d2c4af27cd2bce31882de95e321549144871816a00a2432caef1bb20834711485f822a508c0ce885d87de216e2ef934690b316f41e181e090af16f40ee4827904e4914232925890ab14cc919485385aa212e32793d690932124922845b247121262378463246921061a0819a80171dbc005483595ce2a140fe8a68905329ac1058ae8904f11ec2319246903f194421d415b8dda056a40ec1cb269d20560d9948284a7087c129481387724d62033c41100cd204635894a2901f102ca25480d822e501a260c6ed0981202e2e393688e0b1bb438241d7838a075a20fc409083d1086204842083d7071c0f54245842e0912223c40b088d1c4e37787128e331bbc38c47158dde1c52388c6ef0e21201e37693568e031bb438047038dda1c0a38bc6ef0e2d1f1e23a944c8f031f1c3c04745903e1d123f4c81f10391eee40f87e88e831eec3a047698f761da23afc7bb0ebd1d563dd87548e7b205439e47dd902a1f7201fc849007d1f9e42487e68f57216c3d5473990ca1ce21c2c86507091f8e43287e28cb721c432d479390e21e4a3d7c8710f5d1fb642088548f1b21043c647d190a61fb23c5c8530f151d6642f87588e632174398465b906a196a300c8290c011f2e41386008b03203c2c047b5902216023c9c80b0b011d1640985808e7320342c043858f6a0e1201fc745007d002e39c800a8e631cc4005473d8e7a002a3a0c74100151e460e5947a8eef1934227477580ca519a3b0c5bd281d1cde23594648e13104ca1f46df843a50a2367c21f27f51a1637b940c8b8b01aca01450788221cda265c4110995127e03d93d08243073c09044578dee1b3a13cc22104f1093610f824c88ab105424f41db8396076a0eec1cb03b9078e0e581e28477087411d4239843a08e211ac21d046908de10e82368873104421c443f882210fa21dc41308a90c8e1118322886f105c2834233843a08ca0f9c1cd03e507e60e681f883e307340f843ff8de61c2216fc41108750b462088436855f01fc9c9429f88224f12128c5c50d09092e032806b2285019e264843a80030b44033806f0002490c16f806500d6452c90a821f053e0d7412580ed2746463492781b30002490c16f806522960b440789115053e019c035921524a203dc913835d00de087c12580ed274646340ea8197023a094432792530d6a0abc7d285450b06077453542af853e000492182df00d64854032914b05a2019c037835d055d093e0148611049d0abe10f819b01da092a121c4fb0a8907de0bb80288003019ca5982d124a2485412e92272976019c90a925104ba489c16881f7090a48dc92784590002068c03780630366463415780fd068208fc88a93a3013600e40f294db01b652943e441f780020b44033806f249e523ca4540018002493c1688067037a01bc7d29251012e523c0238041231a48dc88a850f08ea0754578947b14bd) (q (ReplayFast.packedGroup 6 0x10c2e287690fb21f6c2579447276e4be406e81e5265e508c297825924da18d4070510580de040c07e931f227217b404b8fafa63e116424292f927f64cba26cc4d90edf040c98f44d9a65e03dc8c081e700c211ec07e913901361364988863f2895136626d815d01ee01cc26c92a1281a521499986b318c11366039948f090a1362098c7cf0ede0754098484b828220061e185c7266d136698f932b25f2097412c92d524da011488891c3067a03f407b82332272460413d8039013612bc7d2938f0165134e269858709b10ad608a82b528450b86170884a8fdf475c29a9260813301a4a5c4009813220048a494d7001244ec3f7914c90931b2c9f786e70fda1f3a004c0991002452400488490002453422c914f22aa14cc2f6864900e23ebc32793d09f5f454c359911508850a5e14b8fab8cc23baa773c0650eea0af4a3e4af18d7e1acc917485f8cae1b9c3f688308bf317e4274483f824200a2273c82d0cad092e0f3853918b90266004824b013201c4424845924b2000431f8065088a4fa441584e724521afc41f44e780020bbc27386b3107f195c311925e89cf48a4429925c84970004424824b0bda002404c806500e211649349103035a06cc8e8919106ba4f32125c09900ca212422c863f088a1f643ed93e90fa24edc41580011092116431f85b30bee00242208849091601c422c80010d7e1acc273864f10a65164578835d0496471a273c047001201c44248459000249bc2f6853309ce092c73a85630942475404a885f1dcd1fae35985f68d37183434345f98c761fac3e8883f105e1a6c2fc86569dd7027c13c4099813220049234099a9ae2124004800101321afc400807108b2493431e8001269e13ac77587eb0fa20d7441f882f28b24f2c32b864f056e17e434d924a8d53501c8e540999092026488284191002122a04cc00900e2026400494d71f561aa49234fab801201c4429884908b200042f6880124963bac31d86b309d61fac3e8883f105e195c2fc869b056e3e661ae93ca9f2b3e94257910a9897128c3c948838f8e21069bc865690030024354c071272902669ca9224801300248a18099228a09748a740e18ed2158c250888280130024000809910920384907921900ca116431f86bf088a1f643e884eb0bda485a2fbc5ed09d503864248459001217143ef87950fb2511c325806529ae17dc15c80e10d52097491345f7813217dc91446a9908203822fbc0992456212422c8009000217143ed93b70fb21f4422085ed09161da4275804709421ae49168631087e142457885628a174ef47d240098132212422c80010012483c90992170bda01cc24292192422189435f84eb0fa220bc9c98656801302648a880991092116491b84850bee018c00086a90246042c0548009057209747d58faf23a2489c91d88010a1500260318f991f2a471c00492229003529407046a98bda018c8c482b904ba4744913923b232206b4070850f189517de000809910921164a6b806f090a17b42098091021617dc42f8115279a281c1b28029016a50ca2fbc5ed00c6462415c825d247646440d9850f007615ac40087ff27165294354842501c217dc420c1e5108209128c4d223245644448c35151a452451e12e9258a2174ef42745105a48a121491c47ef8a6a06b458445678a1e06a42b347698b8a4fd4273424b8bda06b42b4416f8076026c25794cc813302648a6809902de212422c9217248a085c031840b0b8a1f643ef9447049603f49ac424b80de06f407e9117013603740f28199284604443f7918e813305bc424848b0132450c8a791492912092c0008047109211643b45103a8ae14cca3547698bda11143ec87db27d21f449db882b09ce16cc25091510c6210fc28485630a66455204cc84902de122c22c80010132486490980650c7e11143ec87db27d21f449db882b0b66486c31880470bda139c250843f0a12158c2999220813321240b7848b08b2000410b80630132491c2e287d90fb61f7ca2393b7081617b43b49103220a4742881c06f01fa446404d80dd03ca0664a11811123221fbe01a874081330004424845929ae026402387ef1dd617143ec87db0fa24edc27584e70d7212848819105835a14d42b45103a3a618c421f850923ae158a775c0012396079ca4347ef8bda000204cc063008e104403780fd0fde17143ec87db288e1f449db85ed09d6139c35c84a11dd6217c08a942303ca281c04c80dc9dd73b9c2b58563036614cc8ca4ee78a1210fc31891930a2249aa3f7c411269e1fbc42f811528464f341f78a07268e00a41b285830b1e029ca1988b1871607823f7d11301364d3c031821726d2462c0d980350fde1d7ca5184a109621ffc924856b0c62220e284843e8f0f188c32b4769834617b42b4856b0a6a47440dc91910a22499a2d9c6210d72195a0b7c84908b20004242816f2432485c07e85ed2422443490a93c482df2124242807308b200040b7914f228e190431280fd22063e949c5882d0cae1acca5391528a630d5c0ce416f842e212424280730002018c0b792592472025407e91171f4a22c43e494a526b105be0318849090a1164000888329ae03f48c49105024605bc88c9227013612bc2f680dd0ed2139a0b7c0632806442c7758ee7001306b40f3850b294a1dc406e80e1001208fc0b7450b8bda06b43c387eb0ffe) (ReplayFast.packedGroup 6 0x4dcc198526d867e0e64156526b87260ab2934c14f266d498633b8be2a4bf19dc66d525d8fea1452926cc6103f62f12925c7b90e3149063708714a47f1634291523d86221eca91bc3b10b5602b4913c12903ad4886076885aa42b03b41745213808a025a3fdc7fb10f148363dd886aa3af45e40f39200a3ab11542cf51d1818a07828e5c2ab04e61a1a8e4c05115e5470e30a8686a32b013c119519197f602b45a2518f8b7a4e028c5c5bd03c1462603e8450a3030fb4a6882eca2ab06e4a115153808a08da8a8c07526911ede27c87b6822f045c191514f8bc607d28a6c0790fa9452e289946685c301dc17051498f661e5c14451018c1e525a3b4c02f08ee4452058c0b1220202bc3b447878c6a1e1a057c0af265d450e2f19346815f02c488080af04ce4b52374c0490dd142163fc853aa107013421c45438a864e5a332c63500a610fa126c66504f102be05782d50c9e51e405782d50c9e4f5c006824d016244048429083265e0994936835906aa450a89cc115067a055a3c3c0530879019e0268066854b0cf411c40afa66602bc997802b001a02c4880825f04ce099495092d524da014c027804b25f2470c89c8479054a4c4402f8787241a0d749e582b705a6460404d94988f0f02c488081a70fd50a9631280b1220211e412f92a1229652cc8c0920d00b2069c043874f271652fc99a40afa66602c4880908521060a9489c80af0f0e49b4997825f04ce11b495092d5229e4c423c3c0b10f0e4402057d32f016244048a481a3005a4214841825f04ce099495092d524da453400c807f00f601dc988920d2302069c04d877523861f5c19e87590466054413d81d3015d45368a694c90c0608e411b8335051e4eec1d28359279545260589101210a420c8a49311265e097c133826525424b54936914f80fe1944a64914d85320ce4119514b80f202c4880825f04ce4a849ea92d4a29302c43f59100a28708e411b83391f5f0a3c1d247eb8c8a017c01694c70889171602c85c4854b02c488082a524da1e1e132932e854b02c488082a50ed34a8412f932e854b02c4880908521060a9496a8267265d0a96152829b046e50d43018605066a53249dd8017049a09e41ac83a48b8b531c3ba42a586721faa096c7f50b0102c609680b10ed24a841b2949481631da4950812d00e63ebc93680450472180c9cb85c5090a4be499593350a1a121c11984ed01624b54997931f0d7e421484194b3292a4f5c1aa835904de0e941529139095e394c27d85230edb160c2a445c5825a01cc7d7926d008a171411c875d8c064eca2e2c0b125aa04b4039932f1f5e49b4022809704ba4a841b1949489db032426942db82f60482096c12d26564c44997846901624b5407880ff23024c7c03285ed229504b616d8faf24da011489c812d04720f04276412da6564c4499784690c7e04b47d7926d008a18d497c933500724fbc3e493e90132473490644ed85b602c49b2932f025a3ebc936804525aa1e1c03893cb06c6025a16dc12d26223ebc9368045046608dc16d836f012d0b6e7d7926d265e18fc995863525f2117405892d500e201bc03692a1241a460415c9480825b4c447d7926d008a4cac05892d5210a420c22c8095025a4be42e2931f01f203fc8c09139265e00e404d84ed04664cd49f787c927d21dd4999825d25420ce416d44ed8c7e4be489c80391f5e49b4022932b04f613b499a93ef0f921f349f4875b013202bc90681d303aa50cc8e144eda2724be47d7926d26560f0419e9335238614a40ed851309d91716988812d09b6122a276c1b327c904b69958489263e04b48c080650bda1d72096d32f0c7e02c496a8489263e1afc7d7926d008a18d411b8239078210440458459265603c489c82b1280a171408885ed105a20ac417876d27d21f4404c84ed241a128408a843f238614240d981d5006a04b23aec0b125aa1164242931122964cba3abc1e7013609f401b806103aa02bc3ab875d294a1e3406d82f7041d44ee2c685f49f5f02c47d792d4a22b143c2124faf84c64cba441d36d0e2d1fae15282328f0f0974950476981624b5412e932e8ebf14d423184468b8b01b405892d504ba4a841709333266a1ad43c34317a8b24f5c11c8317046d136631a823881c30e4c15840b182064c7c99584d901624a84a06933301ee460407093110eea1f643e88103263e4cbc3f5932a842b18d411b40e181c203f489c416f8c4a220a070c103263e03842f6932a81c303848e181d501ee460498f80b1254200d404d80a900e21d7c25084af25f2011c2428439103e1e44a1e8bac816303848e180f723021da4995810301fa4c7c89c81b303aa17b401a8215262205bc7d7920d0162079c3ae878d042105be07b91810ed2040c98f80fd22724cac07091c3036607542f68035042a4c447d781bd14be215c57a40b181c2470c07e9139006a03dc8c0809b03aa040c98f816f01624be4250829f24da096499742158136018c2e287d70fb21d64a23878b015e037c10a827b056e0fec1865111853608da39dc73b0fb5442e089809b006a102ca2080988edf011411947698ed21dba882c03b0812044c005949c8ed34cac26cc47b265d038699580f72302010c26c920d03724414988810301fa4c7c89c85ed08c60384950940d26661dd43ec87d109d61acc99740e18136118c03281b900de)))) (q (q (ReplayFast.packedGroup 6 0x14c0238eb2aa673afc0228f9caa5f0d74a225525aa4a54bca998eb304ce3eb2a99d52f04c2098c767552faa4a54bca95d52b1dd154be2c5859d127a011c26b838d073e0ac4a929523008e54cca978f9caa67011c1318cc9096a406aa92c58b0b3a07440e793c909ae24f4022838d073e0ac4a928ea704ce3c12a92c2812a4a54be25a8cc8aa4b3afc133901aaa47548ca928f08aa4709f41408fb29e6f0aec79b493d871a0e7c158859d039e162c0e895231ffa3bcca998f97050624f4a9784d6927b3e5c14181cf03a224f425884b51fe23fa42088029043e182c7e082df091254d612b8ebaaa670e341cf82b12a63073c0e89532aa47548c1c6839f0562073c0e8953104fe0a047749533846e08743048028aa630e341cf82b12a6124f60e781d1127224f40145531839e074449f8943005154be208893f005154b6a96825504c23adaa96cf9104b63acaa93d52704c609747c855279f5a09547eb5523871a0e7c15881cf03a23c24a918029043a3ecc13e893eaa470e341cf82b12a4e3f6ca9182551f65549e0e781d1043e00a430495272a5208dc7d9552984c641aaa93c58b0b3a104426b952704fe24f4a94952b84c63c12a94c411096a098c80d55278c121044a938281127a12d411b8f9caa4f08dc774552584fe3ba2a91c609046d1cee299873b28ad548620b84130a8d547e3188522aa3b088410f82e2aa37170c052809d0b3e0e3c0f05519a6ee0124663551783160644014551584ea0ba2a89c411082a133aa88c3ef0bc6064c0fa550f87de05fc0f8550d8bc606040f9550b8bc606040fa437587de063c0f8428d8b2a163c2a44287851a0dd41435509a5ca43bc23092fcaa0f22cca82c20511152bbe4438205115d297e05480d50215268e6248a5f0402268c57754f78dda53daa80c5ad0da61c149f89500aa07197c22a550189f2154c28c54ff85ea1a649684a5f94be37624d1ca5f1892268ca7f4cc78b92331aa7fcdd9040a388aa7cc3ab05e653e290dd0b524c6097c90d5373a6e60cca71ec5c91c79128e2be84a30a2d0bae27b810c85cf0bac1c982e6a9fb050c3c853ad87864eb2260c5a51bba1302a7dc2f129f309ac14454f78e8a1c0a0f5c0d503d553d60a18524a9e716c4a0154f18e8a521a4d1c36f1345519e2de93508e2b21d438a4e3d8282331a4d1c729134535d60639376998f0f2c99b49a386d6297c62489a328ce37642de8d750cce53c46638e3d0cee387c27980c7266553c666086711c4d35d60cf83d51aea36a4660831105fa089c1fe87bf270e1ea4146832d0152048c42b54ef818e0772a33d4671bb153b609994eb8a0604823c2c5d907c61b843c254e980ee4f2aa73c2f504d619cc0568288a9cb09ac11f82c4a9c7481c0f3917ca947528c43354e18d3253361f185d90e2d297e1b88a5ea75b05040ed4e4189c2211a71cc633046d38de2da8671299e1c0a3c0c3b7246e1b4c3c0886d297535de2d887029a5309ac8a44cc586ba01ec9d14af785ea4c7a3c2c16b0e321e140f54a5f9892268c52f872b0e5a1c9c6628e3704062bda662ce4115de080c6628e391c760bfc1dc867107c617646bb8d2904d61a6438b887310ee4e1c3d294cc9aef17641f183bf038e0f9c184836906da36ac6bb81610622089ca6e826929c21e0c99f81eb0e2e03549d654e18f2e1e9c146832d01525342a6ec7b30f2e0a12a52c07b27952eb61d88311044e0cb4a52828c94bf31243968a5e95eb18cc11a4a5f975a297c0ff8af4975b07ec1018bac9c831bbc3768e40a9b708fc1614327864e075aa6bc4bd0af217baa68c12303b5533e135886110d21e843ce94cd8e8e0b1414282590d85532631983fea707031c9c154bf84d60bd414454bb8cee16c438254b98b621302a5bc3cb03bd52963d5879aa9471fd428c5497811e043aa44c3d70e29521e1da86d30e01268e4d18c488a7f1fec29f53118d32056a4d1d31113463762a40c3c7018a076c099813f23a2161c0448029280a4de407b80a6a8fb13cc2dc85f4a72703049c9546b86060ff2a33c1fd17514fee34c8716a72702dc01453358b1e13524ebc4a30a29268e0fe89a326224fec4eb4a7b89a22756318843c8e8b1d1443549a3a62229ec5cb83c7040a0f540fe89a3266a2bd40f0937703b64e7c2d08e390246050409f81331c5a35dc36983af0e0221b43e288670f562754937833307fa0c4411282ef1b564e4c17b8d28a8970c44a20c6d324dd501e337940387fa4d4c38153fb972e2ea29f2d20d096d4f56a0a8714a7a30524293526f876a49bc3804b97878e2e5a9e2c5dd0be94ef627f8120a777095c93c539384de0fb415580b700524b5612380eb05c52e5e2de91d093af4b545cb82051759268e4d1820513ad4de606281db26f20ac29c7d36905554de6155813f26d318cc11c535989f6151a988c37126214d3e0629376869708fc1a55349818a076a99ac0c517594ccea1484d4a65f0d240f382caa65701dc014531f8d32211a8e1c60723854c4653d8aee9bbb21ac56ec7e90bdd29ee0d1820104062b7453d4c37867a013c11c4add8e5a388a53dca7b15ba16f46ee4b3980fa4e8a423c8470e2d2b7656e91d114f52b761de83c714f72ce456e820703fa29ea56ecadd03f630da97cc5df0f1d4b560ff81fd1bb94a86a178284a4971bbc3708311249548861f99220a4df) (ReplayFast.packedGroup 6 0x231e1cf81cf03960e540e88633008a08e4a37802911d60be418188c711a20b8c1b0945892c7549c7d6864f0eae127c7bf4961839e07440ea8f5f008600a420990390086406c0e781cb0b161664aab81cd012a268c469c45d20ad227e3a78093127a227c4b0906f01260e7c1ca82e91e620af4469496189d203e43a748d39e0a1d3c049839f071a4f5ca37804505563eb413e8c8c913f41bc80d839f039e0e542c5859903a23f5c17282bb2a4e18cc022823900520cf4839852b1ebe144c4b1488580ca51fa274c89f09d20b8408544e98e9e227c10f8093039e0744469904909d2104c01480450c4f098c00044e991a641243a7889f043e236c8088efd012613a41cf81cf071a072c0e881cd205e117c4d18091012a51bc01494590c12189c46188bf110a0aac100823906c22342313c1cf039607547ab815106c2189a469c74f113e087c49e81cf03a2234c3198045047251bc014945906c2072c0e688d9121e07f44d648d381261d3c44f84e9043e236c1cf838d055616742c584d11992142c257952a8a17406c1318f9c89d309ec4458961043e236c46984e908e23c1413e8fac89d3087c46d88d32a5609f42578fad1f6e142c27449619dfa09f400048d391a63bda313c9ad040e189a48fc1cb11b12426093950091b7073c0e88411008e00a2469c27d1f39227e44f9527012522ce15c8960913f54c40e881cf279216742c584d1043a1d3c02280292a9e24f40e6889f1dee116c4d180950396164c2c581cd1e0217d42f688b311ca07ec48f489f83a2073c10e804500524f24319889f008a072c2c58599204e08e419e8f4f0a56075446d8511202d227e0e581cd095e116c4698909138e02540fd889eaa9f104c3a781cb039a3be480584af11a624240ea81fb1ea606fc44f554d843a011401455319f9e024c12e904891170114a9844e98d6e13a23a7c88b1d9e1d3c04985930b32096c7eb8ed78ca252ccaa7474f91163b3c0498f050e9e0e7c0e7839503a240e476b82e52a9a4f24a9c554da0de40e43228ecf005a406c230805f039a11143ef8755010e068c0d881ab1ebe33147bf4ed791163b3c3a7906f01263c140e881cd20ae11ac76b80ef1e614f0e65c8b4f03fe2fba9d8d14b28b63d6a3a7c93d0e9e222c0498ecf0cba096c1308fd71f5a087c32786332a624f0c00a861c8e9f222c049839f039e0e340e882ab27924ec4aa68f05203600b482b825b1fae193c170849f1e623dfc02c81af010e1d3c9c593ef20e5554624889a2a8ff026ca3f554d91163b3a9d8c1d1039e4f2422c87d51d9e406c23090389d7f3b0c22f8ebe9117024c133888b1fd2024a445c88b039e07449e493b11d7e11d476553b183a2073c9e48ff1890211e480b4ee7873e0e540e881cd01de4ec4384488b8126099c4458eca9daf026c773488b8126073c0e8888b1dae3afc9e48fe984c63aca76bc2670125274e02894329117024c133888a914f073c0e5804f02a5222e3128ea70072097475b888b27de3b6a445cedf0c7a164c2cc87c927164fa441686570d6a3b5c327849f1d62152404c93971d851cee32e93fc8c4f072c0e68885111607f444c40939fea3fe449e88a701263fc48028ff9039e164c2cc81d1039a189c1b581a10a8a104c4e946279ff2073c2c9859903a23dbc2a485370c4e1cec4e9c029043a087c4e8cf9704b23f0239dc1a30822104c7f48fed092201a439d81bf0a1e3d22313c1cf03a227444e980288127229c7fa8ff90b261664aa88fc1200a55347b7854901261164234881f1fd9024e29b81cd0c4e3aec04989a28c4f189c0e781d104ca3e5c9e4804f1fd23d243b4937b0acd55360e785930b320734455c35d034252cc2a248a79ff2073c0e688a70332065c1ae8fc12aa216642c985450826073c0e88029043a554a453cff5039e07447b7954d114e1044aaa8029043e3f02453c1cf0b1616640e88fe92ab23d24292850f035222ac4538028aab3073c0e5858b0b32555e2918152aaab3fe40e781d12792554e12c8f969fe3116423a847b1fd23fc43189544aa9b3fd47fc954d1f82554612c825f1f2e011475d554daa9a3fb432885930b32553e2a49396aa9b00ac7b78ff90c7e11a404c80690fae1f7c9c587552a9a3aec0d78086aa9b011c0218fe90f8e3d22aa5c1e714a5189e31286271fd2014c7cb5549845a0aaa02ec05f00ba016c7f68fc129663dbaaa3c265054a3e5aaa2c4c705bd54ee48d81fd136551be0e781d128dd54961608d2a927b24f4a92953b1fd2011c75d80532a873e5c1328ff8aa7754947798ffd127a00ac2ce858b0b32106431584b509ae54ec1418f97008a013c75d8f491fea149423b81b50ed2143c57d87d31c3a1d54043805f00ba016c7f68fc11ede4e54224818728b154ee2c5859d0832135ca928ef31ffa12d449e838d073e0ac4aa1804f1e9210642c585992a763fd2aa1c58b0b3a106426b95251de63ff425a893d00560e341cf82b11f2e550c75d8055096a18acaa281a303763fd47b7847700b64fdc2115545896a073454a82571f8233147b781af1fe9550e0e58b53008607547a45541839a268aa92d525127a550476980452a523eca3abc1a50ead5506a92953f84ce41aaa9ec36528b102ce04d80b2aa7714942878ccaaa7309847d65537896a11e421153c38736166422b483d907a4f0c2115533aa66)) (q (ReplayFast.packedGroup 6 0x23629a850f03522c4a040c081209a02347d980af1da641ac13181031ff902be06f808d81ba407c0578459011a0034015804b008a013c49e8ed31ec61d8c81e905d20d606d43e387d30eaa097c0438fdb00b24f4c1698f348ec70234057804508820374248408da0d6087406e901f015e020482681cf0b26162c2cc81d10ec63b4c243905d207a41fc291850d1166229c04681b900523e0ca9088ea9167020482680af0ec63b4c82e80dd203e121c81e863f0c4a087422c81cf03a207347b1803b222a1f249f480991f0601bc0148609047206f41b281968ec71d8c81e84130fb2553a3b1c0dd010602bc220849081bb02bc040904d091241ac76980dd1e1204041338ffc81bb020482680af090640f42448ed300be41ac31f905d08b2073c2c9858b0b32074406e8fb327921d8c7b1954f00ee01ec79a8f830a8e14d4885907f0a4e1444510476381ba3ecc152c63500a60a9206ec081209a02bc24480dd1da502be3b1954111663cd403c806d015d22ceaa0876311663e0c037807d015d22ce06a8f991fb622cc80f8763001a0204826839f071a0e540e6907b1da603fc0818ffd05c60ac415c821503ce548c5f4507baa9e3e66aa0876300fe01c4057d03d015e3b4a459c1cd134622cc769847720b922ce3b18073207a117482e47638ec624f48358081209a07340818ed31346120482e4763a0d60204826839f039e0e340e581d1039a03fc0808ed3134611e480f93c9009a13243b1415f88c21112057c46b20b902060578f0902be03f40408fb32a523ff23ecc1cf03a2087c03f802882bf057c7694763855a034a0afc0df010302bc78484db0b3a073c0e5858b03a2012c3b18fdb01024f2426780d305363ff40af80f1288d057e0578f0903a2012c0e584db0b1616740e780812792133c069829b1ffa087401487631fb60e7c1ca8f3505c622ca040c0af1e12012c83d863501023e0ca4c91111ff902063ec815f0ec63f6c0578f0902ba541c79a808101fa3e647fe5507815e3c24a8380f31ff9541e0368ed30ec6096c7ed507b815e3c2402584db0b3a072c2c581d1099e034c14d8ffd293241ec7c154998ec63f6c037944784b63b4a83dc0af1e12074402581cb09b6162c2ce84cf01a60a6c7fe87d902be1d8c7ed81cd02ba3e6479a80f1091e268a7ccc39f072a035415c808105c6022c69247d980e63b4c3b18fdb015e3c2426d8f990536096c7fe415f8fb241ec039815f207941ee0578f09009608740e781d1279200a4209901f08b640f23b1c0af1e12136c3b180711f320a6c7fe953f1da53e66025859d0396162c0e880d3042a133a3b1c1d1039e08740578f09009600a40e6890f03962364304946f047251640fe8361135902be05480af1e6a1d8c7cc8fda8ec71d8caa28ed29f3301dc49e8a0185a6541a3ecd5571da51d8e0578f35015201b407b893c8213073c0e8954c815f02bc769810900e640f40e6808b1346057e232906a821302bc76984db0b3a162c05484d5039e072c0e8815f203e12bc4ef810882bf02a41cf81cf071a072c0e888db279223544ef82b3015a24fa084c9e3176200a402181d51ec502be06a84db0152020c08480af01bf3ecc06ec26520d502be054809b2a9e037c01684db0b3a162c26a85930b32556c3b1907b1226016481e84670b8a52643ba82b70fb2511c05780dd02be3e0c03d8f9882bf164c2cc815d0a72057c2a78a010e691d8e02c85930b320734aab864f05aa127c76b8f830a9e40f4057880f0a721f7c62e8a010eaa1d040af808681bf01643eb80df20f6555c32782d5093e3b5c7c1903d101e02ba06fc7d70ec6016406f82b71dae40f42338774aab7102480f858b0b32014c31a86652ab308e419e8526aaaf11f482e555583960734aa98b9b167a08045315553aaa630ec0fd8ae0aaa7081c0fe8a7eaa9f3f6caa2c25f20d554f600680eeaa6307fc61c552b976207f4626550783a2073403b80eeaa030964000547f8b6a0eec381502f9ff211b47f65023921626a41028a06a0230734817902327c60b0480853e39e6211c47905023a0de11c4811502f9fae11c47e35011980e345c1028d3c95df072c0e68aee923f073c0e581d1039a268c0458091012a247c0148aef91aa2bbc7dbc89503f62402577c20715dd247e0e6891f135a081ca834ed780fe4f4a512c79d0f8125862c98599122701fc76b48d39f6e0994837474f8e9e3f041338fd68e9f096c12f8ff8825f024c3a78eab00ee3adc75d825d1d9d002e005812e8e9f03540824093927a1d3c274850b0125231e35a89da9187268c44fc8c3113e117c23a90349187402c80d8469202d227e46990388a1718c402384892a89024e04988c30e9e231c022889f0126142c3a781cd0122268a285c50b04c611d47d348eb8a6a2892463c89f012607440e7802904ba1824209946f09d21d3c49e839f071a03e44b088eb09ea02541558239118e258c2c58599067a148c80881cd03aa3c049f1850f03fe244a808d53d1e89258e77b81d5067a3d3a4b0c25d28de073404b89a312c608e4808845f12c23f1a808c9611f95258e131850b08be3e824b0c36328b123ae30b860909e21a2a44fc74f11d6236c44f48eb8126230e10e821f2a4d227e78284e90e9e024c49e839f039e0e340e581d1113e03e47988961118e0aac7d6896304fa3d7c46180430051) (q (ReplayFast.packedGroup 6 0x99ca9c412f80ae04bc75d8ecf01ba3fa2098c65d073616643a7864f093e017413382611f5a18cc06e8093003a115c9fe405da05e3dbc7f68ff900ba099431f8f97088a18cc06e87df01263bcc3aa800d005a021caa381a71e91037e1b2836f0335037602580de80b354b47e095351f2d00c602980dc8057020402b8031044a18cc06e829d009e012c0158053046a0c9402c81312a663b3c7658ead1db6189423a91150f9e2134a5486cb1dbd04c60ba81c31ebe3c14839901b036a143c31681310ed1070e12f8ff11dde3d147f08fc728b606d42744175a0ae097c7e94059810200c4319829d046a0c9406e8053009e14a4015800d0096089417780570b260e542cc87eb1402214c38e854902ea07a402c8f311e5e3c5479d8f211fe2070ca2d41e99efe3dcc79f8f7b1f1a3e2431287690a1e1b2ca494167909a1b6202cc05902ce415c80b8f5b20ca3fc40d393f72761059e0b3853720ee40ac7b486250ed2070e41c949c82cf070c0e581cd02ce086410d894711ba245451a83b703d21bbca6e416782ce3da41258f1282cf016429481cd0b8a3d7c7b28f4f1dc63fc431e945b0a1a2124204809b0fa6319c0b387408b8b092c7828f0f1dee3fc4a2d86cb0e7d092e0d780590136441480d90271fe2526c3a9808682eb164c2cc8549005654cc7658ead1d4e3ac47558edf0812527428781130136018429b876b14421cc2018c05702ea00c47678a011d56092c76587eb1d623b7c29b85930b32152410f81cf03a207340f381ad150624640e0802906d601449d794951d7e268a125c05702ea00c45008eab0fd601fc125403180ae05d43f586430fb2415c3a6807f207211ac03b88851f5a00c40d785c50ec6234a3a6c05702ea1fac32187d91f5a00c482b81af00b6164c2cc90770a92213c3a6808708b211ac40f9038909f4fa439b939520711fae0e785930b32073403d88aa8fb309947d3805702ea229c4278f41036a12043ec800d009a214c77488d30fd625847d047d980b609947d3805702ea229c4278f41036a00bc20884810b3a164c2c585990fb23e8c31f94c70131213e31884111f4e120410f859d039e164c2c5859903a201443ec80291f4601ec31f8f6b035e14d404c87db276e213c4ea843f098e124a453c2651f4e12040ba85930b32244c0e6955089d3143c098417589d205d4767488b8092041a39fc73f2951221679882651e311d8e32782d528b9190e7bf82651ed5092e02b8eb11d86164c2cc81cd1dbe153c12544e989d23f5c12b8fac89d3097c1328f9082eb3adc12c8eb2821301b40ba40df8c660aa411b40af815e07f410288e4815f23440ff89b680af164c2cc81cd00ae06f432180af043e236c2a48095103e230a057c643015e104c0848057114e13a43b180df039a025408189a308de11d4824476380ae06fc2c585990c62149c2a644e989d23e9a06fc0df1f8d02be32180af02eb03c407b8092815f015c04a8057037a164c2cc85470c86073c0e881cd02ea268c44f850b279200243b184e908c602ba321c08900ad05d60e68fd71f963f4c23489a280af015c0ba864300e201bc7b68f6f04ba3dfa321c17500ae024c020946f0c86229c24f8f6b1ede098c7bf46438552222a0bac057039e073404681751ed601bc0cc819701fa14bc1a08fbb1dd23eb408180010c861974442864d1f4e11ec4d184850d423e7438594631f4922162c985990a89190e2c9806f039a073c0cb835d0b1617d4000839f072a0da457780f711b60bb4808891e82eb05d402b807100de3db412c8f7e82eb015c2c9859902ea151402b81750c8622141ae80fd011a073427488eb127a025c4d18103008e02bc23780de927b096478284e90b3a072c2c9858b039a121c24284d10bea02bc06f84af0bda2edc62981fb15fd23ae1a0852f1dde3f5c7f280370c7a23ac22c84851f8e21247f048eb839a268c081847b1f9d22162c985990a91190e0e785930b3207340cb8f7f04b23db4a4a854e82eb03f40e781cd03323dfc77282591eda50347c38f8d0c864e5410f88db1ee607347bb845f134623ac0ba93d71e2e0adc44248eb812251ba046c04501b9015e02b800d0082024c04681030b26162c2fa408d801a01040498043008e16742c581cd0122268c08180f709a223ac49e8f57034a072c0e68efd011a3caa49ec1cd27c6079c54284dd14f923ae0d681a51eb5015e02b84052aa913a682b82591fa502be7e782592091015e05788eb015e015c27480f1114e05740e785930b32074410f80290826153c004896304c624f24b1c59302ba16642a781cd1e3a3fb41259004927b164c0ae85990a9e073481c8f31049641da475c071114d22ce29c8d3a914f549c4e88ff8815f015c31980dd015e08da0d4c58b0b32149c33240af85524fe404940578a1603fc0818093011601c403980af0c6608e419e8056815f0734a9389a31ff23f0406f845f0ec5015e07f8103012601cc038808b01f2142c2c585990c6608e42958056811b0754aa54057872a0e7c171809300ae05740e585930b32151c0578217011a3d6c7fa8f2f1e020ae40ea81a514ad0236192808d1e4e402c7a98ef901364412046c1cd011a3d3c22e89a2811b14d40e581a9011a258c5334763a07209647d040df9f3a096480d40dd853a38e2057c5990b1614942c9815d0a8e3f4c7e58fc71e8a) (ReplayFast.packedGroup 6 0x4d5e065813f03b51c660de81f486970f743708719282a0d2a913c3b30b5e489a066c5c7027e033299ac8230fa54cae1d788dd25234d4c9f55281a6960b1a934c26b20c9494e7c48806a48305ac82e523d90c2201a710c5e31c41483612c90eea3a30f7438c51658f520cb2848c12521210cc61d48330a2b7013c15540cd819a07728abc3af0e053b9e86790d108d2432a74ec50302420e742cf4e6384d60ec41c24705876a1c12730ccc72a32055a194d387070a0ca41424ced99da398c67786731d3933b6676866f1dcd33b67308ceca037406c585515587920e928a5c6330d0d01562198054a22b0f6491e51118d9a140c191510b86220cba282c50508ad441630986190d4142ee36985ad024e49ba38cc5d50e3142460938bcca11f0ed44db508d9d0234f434c8e7ca0ff059482e507b87a20f5c6e950778cce0ffa839c3f10e393eee1f78fbaa0d7149c27ec4ff09fa0c8a16ec3a5049b0b74126506587b21a642ea924aa0bb0f7437094170fa5415e15582cb8c660b2a826c31d07490b2e0228238858f0b2c1be82c6a09316d409494408db713eca1c44d980a6136236bc58f268d17ee36d85fb0dad40f61d5828495df1a745775039831e0d42817c3ab051140ae0068152a04f0f149dc501f89764834a5c4e618cee398205ec275017a493a80dc16502c231c280bc4272731404603d82e6a017088410f82e48d871d1c36150058bc21c72145d42f05153ff631986888e331b8438c42778df209da7fac4fb0b7e109c2914ff18c1a1a227f6c18f031200a27f4cfe500f60b8a75dc6f71d753f9617482e31fc3193ca2c4fdb8b7e4f1a126c0a304990d1694083450f653b6e281859e9017229c1e181cb0b8e212c40586911db624f27e7c5c31f9d3f5e2ea8e749fa750bc3824fcf829e4d127e5d165050645127e3c04302a512f63dd84bc858b0f843d082c485930f8434c82c89f830fa49a34fbb8bc6064c0fc4fb387be0f8463e4faf8b920ffa7d6cfad24564eec8684fad9f5a097c132920e9f3301b403882e285530aa40f1433587820cd47cc4fada15a096485d4fa78c9e1a8a7d1c01727953e860c0854a9f3b117c8714f99852a0e927c8c1f500ea4d1a7c6c3c10296032c0ed4f8990c23e1e99f87d29f070e641554f7f90e61f4a7bdc06f03390d3e3d8834e9eef0ba4171864f1ee701c4a2c4f6da58e4b0c35692c49dbf0fd476f4f698baa23aa7b2c55326b52bde2e18af69ec716c425887029ebf1ccc9ab4f5b801a4f2a7abc2af291a4f2a161c2c307020d2279acf351ba13d4e1d787009e9f0eb41d58b5a9e8b1a7c9ec4edf8d3e1a7476f4f3f8cce0a2203bc3f70bca01da79dc39305653cd611f8d569e6301342924f2fa92a152a795c1850896152a793c5850b2a135a790c2231dc53c762c193348af71be413983a4858b15ec16241f782fa07da78cc67104d60a1278bc17727793c5627d94369e27073c18c93549e1f08fc93e4f098d961cfa782c5e50f1d3c0e2e5859e9e0304e40a580289dfb0f4c1ea8c0c9c43545c0fa407784a601dc7104ef98c0651e277bc07b27ad3bce09a80289ddf07d49af819c9dd32b546e38163185d1cfe39f88d2947728e451d861c9dcf19c46674ee58b6216d45db4ee3863200a276fc3c126aa4d9c18d861c93a316fc21389d10a453b6e09c80289da7013424a4ecb87aa0f446174ebf87a60f446874ebb86360e9275bc3a526ce09cc30e4eb3aa024a42758c3c1066a3eba756c04d087d3aae00f819c9d4f1254a69848a9c7301c49e54d77866a0e92662c5e507ee1c7257fc5ad0ce21c0a57bc14f03c52bbe34f861c8fb3170c3ec4a358f3a53e2510c3f305d928060259110914f0f0c45349d18b2a133a4dbc66f1aed258e213852892c31eec3cf49478f3a0a2249ec3c3266d247e1f08af692331ed4a40465d890219720d3c477034d245607d8ee68ae3072ca8d44a38ae2128a484c47528e51a46007869091d70f849fd47638b9e1d8a317c63b0c5d057e02f815e91cb0ed4484475f89f653d2034c0690ebd1bc601d91148a63046c298465b8de2196a3e9c3dd0fa523762d6948691b711dca2d48d38076452a2a1c64d0a8523460dd8cc4918701bc8aa48b3877252ea455c3c723a1229e2e19268901f01a4407488587d2216a405c1cb1015213e1df81de842b014c10a481f80fe207a36fc0530dbd20e61f4950a8fd70a7c19d82aa8fb34cdc0f0809d27391f4e2ea92408f6b03149d64769818e53f2389cf031e02167a2bdd33f0e2e1c4c2bd83430f65002e04d803500151d8e2a8935a8ea70f5c34c82fb108d1d3e9a389a28e9b0b94174809d26551d062e381e086a30fdc929434f86a20dec1a7437986f20ddc3da465d8c4a2104a2d462f8c4252d201ec03d0c5e10920dcc06f022a06e40ce46438c861974133825f22ad19768b1825b22b5190e846908f04ba42420bac1cf03a205d22e2c65d0a9f193435044e9801a4eca263c5e70e5d0e6e03a80ee872b07f46f4424b81921a1a112c2bd1a7d07a6105820514a5070e0ff8a5c834f06d49e04175843a012c01441318c4a108a097c48300bb131c14f402b810200ac097874f02ea0374049807f025e05d406e80930e9e01dc03d839f0b260e542cc805d04ce40e47bf8f3102620ba4837854f20ee0af4459405d825e1d3c0ba80dd012601ec02e4175aa86))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc04b85890b2e18d426c93d10a9921367f9847b1fed20ee0228073012e0e841c78397043a407410a863509b255cc2a6829f0f6a5514326814901923f648388f611e0e20ec7fd82e505620aec285904b0d6e07545b8483b82061d723e5c21d0c6a55143d6cfd904b63fea3aec59b0b1200c441e84d482cf059c088901d08b217fe3c3829f09b2165c19e94aa82cf044422c847f090217fc32a825f02ce4e9c7e441678882087410a863509b255cc14f878704f65514192864d09421424ac18fe71fbe51c47f1883b0d96059a33dc6590d5a19ea2ffc1110882561c80c412f9da204bc3118edc825f3b44ac5812f0bfe044476084590f0e142426c83250eba20ec42686d91db904be10e81111d8218d4aa28eb9042e55cc3268ed91dc218e422c8ed12b123b1c097875d1daa1eb432c87cb0d963b723aed5730c9a3b6414f84a1042a09ec31a8ed107420e3c097806705623b54ac094708223044423c875d08ea11c4766821d2a8a411c08195979fee09747ea475d822211d423c84590eba01cc766559588260e842cd838f043a03fc04b8103014e0ac401481350465044622c95951da201cc3ae95951da21164039804508260874aa282391fb2002c825806388de4162005c217064a025c0d184090742166c07c80ff1e663c1c05380630052300c0888f610016143c82c559588ee4162ac9c6f92b231bd42a755458df21bdc20995448cdb19b40028824ab1f1afc3599000a273013c89c558d88be234aac5cec72b1311ec766545f8c4a11e4a2f55878c42188c8409053025e410a355c6f90dea1aaaa9bc6250c423ff4810402d805a1884a9b5585896a108aac1cfd11f923f340978fdc9ffb1be43798ffcab031be437986ad1daa3ff614e8ffcaaff41642368ecc906b20d480c8471208d20d623a847b2025070e0e188352afb55f410081fb174155f66208207168555eeabd846508e2403aabdd03108be404aabcd57908be11a480c5579a06e11d480755779fa201ac81846ab8c9a1aaaabad0010d663fcaab9c6f90dee087420886350c3918a6314850d095a107aab8c6250c4640a2ab7c0652979445e13f9116aadb0efc0ed556b8a6619243735569867a50d2445c04311153b7e37a8edeaacf07d44d155658bbe0fa40fa452d80de010c296556384fe336aab0c0c709a55006089800a907b0a6c10a464b8c965002408c4b5007220f4408555f877e4e52aaec5950b0e148aaadcce30cee394aaabc5bf0a45537e28694dea0570064815555581920c2c0714e2187d23882aa8c5b7268952b6a8f86870df252b283fc31120fd553e18083fca947089c00047b98dde09ac3dc88ea9faf237436994a2866b08cc11a800d0c065162154c1cb066a16241544915a29a2452348c1cb0d213c5e2e88fd69dcb04dc78b45058b4e3b92190c3210a09150e03e8542a9ef0e7c0158667071a0ac2a67c2f9299d1d36805874ca9a70ebca7b524b87ba492a9bcc3c726f10ad603a82b4a8c70f74682545b84c6095494750bfa17e534a09ec42d027a149a8bdc3d707a60f446894905840624128b0d0db08e243d28acd45b22b245ec15d9160a8b7518ca2d9276a96b08344435447840a511aa54c1870a9502be2f380ae917f52a4a5a42db802e0034069424f843e093a09ac13505b502be0578905041622faaa6c5d10ba6173c63b554b87f20e92aa3c5511bb55516328861c9a97352c2a88d509aef13346bb554384ca095c94742a987820cf41545541aa46549e86d952721e910ee301843aaa7f16542c38526aa530874a9455399f5a0ce47fd8ebd2a6b097c7e24af787862bdaa48c4ff292154ce23c92e2aa633c0499b5523aa464bac2309302aa530884156552788be4392a91c46d08f24b6aa90c5a50b463792a8dc6330d1d541e333802a85b7140c16d5501a9722dca9eac3c51f5d380e2d385a31c050d4e1ee93d506a553d6a7a8ae30aae37f2a7ac55d0aa22b9258cd4f51632155c74554f58aba154458f54e58b5216942d18bb293cf16942d189e6a9bb0f141ff54d3a45249dc12b90cea17f534c85f82552161534e130825b242d531e0618028a9230c64a4851538c66454a16dc31905b552ee10a8522827b04f40144eb787823adaa5ac90103fe2332a54c205041622f2a4ec04102153bce0248ef2a9374bec989846d21d95266a4c953117315266102820b167549b617b8fac83d30f0493641c383d2070c0f48a7904122cda0f4c20d03d1070e10181c29d5b18c41684d778c623ab2601c0431de6025a5f4cbe918050ce619c8d76a9270cf40e0548da91a524c12c8265217d524e858825f242d523692c90f504ae4a4aa43c39907160cfaa40c1810a8d51e62d385a51bd951ce1e181cb1dc74d9c77183a4a8df01cc0865463857a0ae494b545b85824b1a3a0c0c70e81511e10188949807300c1788beea883447c1419228a82b169c2d285a31ca92fa617b82fd17d150362e7853a9d57005c75553fb8b8622aa9fcc019001a05623ccd4bf0f3223aa9fbc3d30bb20c041d4882311d54f8e1eb83d518f94f4e3398bac8d871b0c43b53c98562013c9b453c785fe1a64a7253c18ce25372997c7a10f5e4cba71bc699076e38da9ddc8eb26da26da9d8d36d0e054ebe1888e62a733089c6b6501ba86a46540ed4ee9a0363ba23afc5c30ebd4e562e181e0a6b71b7c11d8633099d) (ReplayFast.packedGroup 6 0x3c475c473784be09740788ebc8e273bd412e8ef08c5b18b483881b50c5a00b408886f120fa12b435c8e488c5b00b408881b50882023431686f120da1acc2458e248de31be4379914a8cdb0c947844669805a0444220808d0916386a316c4ad0d5e39220dad01d005a404c088808d0c7e06d4792956f0fba20cc3168feb0c9216cc81046498df21bcc319829d0d1d18b604686bf2ae2195a0dac63f005a404c04681b51fd61afcab8902d0cae20ac9f484430a6640620dac63f005a110404686f501ee3b04247805f04be52f47e487dd05c20b4c41990251a4a38a434c95370cad069e82f80dd0e2505561c78589067a06fc0aa80fd03c1026601c9584805b00b480e80991da2192483a88db0f924fa439b9078805b0264324808d005a3b0412f82671f923fac5268ffd204a4084317882b27d21cdc816402d8c92026422084910c7e189404686f70b12165c291802d0cce18cc7fe8c37034e3b7436e8eaf0a1a097446989cf1d724e2c39d882d29963b620d3c6f30dea099c7a581a7036a0dc42638908805b19242cb85890a46026422084910c7e102c046802d0c5a3b7413390028c5b057c379850d139a38c43168ebd0d76192e3368ee08c5b1894133865d11b619a43e487330d96401a0afced504ce3ffa016c6490c7e026401690811daa236c0af87c8805b19242cb85890a4602642208491005a18b45198edc8c5b02342cd85890de6143471885670ce219bc6618f391c3900b632485970b12148c2208491011a29340168ed91dba56042b3c50d1c5d00b60468567210e18bc416882b27164fa401687751e2203cc79e45678c7e19743568a4d1e3502663248099203a41d4316808d1f1e3d8437887c90f9e4fa49db864b1f0214d42b3464b808a02341d0838f0b220e5c2c4806f1f4e06f47ec809701f203fc081864b09ea4d1c0f095830a5e066c1b081c28133192404683a1072e18fcab88e2b20521f5c04c8f8b1f4e3f8c081825d20051f5e04687d727161bc47b38f8f986e0cf4319812f232938ae7c786490b2e162429190671c5614342888f751ea206f489c4e2b9f1e164422086490b2e15142c48523011a3f9c2998e2a9fcf3f9c12e8103200d41a62998fe6a0cf19242cb863f0b12148c04680990fb61fb4834850d20cd41a68168fc90d960d1cab54f8f8c9218fc2cb85890a4602347c780990fb61fb4833850d0a2240b47a886cb2ad60d047b98603186d419e29a85910882165c2a2808d1c553e3e2c884410c92165c2c485230a8a02341d083971f4e3e3c7ba85330a1a38ae7158103008a1bcc37a84f501fe1cbc1b695829f4f01c41ae80f902063f9471c46498c9241a27bec011001a0d740ce46d5811a195a336c6250d96195c416938b2812517c212841f0daa19b476a4f5f8b220e5cab3480fa8a2203a0afd3e902bd192682c8f5f0c9202342c883970e9e03e42c88397011a1d3c8318ecd05c2097c7ea4f5f8c92110404686f52032418c248804520ce1b2c4378c3704723d74192873e9e730a6c26b4a4d8df21bd443fc2d51f4d1b7676a8ffd1d79192682c869308821b7432986030c9202342c8859720321514312887f20be1ab432b882d10564e2c9f4880f1efa01ec1ae93cd1eba234c833487f8c4a023437c859b0b221624379859710fd28ce12f8fe28dbb1924220840b011a16442cb90592032151431286dd0c66417c83386ad0cb21b2c32b882d105620949f48217101e3f5424f8f7c8dbb189404686f90b361bdc2c885890de61bd42cb821d0c3a1b7482f887f81ba3ff434387131fee128401c86b51082108a36ec6ad0cb221fc5268a330dba3d7a78dc08d204a418c84480330e6e1f5c9c593ef210d089671486991c49059e07c874e825f0e841c781668223166c2c484d101ba133a046c12f011a0444768903b08d655fa097c111011a04bc76284691d9904be2368481206d0236088812f09b20234abc903a82cf03fc08182b0811b04bc26c808d00e2059c11295872039089622f845d20b1059e088812f09b2040c0b3412f822211649e88225025e1d7414f4167aaf6059a112c111011a4f441cb83a100da01c417186f50d4e08948188f291f9a3fbc78d9040844b56241124f1b8d6e0ae469f4225872e0e841718ffb0dea1a9c79c8fd11e363f7c35b82249e731bd4353958b1e5a3ce435b82bb1a7d562e37a86a720e20ae469f86b72095562623294719fe609747e853d1811a01c408883a1071e03fc08193d128e2117cac382150a160ac2ac3cfc904ba3faaa38c08d00da01c403780ff02063e047ec8f3303ce51c415c8ffaa8e30e5c1d082e3072e16440fc8589071e07845988f0703aa0cf47b053d19f9a3fbc12e903a811b044404684112af2416481d845d2039059e80e845b209502361d0859b011a059c601c0ff01f2029a046c04508b2025c1ce8597043a00a4046816701fe560c60181bd0241059e22c8045012e04442c48597025e13649e88786811b044422c859b0b12023408180fd09aa0a7c097c12f02ce40dc22d904682cf11bc22e9030825f403c80984632031044622c859b0b1204440b3812f107651c4046810301fa135414f8834a8e311640b3812f008a01cc04b84130742166c10e947101fe03e405380292b0604d492b558387420e3c11982390c660ac2a38c4590222059c097883b106a11640b3812f008a)) (q (ReplayFast.packedGroup 6 0x26600284db0222087404c90210c661924aa29586813318ec00286b3011a189432b882d27163e9404c859b0b2216242cb81a68133023431d80050d66189432b882f0fa217da01dc00b0826001426d8111011a1be41d086f7072e16242cb821d20da407476880dd0c66192478395450c3a3fec2578fd90c9a41c417282bb1a46112404a90591a5e2aa42a985231a59002e00284db022216242cb81b500164074256907520b2148c286905909b616442c485f50131002e0059029000a1ae4310808d0b12165c80c852300763f24320865710624edc12e8feb000a02340aa8f510bda14440d9856a8077406481480050d7218840469495068252cc7ba902d0c7a1b2c29b885e8017002c0398651272e16442cb94b30a91002e00284ad0d72136c088808d0b12165c01d829b00163f8a14dc64104ba400c7fb812f825e18a212dcfdf04ba400201dc005095a1ae431084db022200ec098cfe30b12165c005c52300163f5201dc641000a023401d884127cd00ee046803b00722104046841f0a12096c286813084b705547ae41b5800a02347688ec11dba06d42d9882d271618a476641b59da218f4770416785da5492098c0fd1e2104be9c5882d0b6502662f68e50801714347294005805a00140058099207604bc7684099801600b481d809900164074046907520b2236c28687cf276e1bcc37a84050e5e179c0db856a8133002c7fd825b094e3f62005c02d0132002c80795932049002e04c800502ce06d400581310d7600b476281031fdd04c609881b5825e564c76c413180161884016808d1d8a04c49c5882d0cae18f4822416781320014016808d0106059c82081b5208616242cb90370922148c2b341b5801600b435d8fef149a097c7e6416780660264002800b011a1bcc37a9593210e059c35d9001080a418c39781b70bce537a0b3d0890c7a197483140b384ce54d204cc005016606d40b3863b00161ab4310808d096620b49c584e7094e14ac7608edd0132234c754829b1d5d14ae9c5800b0c42023412f8fc91fc602644698ef11e8e0a6e14d956889cf3af425395348967002c31086d4836b18ec00586ad0c4200b4046900f1fde210404680991df60a6ca1a9043067a234c7aa416780161ab4310802d011a16242cb812f201e3fbc81b862f105a4e2ca0480991df60a6ca1a94bb20860c9428685fb083e19dc671412f811a16441cb8166816700140058667016606d40228073090e03e40979595087608da0dac1b504ce3b02253c5910b2e244a0dac00500161ab433382671dba102431d808d1d9a14343254131805a403c046904311a63e3c7aa40b3805a002c0468621201e204477d826701fe3b12005c02d011a002c807903f0c663ff47f7903b094e3b140228239064a02cc82086b5067a410c0da8f548167129c762915304f6037477d803920763ff47f7808d0de2128409887cd0eb602cc79482e104ba3f32253d03b1ffa057e1338fee80170874209815f203a41b43198ffd2a8a3fec7ec825b1da201140398487001608e20afc6f90dea153c0af8ffd204241f431d8ffd02063b54019808d04be3f743289495093e0d047c290810162417c29b8848884b194424f8f5e82bf087421295450c664e9c243815e884b02342c88397084a3f1412f81670db910960468591072e09741338eb902cf121c0b34005805a087408890312096001482786330c925514a384005805a40c482590530a5609ec80986251d4a023437584e71fa2525403f94b306823de482a86cb0c7a001482888531fe61aec32b882b10a21b9c29b9046800b18f4365862508121964356862f0dc620b4415870f0e1a20dc9c5882510a219ec33c8219000a086c37384a709661bf43db842489cf00b4818904b20a614ac80986250812023410b86410bfa180c31690510cb218bc41684e7104918b68258625011a18b4416938b01323bfc14d825d1fe518b632086f90dea195c35d86a3060e3fca2fed04b0c82085c31284090826023437c86f7043a30dc30e90551eb2193436588d326764142295d04b022202342958eff0c5a413c2fe90528c5b1be4379951a8bfb404c25a85fd202616243798597208e148c2868e548bfb404c3128099271620b425a85890b2e415482385230c7a143432b8671199514ae809808d286a0c94829833d1eb21cfc273c6cb20a906d631288d30e7e4e2c2fe84e6805b02340168111036a18b4825863f0c4a414c336904f0cd214ac77f804b286a08dc19e8f592b1a1f249c593e9105a1c4c7f986bb0cad1c4e04686f501e63cb43ba886f20a114ae0168111036a18b482590530cda19a4827863f011a14ac19e91948a57189404c938b105a12d482985890de6165c7ac852b0a26332c72a86710cad19b604680dd0c6619247f982671d8e011461b958320aa19b47ac46698c5a00b4827904b0cd241443568659088206d482986250c7e102c04690550d9618bc416882509162762334c62d005a413c0da904b0c4a18fc04686691dfe0a6c7f9825d0d763f443279055093e203c7bc46698c5a00b4827827b036a412c312808d0df20e841c786f5015200e425a809905621f3443f875b1fa2097c76380f701663cb2316c62d036a19a425684af005a044437a86f120da3c2c389886f14011c4e38986f907420e5c37a86a10d4e193c171471385c21c4c39b8fc504ce) (q (ReplayFast.packedGroup 6 0x1cb446c89ad040e22920d3c5db0a8905c613182552525026e0d392b080cb00b44e5406187d2450a01ad2b5244a0a0c88e402d805a018418b8015003a12cc22c8097034603fc07c8103005a101c23480610c1210448e6948f255245b489491f12356019404d853503ce044c0ea8757006a05c491d8773046e1d64a6c440780c212cc22c86090826007400a8411080e025c07f810301f244949519169239a523c8f791a70eae48d41b78238880f018418b802c80c30184016846f08ea1174259841302064bf2030c02d08de11d422e841325fa0184016847508ba104c9594061896603fc07c802d08ea117422c841322e6104c895809b00721824203801d002a025c8e6948f23f246c440a8061022607543ab876b248e1cc411c93ad10f90c5e2098411062e4b7423d92d8862f11a423192e4842f0fcca85403b8b064cda016c03b005a001400a801d0c2218242098411113e0c5c10b92eb04ba4a1210bc4b3002a007422c84110a9e14ac07c80ff005a001430486110826227c18b809704720c940d1840708be4a4c8999179042e01ac0de833d24024c948dc85132801153e00a802d000a007430486110822104c44f831700764c0c057c25d251100ee2598413082200ec96d92b12606040c23892fa805b104c0169303082600b4922841125b612cc23892fb0206098c958402d89661044016803b8a56040c961845f254d00b62598015003a1164208852b01f203fc17780970c22153c92c913304aa4a4ca2c93d7037a543c1b382b7005a02bc01d45b384fa44d22a7c45f04c648e2295c52b25c6117c989452b88ca116c97544b38826104425984e7aa4611ac240847725b9129e22e84a6896712cc20884132a4d12ce20984b308ba1102259c4110826435c86d84a788d24372220c47521cd108e1f99346883f16e4a8942a988f23e7214dc0950919096e4f184e1142106d60208ed2834f4b2429c91e482df080c0ff8a6a82cf3e94238884082bf18f423a816e82ab180c306868a827b01c4a474131a1ea42c413190ce82230ee433885a70e05036e1df87d88167138470d409989ba138c724408d811a0264059847b23f2079c8b940b3a3ee079c8b8409988c611948eb408d811a079c8bb917508d245ba046d1fd23ea11a48fd403b834645e404d91d72402018406d87670f1a08440ea81bf237100b603891790076025c021802d070e076a01dd13325864eb4047803b26f208cc92c948f037a46e43ab920080770e2c0df81da805b01c489991792586011402192592372076c3ab838b24020d747f2400b85f24c7a002c00b005a411c00284d9064a55cc31a808d0b12165c61b90530a4e3d6433285110eba3fcc82586230076414435a836f03662c5a01dc64d0c9e40c4abb803b20a900b60028635186e16242cb85270f0e13c4332400b805a002a019c48524ad00c62fa872e801716440028635001615342cb80330a8a00c426d86650eba1be420886f727fa563c73b8099208242242999062813300c400286350016153426d86650eba00cc37c84110dee4ff42c885970a8a563c73b80990942136404680b3056e17e2059ce391a7e0bdc1b08df681333fbc80385331fed00ce26d80050cca1d740189597000a18d426d86650eba00c40198099186e02ca06ec6e1016100ce2c880050c6a002c2a685970a8a136c332875d00621364192808d0065026600284db0cca1d740188511013102ce7a5825d1e8d0266801825d1fc500ce04c80332005026631180331fde3f14803806b00771b2ca2b940b0db100ce35f8e8904ba41a47e64031801600ec00284d90c6a08542c883970b12165c018906d2076416406e8f07186e0aa483a85271ec2144483c85450a6607545e54031800a1064242883a801700ec00280990166002c81d87cb006241b2005c0b3000a026401d800b207e00c40af400b89b60014019821d000a18d4aa2800b0167001404c803b0c6a087476a8ec5006204f204cc44109b60262005c00b09b100ee0028635043a00ec0598111026204f675e8ed12a8a0552098ced10d72136c04684931c49044600282150cce0e841c780b30562136420885890b2e087406480b7053e022c09e86648077020c26d8005007602cc3e5809989260262059c00509b600ce3ae8032807700ec04cc5ff000900ee04184db000a136431a821d0926551401d883d001500ee00285890b36136c33384d500671994016c0050c6a014c2c485972ab1002e04183a107460e5c1339538800b001426d800b010600b40198495274d00ce005803301661eb2019c03b005a002c00284db0222023410e8099203a3f64019862b095a085c21187c920ea069c83881670c8e04c20d3c4130df21bdc37a864d10de18720b3cf331fb20e841cb816720e104c680e862b081204c483886590e661b2c83c413185b21aaa04cc00b0132097c7e44099800a00ec35c800b09b60444256825f026100ee0058083000a136c24a802d0016001426d811100761924836825f274e3f7201dc03b005a002c10e8ffb1ffe097c31995451f8900ee005800509b6044413386f120d9002e005802d805a40ec002802d201e00ec81f808d2086411431e812f206d00ee00284db02221bc2005c00b013200ea0aac25d1d71026604c81550df2564483e41558826001426d81110df21bdc10e86330c92551430e864d04b5) (ReplayFast.packedGroup 6 0xa40f381d5034a023c52946ab802a04f4038821f0742166c1cb839d0b2e011c7d38c03107d099e13282668c73096413340638062099c12c803100c616442cb86391faa040cabf838f206d18e62c8859708d2120431c8103071e3b1231cc1031d71099e0028f9b1f52018c002848102063ad2031c591072e03ec3a740318062099c31c800504be09947c94031806218e413380051d72096475a40318c7200c403182670b220e5c3a7800501ee109231cc03100c616441cb8ffb0c723b4407b874e8c73099c0028fb10c5b095c7ec403180c618b40188ffa8c5b018c018884c8a8f398c3df44259f3609647e2426780c6099c5268ffb0c9e3fcc7fb847b0b22165c212849f1fde3dc42a394c084cf018c13380312aea3fea133c0631c4a00c49d38266806316442c486f30dea00c21c7d4b30de100c6202803084cf3fec7f984651fdd018e2c4859700c6099c023838f13aa18b431c813d0a4d18e6002812f00021aac7d8462d80c6099c0238638871f018c133838f0daa16441cb934705de159c078862d19811b561c789a2825f098c097438f80c6099c1c786d500e601c412a86e2871f018c1c782668dc73f647e684651fa10e3e1c7804705de159c2cd8591072e16241ce8597239a523c04b81210e321b8c26a866d01e2547404688f905e223d2371c5890b2e4e221c7c6d5008e0bbc2b383a1071e16441cb85890b2e4734a4780970e324cdc37586f70df21b8c17186e70a92463237ccfd108f63f5237bc5910b2e1bc62a4881e8dd716242c885f520da09fc016836704aa52547ec46e78dce34fc2cd85910b12165c15c8f368dcf0bbc37346e385de0e841cb914d05ca03c437186e7ab1e1aec82746e38b36162426a862d19a2324c15d907d20a212c478646d5808e00140008fb10c721aae23d8fa88c7316441cb91cd2acd099e002826704c61b52133cfb104ce3ad2316c0050c5a1aac7da462d84fe09f47854567800a0e841c782ab067618b2031c0050c723ec403185670dab0984768456787420bbc1c7800505563ec436a812f84aa3f62031c639203a412c0318639025e00147d882611da209547ec813d1ec240742c4859720b214942878cc305fe416437c85890de6165c344951f0ace41d231cc0050c4e18e436e86bf000a098c12e8f93027a3d0c7de815f1f511b76133800504c63ad236cc00504ba098c7c946d5802a01041ce8597043e04f403891cd02424e4a097c12f203a18e600282631f3d04be2c4859b099e001436a86370c721b6431386d9000a11c41318fb9025e3ea236cc00507420bbc1c782ad1f62412c13f84ad0d7a334231cc0150b12166c267800507420bbc1c782ad0df21bdc31c861d0db23ec4825827f095a24e236cc21f0c8220d47e884ad13891b560028fb504c641b2355c2811dd91a8673d8d3b0d3239da112c2251a4919ee08c935f070e4cda016c02d27862d6c33cc1fd17f10a1e11382868cdb005405c94c68bff005405f8870896700544458029016a05421cad4f50729107e00a86330e7505d600a8175012502ce0089442813302640598e1e882f128426e80b31c49105620a8417225e12b48934417896212d49714415a62a44d425792ec872b37fc703855315cd0c5ea4c8c53072a2eda12dcb5b0ce62f72016c02d03fe08145a7402d965e082c5f7402380462cbc1048a70804707fc1018a54803b0ea4a354015862e282c00e85ff0029007601684b3140a0074016841f143e1f4c1b58990803b107c00e8417082a21e43f4802313ce096c2f7855113fd185e13786168c9303b4a87462b8fea1f92312c26f060e0ba230bc3f324291846271800711d518262f1842282cf18940b3402d862e00b45054015802a26b2016c015114a08344d6401586e20c5c50580150059104e34380e2802b005430b860927064d3c343801506161824062956d186e038a208c5d111d5009e06282aa802b005400ec62b062e00b45054015a7060c5c00e84f7082e18ac00e8413004e0054208849101fe55b41b68156882f170c20884170a450a6e1f087b8849f0bfc7d64065837a152a00ec4130822019414d801d062e282c9c1802d914a082446c40238ba2287a00ec317141619b432486170c121a2c016866d0c22104c20892ff263a4b9c98c845f003a231c95f401d8c12009c00e801500460c2412782371d6500b6336802d126e271c33989da8cdb1044209848a8cd319cc48f462d874218b232ec0c909a119662d684f9024e3f5a325c26104aa098c860464993c613744e5442381da108a323d3b1299918ee0768fe48c5b001415646118c2e184435083171416107e316841f198918be0769250883f18b430b8611083e4942316c62b0e4e18b4a8288988c5b0834482462b805a272c2098411012a124220ac0c726ee1052314c46d21b1188611380088bff081448744b38826105c25942dd86460b7220ac6170c12105420885c7018e135c45586888bfb0f2c0f145fba19a432425690d28bf30fdca8545f78b8e53ba2a7c9b70cde21a43f384ba8a570c0c289c3b526c22372259c5e3290112362e89488883f03b43524007800e17ba18bc7290e4a0c5a203c30526fd0c5e5088317005a13d44e5431794320c5c2038b970ec2278c50f890f12860f8c1dc94b910da1cb43e2946b1359101e30b8609083e0344344431788261044032848d012a)))) (q (q (ReplayFast.packedGroup 6 0xcc61888330921310dc8ea49059372257434c89c091e32314473869911e123ee2dd940e91f31864305934f01a21a1a361c6c3299923b646a820711421fbe1fd836f0fdd20d6103883491c7541ca9448d989e6210245fc5df03e922e62ef947c916b0f04159488da86216dc91f483d9192082c4bd482f90fa20bc440482b862242ea3bfc5a71ea51b6610f822107e622e22fec5d10e2d1676377826b0d320b121f5c5c90bf90f961f2892b12ba0c044b443e587ca24cc17d894e87cb0bcc17a89b880b30db402c83e707ca0fac1f4872b0b3a1b644a98a4f1306248c4cd896b0ba20ec40e383110536291a36cc72b00b20f9c1f583e90c32184c30594110d121b6447a8921124e23e417a883c8db301642ce85a70e560f9c1f585d30db22554496892b129e0ed4475887310c61c0c4db8939270607fc41d46d98c32182c39586890c260164a08859d07ce0fac36c898512b220aca7f897e8db3071c02c83e707ca0fac1e786d907721bb44cf8a4b12da0c44088870d84d64fb236cc6190c161a24309805928220f9c1f286d9133222fca7f895a8db3174c0e3805907ce257c18883b9053628322cec72b109201641f383e507d60fa430c86130c16186c4a58a43123626544b2897b147a071c2ec8311076a0a6c51d44258efe48da02cc059025f087c10e812f084a3fea097c21f043a1b640978fb0899f231c4a9894f0cde24e221ec4f5286101663958403111a016445a86670c16004c110801b044600841d285990b16072c2ce809301a603fc267836d11a61c3404a94ab08791c3610e81cb11a6006c0e6802506d2065c38688d904fe3d040d28f6a91b33d240d28f6e911b08841118403074a072c39683711119234e0098025037e0542463c8c7148e19cc4f948c78cee19c44f748bf933619c44cc4059843e0884111821d080601641d248b981da0b8a45ac02b08064d9a446c8c11296082444648a5a28e485a44fc6190c1619543448899843e0874931929904aa4b2a445d27504b24af2443ca3d0ce2252a442c22104460ef4a949507074921fe45f953b11c521f643e820d0412233243ec8e3040e26ca438c1b3036e425484f8259212d21364268871035606c48c24871909a42740d290a6909b06cc0db81ad2125212639687ef8fde21344d4820110912146434886d0f3a1f14817837d07f9212639487251092260c47d8b97075e1d84496885112fd212639283a9141a212450a485fa6724faa424cb97127e2124428c4db060213cc4ef8a1b1216056c910869912bd21363f788d5040e26a23f7c7ef114121263b0890a908316e4999483f8c32182c06883c70d0e54a241ec6990ce24b4241dc8ed0ce223023f7c7ef0e5a26a23f7c7ef0e5228523f7c7ef1216283491092f90e4a45ec2ef81cd075e18640108303107616dca1884f309ea1154018859f09f60ff43de87bf267e218c4db898b13ee1f4c4f4483ba4424be48bd83af07fa1efc43189fb11ba25d23f7c1fd07aa20f43f783af07fa1efc43189b712ea144c41d47ef875e0ff43df886312fe239c2898b9714521da43f7483d8606239c17e8b97129d20ee46a89fb0ed2277a3f7c94f297227ba354c7ef0d52491241bc5e1289d20d60fe8886905f082c457482d83961bcc1e593669057260c338897e8e1b22d433888b88d0b1784342870d27b11b9e58684e115f10ba617486e705c5209623d84632615207e25390d6901f005c006880e8afb12e42be8516902b0fcc07681f090230bcc9f5480f8bbe07dc07481f29017275c3c947e581ca00523e8c3bf0b7a462c3e893368fb34d1c7c886f08faf140c0c585488fa355943d68884883f09bc20f47cd84de1894183841f85c64d9420f82aa8f97149c4e985228f93177c42d801503e91ee6a59848a854f0d7471c4295852a0a9c1d247b78bba1a9a272c46509ca4fd4a5e47ad813a012400a478da68e1dd61c381e08ee708548a984d28ed716ec2ef83cb266e462ca8c885b03ea027400a476780f211423aec6f507ee4d7a3adc4f90b9e14f2121c5db04851d660bc81830cd91d5e6bb83fe8e9f197c0508454802b00548a840db802a036a3a6c0151c411cfe00a95308e77005475b4737802a3c82399c0151dc51cc600a94728e3300547794713802a3c02387c0151fd907de00a81f68e1b005457746f9802a202a37bc0151dbd1bc600a87d88dd700543a646e7802a1cea371c0152a2d1b7600a939a8dab00549ce46ab802a4e4a31dc01512310ad600a82b48c73005492a462d802a501230ec0150c3900a600a8028873b4ecc3068454871f07840e1426789f209862d68fd680e3011c21c406380c601c464c866f193d01c633b86711af9018e6bf8ca10ce6364a018c03100c601c47688261020601c476880f91ff640ec0388ed1000a3ec42c883970e9e416422e901d0d5604ba130c03100c601c4768810300c600147d88ffb274e04ba038c0051f621bcc37a80711ff6101439790590bce41e40db805f207618b42c88597071d017e02f846b220501c600282611f61018e03186d900c600c436e82ef0b220e5c35580710dee55e4ab3407180e20e841cb863a80c700c41d0839700c618e47e282671d7a01c41ce863b86ba06f48e6952f0c7638e21cec5890b2e164407f859b027a4ed47a5839d024200547b8807101fe3bd410f83a10b3603e46018f1f290a) (q (ReplayFast.packedGroup 6 0x12ce00984b2899f004c33640158026005206dc01301b50f96009874c878b004c39f42b580261c62125c0130e25088e009870e83ef004c0fb422180261be210fc0130de1087600986e283df004c36e412f80261b52084c0130d550166009863a80af004c15a4029802618e2012c0130c3900860098028803716e42fa858f0ed2031c53d88d88027004c01283651091004e02b87ef025e20ec35486190c2620bc4438013105a242c4404013804a20ec35480130442006c010882f110e0fbc39840578fde20ec35486d8804b1fbc354883b025e0dcc309860b043e088430d8223043a01647d68025267a0f0402b824b07ca1cea012c93f0fde1a8c13d802502120f1466283e500361aa4009821d043e1fbc02c8fad012e20ec30c860b0d121cbc0f785df09ea17d42dc84ce878b1aa441d827b004a0424351871b07f21c9444341ef8fde087c10e8899245a096493d41098fde1aa441d812f06e6004c110801b00421cc441a86a910761fbc351812f06e607346629367078a509439740258d52004c00d821d1076087c3f780591f5a04bc1b9822100420424012873126ce20d441783c5117223b434740258d5220ec10e87ef043e004c02c8fad01f21a8c38d8373004a088c1c383e5067e221466281ef0e5e50c43b08152910b006c01080ee8e37087c3f782e70e36402a02cc88500b11c6e1f9838710761aa43f783e5110e20d43f786190c16088410e80270e821a1c267918b01e22352351c6a3220a1aa441d83730fde232446246a380361aa400987ef107604bc1b986190c26088401086a30e4a1c6c398882e910b20ec44246a986de20ec3548059110b246c17f89b890771fbc09788848d531aa44b7883b0fde087c10e8fad119a06f4450832b06d6483c8e39233068e2622450c7ef043e0874918927f04b24b3a442c7ef0802221241dc7ef043e08740df8fac8d531fbc10f821d1f5a06f435488491075227e0ed81dd070e21fe2c181f490771fbc1fd872f28aa21fc04a88f51076268c44f88e68d5306fc66387ef119606f41fd86130036087439483e510fe542c04a93b311a6237c45086a892370bf402c46d98db2221a466c7ef043e08748c3919704b24682464c0130442006c01086f507ea1cc2347c7ef0c32182c00980210d1e034c46689331192448a457c3e12699221e4578886920313c4087482d8fde0f9441648d5843e0874463d21b118e4a6412b90fa918f099412c90c2915f231c457891a919326f433b89a4915f221ca238201115d23061e187408fdf10143f789a89143232411388c08fdf22843f788d50c32184c480887f0c5e242e3528cc49203235447a902311f318bc18648a191420834503872511ab441446a89a9120223d4450820111f124064d488d511da20ba46ac9a91202235410587ef140d24063f78a0711ea441410288f99216240418648f591f223d2480c21f044203b451042c984d60b2247ac221043a03144bd48e78c32184c305861b1242081451d48c7a88e52d2443c901288e26ca440c8490e5d20ee443883b12a6253c47a88810cde07fc49989392706230241dc887118e20ec490820503fe26e49c188e6907719c4491898b03fe26f49c1883a910f221c51c498b947a081449148cd9266233405689a49103220447a4985877252e433b92a0930719c49a1497f8b4e377446e497b878e0aca4bac5c30daa4d124b6d4950a8925ae1168736807700ec0fa49698e3e1a324b2c31d29d5257e021852d005204642a4495d8c2a1a2a4adc677203d25661e58fae8eeb07cc0f885830ee92556008800d0339252e022946886ab0d741aa812092872d1c46e8b3e923f073c35594f68f9b0fb413782e3048e1bcc1e487cd0d56073c82647cd87921bcc1f6826f29ee4f3c3e6491587c2247a3aec7b526f11d6e2a8875a852b001414a44178bca1d7204cc4170131129e23584a6855311c415448f185ea23c23ebc5e30fad1dae416876a8e9f01e448a44c5898a1d3a49bc487285924b60028f9a92570f7c997432987620ca2493cf911ddd0b1637782c4923f0bd471b4919876249a2489c5d524951cfe1e1873e921f0f649e34905800a3ac2478c3b91e310ce6002833891c70c7c22b47e5a8a61f94928483f89fe149202cc2ef00b2232c41f48c58db220d241fc8f100b20bbc12582ef107e0ef41e088c5107e1b64424887e918b23144ae820b11da2592465c3c911c6232a478c8f100b1232e1108223119523c647882f7135123c61de82ef0e56092a465c3e5117b1bcc8aa489587ea0e92013c3c7004d0166177805912660c0c4a74881840a252a125c6190c16088410e82ab049654a243ec4f5281d20f61889240906b20f441a887c87cb0e1c30c860b07ca17249a787410d160ffa1f2c71f07ca2204395821f043a3eb44d481bd0c32184c10f836b112a1b6435188bd11a623144788f0f1195234e1058a06917b16eca0780f926d52256395872910fd22063958729105d21f645e8201110120f67db88cc87cb1cac1f2872906de20be417887d11290f9638f83870e5618643098221043a1ca443f86d907de1a8c1f28373055654a441e825504ba499448282bb060625a241ec6190c261a8c10f890f04c6192c94d809511a62414478833b0a52466c41e8303025228a2487c6190c261a8c10f821d243a486448286b505ee25a2442c88500b1) (ReplayFast.packedGroup 6 0x1fe650b85cf081e102c49493ad03b60f1c49787f90a7a057444f881b11f924be204840f0fe6218c28a86d312e652e44974929815203144f0894110931024206884891eb1024206888191ee212448347e58e4e24a23e8c1f710fd160603688c90b021f4450b8881126210242079377198e1d5c09187190a2e1f943f847d191ea23240368881126216040d18409081a28b44769377198e1d5c05487190fca1f8425c84e10fa11f962eb81c7081e102c20687f70f261f9429e48f5919201b444088f51263168c2d289e491eb01b446488810b02068c47a87f1142e10242078cc70246145c102882c91eb22042c085d7038e103c205840d0fee1e4c29e88f526ee22c247ac8f5198e22c247ac7190fca1d5c50b47e58812102c3f248818b02175c0e387c90812103c205840d147e289c4f69377198e1d5c2d587190246145c3f887f70f2614f43f2d00d03ce01e479145818bae071c3e48409081e1034376858126a24eb43da85a101521e4c44087e110c205ac3f288a5040a253447a89ec914b1024206893511ea269a3f2c361131a52e449845818df61bb42eb81c70812103c20688f3282a22943c98881077e1fc40b5893f0a2e1604091897303b602a406287e4927f0d9c4c94939aab61c0a479c7c9144e16044be48c980da171c3b49383018e4d440f093770bee03341c3813311aa248c09188c9121623ca46ac1e1070e246c0f8878d02fa23540fb491b81d2246a499d50f06ea246e07280209217103c488826111f923ce4928a2d0cda168c52886ef08761b841b5899c9193173c45288b1840a26fa452c1c7040a26bc2c08970903716b446445818dda1024207840d0b5a1b4c2c047ef8812103c20685a311491d660fb945480db01b4451471586ea0fbc2e181f1268e06242c785ff0e36247a1bac0e906e910ee2e7840f08165034458874306fe1c52036c8d712461d6421d893f02c624340ae816528f601b406d8369132501b603c806d0356102c87247598876248c3f782030816103c2e7853d0e86206c43a87f910c61f8c204840d041a23cc9bb80a90e561d642d284b909c226ea479c409081a23cc48889251206170c2d3938327f64e0448388f7015223d633b84be91e7173c47989af137e229c2d393fb12e217bc49a83b509b652e438189a70cce1d040638835070e3c749a348f38b9e23d42f788f313f923d62d285a711e923ce30985e50b864e041df941327f64e0c2ff80e906ea23cc270890a91e727e43e9898c91df179430948cf906a49423f7c7ef041a233a3f7c8ef0fde1c9c47947ef8fde246a477c5a70e5623ba48fc12f0f2123562c7871a906b03a446a4613877e0fa43094757879617243ab83eb00a210fc31889588877248c4998409123e4054499891f0a1214bc2058939206610ec41a8ec8927324cc48f840b127220d62d18409081e102c0d581b1106a1d6a49cd033090a3b2221dc0730876153248fc5a30baa1bbc204840f123e22043f8893890ff0fa443f9482927f08344d54933924624cc50e4939834a145a499c20d0fb1248e3e48a08924351549bb8cc70c76494248fc40f081a1bbc2ea87929163103c20588b092371bbc2ea888092172924a5c89508c5712e4315851691eb4e0c4fa48ed93ca213c44e48e9881210342d893e529711fbe0e288d68f931f243f74881881e102c44048e7a4a2453466248e189e650f246ac0e5025e17da44cc5db289d221e0f78021086614923e4c8990f92221c47088d513c2006e066801a91c3226447085b913c1238646a940f11ae07f448648879146221c45188d50ec2080448648df8e8223241e1897891ab226427989e091a700c42cf48cd889e1144301800d05bd232ea5c89409193102420788dd118b1b4c9f948999132283a458c739210922960968516910b1024206888491331ca444c48a1858a1e5a44cca170f921024206866f0b620ebc4db88690fce12dc26f89c88f931f242ef84ef09ea503c3928a0f11321fbc207840d0b4216f42dd8a1d0baa278446b8a170cde0714a6948998fde21f42c285bd140650e44518887840e235a442c3af0b6219bc9f289b68f931f2448648818e721fe429e4849a97219dc43487e7097d20ee381866713a120d63fc87f30a2d1a3e183868e905f27ac6ba88e08f931ca43e4482d912e26bca5b88ce8f931cb43e482011355203e2de85f48f931cb43e489aa8fdf1cb44d547e58dda1024207840d0b621e4c3f08861097e52e433789508fb31c9c4d544ef8b7213ba3e4c7250f9207f450b86ed038e103c20687d9116e23a427a85bd28ce17d44c0858d0fca16b4a7847e594561f4429347d9914607f450b81c7081e103446b8b97128219c4a6985b10b5a27843b489fc8fa328ac0a188e88f9b19bc51547c98bb228723d6c66f28fd1d664d38d75119d160692e85808e9b178c9ac473f85aa1c720b8c17111491cee4a18b328e73103420787388e3717fc45880a68e3304cc2ff47138bbe088c0fa470f8756553a33dc1cb0cf6167a37cc95523991bc666283f1200a02ca371c0fd0dbb09d405346d9804205440ab80bb27291b561e381e08d5716b4a2546a981da0b9a009c01312e91a8e009895e8d1f004c3e646858026247a336c0130fc918ee00987ac8c73004c407461d80261a1230dc0130eb1186600987c88c27004c3ec460b80261f422ffc0130bfd))) (q (ReplayFast.packedGroup 6 0x103c206889b015212e43f087e70f260de4380938d0281220651788dd06de261a0a0c409110205047a685110f6a2512440c8811455226e2f485ed0fa2169c25b866f0ffb4eb43fe888191ba26023fed4fd145519b61fb866c8fa3169c25b866f025a102420688690fce12e405494fd275a28ac2d389810fa2048c0ed83c712a11fbea7e8665275a071c2d387ef0ffa23dc47e83c729a21f423fec55107ee542c51847efa9fa251448883c7056651540ed8271027e07da3e8c409081e1b4c46e851ba7e2146a36bc6d70fa217e43f785d30e4e240a3f7c5f90b4e1bb4207840d0e4e26bc4d3890301a2212c0e3893512e21e4c1dc86d310c21c023e8c37113851b5e1c18727146e1544517437f80da0dfc36b47cd940615444fe46d794061b5c3e885510aae17442d385ed0f9a1ff43f74515a73e077ca7e851511ed21264f289071037077ca7e851587120e1c05f80b50a291ff64f0812d0fe225449fd8a2a8f9b213c47687cd096d1fbe4d789a7273e04b449a47d18aae228a36bca030aaa15442ab9383018e1b5c3e88205135e53f444b46d78e820e1c063875f1152226c41a84f10dae4f723afc5f7018e171c3af47d1887653f4444475f819a04cc46a44b78812103c20684b70fce21a41bc87028877245c2a88910870726c42a889ae86ff10ec78a843b00da27f4442855b134602541b8837f028204d49d681c1030a17fa1bfc5d10b4e1bb4207840d06ee1e4c43088dd12e2081447e43778812103c1bf8377038e0e0c47e890311ba1b4c43088670f5e1eac3fa851b024607041b5815d0a260cbc47f825506911d361028885122110ee03688a30ac2157421d89fc8a7715744fe443b840610ec29d890c887710ec2c0820d134116062e193450bc613ec09d814d072e15c410e802108961d321cbc5e309f6170c0e581f3268e1e3410e8397296110ee1068902825b19dc474406d80da235c21d89230fde280c3e8812c87cb0f1c9a4412d825a228c2fb85a70ba21bbc207840d07ca16040e382050f2621843af83a7078e0efc38189350cee269a3afc3e50b02169c206840f0ba21bbc0e3879310c217dc0ed80c5119624ec08889f08b0317dc2d3858103b602a406288f48b0317dc1e1858111fa206c48843e58302542ca86889f07220e1c452412d8ba21bbc09183e50ebe01444408849103604b40e388a3028204cc3fe88fc9103170c09d814311651d7e09188811092170c3af813b029a22ce44b820511121f662f1891b03e61f643c64881881240540964849935e22a4102813f026624443fec91b2a190f9609185a70ba21bbc207840d27060f940e38793025a205c43088ed0bde52e427087fd14561d7c42447fd80a21ff478a8849a7f6223a3fed383087e19944a286310616031407147d194061ff410183e58b4e102420693830fa255b405480c5017e0f923e8d3830b4e102420687d10152012406283e5816a0f9444047d1a70224342e1858307d201847c880e504961f423fec203140622cc40d820d120625c42f183c3097e1d044d3884903c2076c2c3814b0ff921262d380a9018a212449a48b39166232610689ae9167080c0d18a03041a229c481951106e51fbe3f7872b142d22c648d81f28fdf1fbc49189ab041a228a3f7c43b1246235c0368a03116222cc0a181230ba21bbc0e387ef13f922ce6638a16916317443778409110a249466394b71aea048c4888757202a1fba442c1812a1654341c88387110a227c452d337017e1614090891a910b04fc099891a8ffb246c3ba9347043a0e4c053412d881e10342d6812d0812103c2d685168ff3178c03083e926ee331c3fbc63b03e91f6605a821c8b03170c2d393fb03ba02a447a443b91ae01b421d8a1d0fb2285c3e48a090b02283c3f8c4e11109160610285a70b0224344f09455119e064411087d192ee206c4fe458193d6245c46788df144514f6a5c82f3252114ee2f18612897f140c0c5813928c910ee38f8a1c80db235c464806d0f9210ec42794b7273e077ca7e8389070e02fc05a8515097e14ec4fa85a5147d14ee3e485a70b6227b225fc0a90f921024207840d0a7628fc4f6891d129a1bb40e385d70cee1e4c3f084be8a7702a4207840d0b9e14ec0e388b10dda08143c987e1114914ee49489248a2b3b9448d81f703e110ee03688c90b0214546639519026614f429d87d1122224844998a2f13261bbc21d47d1998e048c204840f0816145c3f887f7281a24343adccc7026654644908933143a1b844c7453b998e04cc09195190f921024207840b144e247428b892112661fc452289970fee1754370853a8a7b1f244988a270b5627b228ac7c90a2a16842b68575282a4d444798a3e8a2b1f24204840f08161454091813f026614f44928a3f145a246c499851724a226743f88a510fee1b84a06453d8a2a04cc09f81230812103c376853d0a2e1fc43fb892902821f243ad881b12f91d6e0a08133027e048c205875b02ba242c3bac91b0ee914f63e48a271222246c4999251132628bc21dc6e1087514563e4840f081614545138a2d122227942e7892903b6227c1e3815d128a14f43fe94b88a2b1f243fc8a3f13da247428a80bf016a24bc3e889b48a2b1f24204840f275a076c4be83c70da6253428a93f1116524be3e48409081a02a405f80b5018a07dc4a688150cee259c25f896129f1) (q (ReplayFast.packedGroup 6 0xe5c2b880e901ea247a29ec3af0a791f664b289610fb22b844b99511097e25c24b9c39701ca03a400943978b86178c1cb80bf0f1925c66fc8df11b3620ac6b3496f9bf237c46b389678aba25fa25fc5e3097e259c05f80b5123608740f949678bc612fc4ae8775043a246c45247d98fb225965708963840630ea3ecc6f30bc6258433dc5c926ee54643ec867b098a25624b0cae112bf08245cd4425876e0714188842492bb0f0c0a581da8d8b0bd43624957840630e24a9ccf50cde33da4a8c6991bed22969a38393114a1e321f5c23b009e012c1f5412da9d204b24a7ced706ba152a383c70700012536023843e825b3eec7d1812c8893112432942af855e15123f5c29f0fd60ab2445c1e128651c1ea2d888a8cfb1c1c33e91d486730ce415549499dae52a47ab48c9a8ba23224a2c5e120e504b67dd8f5b0259250e13880a687ff2bcc1ff4941808e010c29248c991921a92471c50111c524fe15886330d0d24ee0c68964926b2b1c1018c2082e305c4914927704b24b0a498c64d0a89242e4858548880f0c1413783bd271e101a34dc6030d3524be24f8f2e9253507449293190d6a4c72492c6b10d764c6a491c1cf277d24768e580e2922f169c2d28b029223161433f8b390a8918ce1588633055524363698d5a9217165c88883a48fa300843e880a6905f09c44174907876a0ecc5d24903890211d486c474b865a1d2c41048ff8776056a47ecd9d1b32106c6cb48f789f6151403e944e91eb0f5c1e88c3491e716a42d18b9c91df16a42d18bbe91db15242a281850fa9033e21980cf09a523a63c380e2885b10b424848df808e2bca46bc1cf1db5235602380510381232e3298628919309cc15848958dea09bc44a48bba74e4a3245bc603087d1db615880e3009e18b2303c6030c0e181419193e08cc7198c341c0a508a919fe2c2876c8c531a0c33f802485535424154862925b122ce1eb83e128c506460c8821d019718b405340bb8176032a44bc8971b1922b626c852291531a6472440cb81960872452c587014d228e9d3914d26e1227e00f850323a9227605d8881830a22023e8c0bb0fa1226e6f68de511ba359244bcdc31ce620ac74348938b46169462748918da6313a447cf2b0041222626e93da910305ec010484f809e0aca424c411161920be05d80a70b0e1b52416d3770e5d1ff620884e1000d1fde11f82f90d324a0420847f1822e2564303895c8fdf006400681568fcb2c842ae8e8c8813102417147e1863a0d7a3e8c0cb00411f36340867d004900ee0bb813300750d3e1a78874863f0f5c18f44298852134a3e4c3c726ad1d6ea1788128e6b1a64457406d8e6a01b214cc28f05320e923a6c66f0ce2333239ec5ad22ad1ce609080208c030f5c1ea8c7680db01b4300473580da1cf2382c06d0e691bfe1f383bd04de51b236bc5ad0da61c122c0c3b915fd14ee841850710ad14561e1840e8653218c37691570dfe15d4194431f87a6354a14ad3650556107c18f8294897353a49e5807b28f502f605e8020891b201c225d3530e1d10ee05694f8881f16f48c593370092102a206d291136d102e1f78713013a216a204c11b00f606721c1c3af05f6056a161c7af0f420f4417b823f05850dfe214849480db01b4491820b135601b4491820906e2228a1bcc91b268d08861f485e30fee01820f1c3c7018a078a0fcc22303e104b62f1821d03f101b63e48a0911ae04b450b822100da0de429d88a286f30884036837906fe1cac1c1437f86f217249a89377198e068c110806d0812102c9a78d750e321d5c1b89195105a25c449a855b044e2684225923486f30884036837f0f9a331c9bb88850e320de43a6437f86fe1744377822100da1024207840b081a14549bb8d75015224c43ab90090e721e4c2f6820510e61f8425c843b091a1d6c4174515a6ee02a41e585eb0bda08143a085d10dde1024207840b081a1d5c80487930fc212e47d0890686ff2874096871f142d0de62ad844b13450dde2ff9376844304b40368a17044252dc45142218e560f2c2e18557041a080ca8c941313621f644814141884e13c4aae84d0825b01b41bf8141025a08841bc855d0e4e28ba110c12d06ee22ec44b88a90aa222b41108205111108862f083f72a223e4444988b707a21fc444e80d10442223c44884b78602144a1bbc55d119104b6096837706f31c9c45d43778ac2155c10187e511de0dda096c5ed025a15842ab820d040626844d88581120504b645d8897040a22249fd88cf111e04b444e437793ba160451b414186fe169c376806d081e10342f48141096e21843c981c70dae0fec3e88379109614542ad875f134602541bb47d18b4e103420786ed00da17a41bf84b710c21e4c0e381410a121f4236bc06d06fe050436b884f0ed2269a25bc141096e213c0a18f150fde269c4d889630aaa26823f7c4b70a12050410287d18ed2212225bc1410dae08141bc884b0a2a237425b89868a2b1d7c48844b78aa223744bc85f911f90de64fc890713ca17e42a889ea828317b42f485a70dda1024207840d096e19bc3e881410f261f8425c80a90ff905060a085e90bda1f442d384b70cde199c09684a1038e14541bc8881038e14543f7804d0176226c3ac8910913723741b7898086f325144ab88f70aa217e44a441418bd217b43e885a7096e19bc09686ed0812) (ReplayFast.packedGroup 6 0x39dc3e986e120fe059443a87430ec639bc4538d888abb17442d2821d126a13842ae85570bde205c99f84110fa630044e08bed09821cac619455d843a24d41df855d18160c244e0872b06da2fdc4e9868d13c230722aec4e10ba21694208869910ee21e43a387e90d8a17bc5fb855d27f6319a49acdbf18e61f4c370907f02ca21d449a8743114e1d8c6354a058e5635024fec30901da27c24d0c20319011bfe37f820917911bfe4fe89a112be155c2e785a504121bfc5e284e10bde205c501d33f13e91bfe2e781cd0b4a2f1427085ef102e206499f886308222dac21188150b221bfc5aa94b913fd28063e98d0893ff1cac5e349fd843a08245e049fb86120fa413789f893e30fbc9a381f10b0627c24fcc0ed13ef3fa440a49f58fa62e2a4f9d07f166927c61ba8715031217fc40e8105008607724c3d519130d27b66fc94b9196526a63e98d9a930f507c663461d8b9e39ea10ec98715f2083410e442ba93e178427d85c3106e151447b85230faa10ac1ab861c8fb30f5c1ea8c58843b1f644c38af913da0efc101821d130e0c243048c550e560db462b89a9182e406c5f8868d13df089c17f8671245927b64c3821d0c12259a4f5c111199127a69c2811093cf0c1c312810907924dbc20f49e58e4e2b824f1c6731c2927762e88dfa930f261c2f184230439261e4ee898714fd278680d89da93bb08144c38ae10e5608144c38ae1043a261c18489b5077e0db44d4868d20362a5c4f089dd043927865948ac913bf265c4ed49dd877e0c241b689a9203619dc5868abf13b70bfc113922c93b3081457045018a02115a4ebcbfb0cee31fa4e9c72b1329273e66e866f19b527361e380c5060e4d9434383c704de0314319402787da0f1c13780c5060e0d94013829503b6001402780eb12461b624c3c20d0406261a4e5c14d0276272607380eb00410a561f681cb078e09bc0628307052a18924e3cb4d29722e4a4c3cc3b043a0c244d083bf0e560db44d4901b0d1a080c4e38c61130e265492d932104c64b124e3c5a509f6170caaf89c511ee148c05485cd08323184270899509761f8c40c85ef036e1584624808b216a434c13190fa93530c2413789a893830c2413789c1135127161df955f282617fa4e0c0c50609268610482031679263e27084c0855f042c086804101a5087610e8727055d259e4b38a7d03fe29824b3c20904062cea488c673112f13843dd879f297d0abe10e82af1222225c554820904062da460287f9097e178ca888d3519f6184c683882b1a592446157821d160a08241018bbd18b21fe425f85e32a2239a46c086131b6e20ac72b4897855e2be41048897043a01841f485e303ea062c48d80d52a223e441f085d1055e2ec44d086130bfe22a4ab68717008621dc43c87a50fd2259c48882ef058e50ac11f8ca492cf0c2c488c10f09b617bc2ae8e42912f225c1578af8912f0abc1018c4c855f08741578897156e08241018b7518261fe425f85e32a22357c68186131a2620ac6a64897855e087444b89111556178c27085d104122dac30984bf0ff2350469c896719f9244648882af1555244610182af180d225e559820904062dc460785e30ff2544430984bf1ab634446a4882b1a010abe1578b11055e2704488934f112e1384208869910ee1d1c3628a969223225c15784e10ba22c3c337800a912f2c34157c21d1382244415785e30c2654443fc84bf112d0abe03085d107d2178c0fa818b0c2654447c887f90b4a12fc2ff891b0d4e263cab693810086138420886990b0a21e43f485ef036e157415790c5047e36e2488c91113891eee2d287e90f76535a4e2c20318c91c469fd836906da1c42488c9c50ba2080c4e085a5043a271c27084110d3221dc43c87470fd21b142f7855d12222ff45fa93bb1f9e0ed45f54911915603141b48583122255b24e3c20318c1270610e89c1138b1cac10e49c193822c442e88b0d161e298c4e1c3bb27752706395820906da2f242e88bc5178e2dec4dfc3b5277526f62ad897e937707fc53649b994de07fc54549b583fe298a4d9c27101dd1c466418c6f184a20ac61a40078ba2001c38849b18ce649824d7c6771d4526b62708bc493571f542a549a9877e031401393c92ad9269e3268024934b0f8437793ae9343178c3fc86132829267e054955e933b320ca5c8bfe933731fca5c8bfa93332a7ca5c8b28932f19bc3398aa0932b19bc3398bfc8c5b19bc3398caa846304243e682b101c609cc316823100490ffe02883fe8fa318b43e8494f839e3a720a0c5bf02811be60de86f88e7f0fd439f4925929e3d5a483c6bd12490b2617a82c88e270fbc38946598aa6196247ac3a9120d0ce61ea88f4860b09bc1f3830529ee0ef419c485187562142005c3e10015264e1e983d11a0d2646106820514fd263e6df8e831b1220ac737498d9bee13846f1498b8cde455a4c4c0c515ed261e2ae8c5a930309c4139845492fb174c61d497b8b4a168c57d497985e62a7a212c26b08491b1633986c48cf719cc3a9421d8fb208141068a7f0fb2083455587d9041a2be43ec820d12f219ec48b85e3161e25ec1cb80e901ca087c48f8387017e08740fa497b897e544429e8ad1157e2c1c54b86d306220f1c06294d124dd19ee2f186f30cf525e63ec8977841a25d61058a6292e71d4c5354971875620422b8c5e309f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19cc00e8a2529f5096e186830303ca17640fe86f71e9e2dbc016825b0d321d4c135879909b6297c45746f78bb20f5c9bb8cc71c7a02a4091874507520dac37b89e706221ef43df933f0f5253841968227192110ee1b58d3d1e9e2f0c6de8cd90d320bec13588a10ce610ea525c9e70f7a4cfc3e98e74946f32a46878c2f075619cc4428f170f311d1664e8a3719fd1bde6548d0f27ee3582375c3a9193909b61368df4845f0f2413782ad26ca0fd437a8f13045e1bac37b858b29b909b6225826d0e8a292c57b8e7c95ff1ef49f54af78cde39fa525ca4b1d0124d63248934949739f4525862f15ee317a53dc3d503fa00745bf4a4b95ee0c0c53d83af0b62292c75f940294f70c0c6ab8c7b07a64944a2a8f0501aa05746e882c30f7a29ea57bc3d5060639fc577c3af29e529ee9f5801d075a36443da8bde94973c1462f474584da1cbc73e8a4b0c5e317c1368ced07aa1d1467783af0b62296e8ab8a5386064d823a2c3d50e8929469168a4f820200023a2c3ab0e8a1efc3874a4d81120082525ca4b1d7e09b46768a4d1922355c1d585b122ae21b43e289e6949b09b46768e7f05f60ebc2d8929122ad292e1b5844a93cf1c3c1fe82fb19211d1643189b71cfd19ae40a83f301da05dc0be89e68cb7317c24bc1fd178509b638f8e808437125c34a866b04da196a10cc21904361eca225c44b0e5a2c2a252cf63094a1d1251ac677146a52e2524cf89297128d651a886888972be45708b0d08962c2c522922115560bec5cb872914c60eb458792910f59291e177810e948b2e5c521d55314c528fe3d0925101aa50aa519ca33297d112e2258af894731a64323444b961a2b8451c8b0b147e2a5c2d8898b07ae112a51fc725162128f6948898a94771f149f54a39961e1ca45854a378ce60eac3cc4979946e25e45744a3785f60bd45494a33944a25c2518c311069528be52d86e114cd28b62db8526945704240714a2982461bfa510ca21089d22f61e1893d027217fc0f04409881222f2513c30726c9199633282b294474b94989847721dd1c269d9870928dd28863b38a18943f4bac97a853723e1207eaa084e7103d287686892a908ee4b0a50dc00121e6099498d4a198c9a4e9c1734a178d322c4250ac399067d28460e583c71129283e2d8898a92af34cc69a811119151cc65078a15029e0a5410e8a0b0e86255c126c6f507ee17944ce94551f22494475589550e6209346624a0f829e1c7c50a814f0dea0a5410e8a0f07ee17943a19251041a1c9c50885c3124e198c6624a15829e1d0c507895d029e283c3a18921041a0a5410e821f0e4e28466f38ded1aca19646f2495da8aa0dd492881890bfe257448d4a0f852a282c4abc20d12ad282e393814e92cf19c4088942f050d1d0e0a78295041a08243938b98829f0a547268295043a17443a18967141608341048de71b322e642ab907f0a7e331c6b284f9029e3792505c29512ce1d0c2e8821d041a08241018de71bd62e6461c855726ee54641f7934f043e02d44c68cb12a42088c2f781f1102a205c06a8d150f420b224f5c21f130e20524b3c72b0e87174414a821d041a082410189671bce51e461c8b991bda27ac6cc87d320fe059437088751aca1d0c4538f651bc927ae2ab8deb0ba2087c6f2898d0cb217bc6b288170e224cfc2088d1492cf0a542e8821d12ce0da45058a0f1c8a392c4e989eb0fa636ba507ce5b1b6a1f4c83f81650dc221d46be8743114e3d9472949eb90e6218c4f54a0d843a3912505c2091761259e10182950ba208744b38c5106d230a43e9907f02ca1b8443a8c170e86229c7b28c4e8a7f1f4c0b2853e941309d4010477d84122d1238ac1650dc23d9210fc3750e2a039410f891f025e0e2405f85ff04464ef2251c7790efa128c3c94295841a0a524fcc2fd17f526860799376933b0f1c062899c92df013c491802092cb0bec5ae455daa022d2a14ac295041225944d0855d12422e6a2aec21d12de26846f985570b9e16944c6855d0bdd25964d0896493db13846ee435586aa17fa4f0d55b1d2925be4d0896f052a257c7c683c1040603140ed866d187525be4d0895f043a4fec9a7898d1be6173c4b749a18e4e0a524ced45524a2255402b81da852b083414a493587e627e2388c0ed08460dd440a85830b1e062438d83c48dff0ea417e8227207a0e04196455d9032218c4f644a38fea128a29fc6e10a7d0a5637f82951bf608742ae836913a639ec2e785571d0a1cac2708cdf09823a1a2aec21d2a9a16944d084e10aba155c2f7881910c6080c388872b12691c469a78710926b080c4ce455d840631da14ac6ff0b4a08742e8855d052a24d42708df30aae17bc40b933f135124d66df8e090fa61b8483f816510ea35bc3a188a71eca3802362cf87102d0a562ae85d10dfe169410e896306ea26346fb8df30aae17bc40b8819267e218c2088d1701da205414a818906ee27b2143c2ff050d15762e886ff0b4a087410183690aba24d427089d30d8a155c2f78817267e1f4c65384c10e563702362c21d0dfe0da4101855d13a624d41df86c50612108c40a8583290606e49e6807b0d5221bca30836d203642fc0db8cd70ce60bfc86946c593a624d427086a113c221cc43b88630e8e335ca5c86c5140f1cac6a849e1882234ea4e9c3e9018a22acab685831f224f340fa49359b7e) (ReplayFast.packedGroup 6 0x125c1398671091a500c19485a104d20fc430fc0c7145207721f8c3cd179a1bfc015812320d60e92139cc791d1e09cc0fe8b230ed22f721c7c835072d0d7e10f8e9283b308043b48a9c8163076405890b886af0ca43df4081810210141aac4970e5d0b3624b8e7e84b70a3c30f4193802200340d0418f840e2f72040c08105aa0964a2a83f7039a1bd4166830b04b633140d183730326063c1ae835705325234a5384931c4602142ac863d189e3962166c40505990b5607d9250859b23e4040425981ee49420ecc1d904b2099486341d9a53a095c87f40b1a43e097c93340818e4e096c0d180b101fa125c1af83070d1a33b4a1a8081071e0dcc18380f30dea0b3416a82470e7e46042c683cd03b20d521c7cb5b24350d7e12d81a3061a03140e1428f851e240c511428f88de11ec23e90dc84e7383c1008c78816302c412d81a306e60fc4139957d078e4fec45581db0b061fbc429871c84e71a7c07d80b104b6068c1b983f1071e1bd4abe83c727f622ac41781db0b0a160c3f7871d04e60a3c4b742738fde0acc1cc827306be115ca0f942300a2151431b89a68d3f02c412d81a306e60c1c34f86d90d9e41cc2c186d503851b6634f80b104b6068c1b983f12afa0f1c9fd81db0086055ca0f87e08d3f02c412d81a306e60fc4183838f0dea55f408383c727f6076c3f789b30566248c02786d88c7b43bca4d846921c5187e8b090ec85b3014416f40b184b6068c18682ef092e33b41c7870b06e60d0405882d909b6040c27b845917da2d6c633863d08561b7c11a8233232a406c248861f0c06003442686f103ba0e9c9cb86930b4214bc37287ed1062195c9a18e11040231ea215d0b5036e496a16cc25b061a0e3c16c845908561dbc07b8c49293e1a7c2298b5b104d31263b78b5b001110ae24b8ced18b10b66186825b03460dcc1c7849719da268c16c876f01ee02445ad800924b606b40d98bed23a6464c215941e96b72d6c2ce8201044e32e22cec22717f10b66186859d05b2527a2cec4950dbe124c12d838f298631dc2ce820117f231246294c77997237a46b68c49844e312216cc2d9020d31be03e819898cf43ec0db932098b331646278e4698b343c498c84812629313e26f8e7c9893000490d84b1221a446412f908a986f003ca9e4c1d8c06113a1c7c497183a0c1c12d869b03460dcc1c7945d20e530a6048808b00410e3e60e825b03460a842c1838e983b125c3464c0f822a4ffa38ac7150ff64742602c0f324a1300e601830305ee3552601cd1d05f2383a24bc72b092d2fb6317957c8ccb3ab433249819302167a24bcdf5092e2fb45194bfd830605e40844497892e0944395825a97ef4d741fe4135aa1a04d448d42b583ee16142c181f503e60e44074891b056a04825f6d34f092d1c562ea8714915f22bc709431d85b60c725f5ca1927650c7606981ef1e610366073951481af0c7409b93bc80db036406b806c97c309a41714b5b8b3a35b259fd4350ede041259cc90f2696538257fc9a510e52bde1f1816b0dc2505c8e84af5861a042a1dbc3b729cd29ee17a8d28858f0bfc16345fb8bf63a024e8c23f1a791d1627d87ca83f30fbc0fc473589e227422fdc6991a79125e3958df51cfa336424b85fb146516761008c1e892f0c042fd8f4f0e3e167424b86090846173439a907b1d02208c3a24a5f8dbe2bd426b4a37812a13c4083473581da28da2cec71f0bf61cd47a7830114961ef469e8e81060216746de47358e3e2c2c24b8d3d0f1e1734a8780d5060209ac39a8e8094970ff49f583d71ab1125e24b8c5e946f543c58544d5a20241ca269c4d309aa10cc24d802091db3fd447644978bf6125a4f5c459010d17ee1e587411c8e39f466c83fb0942096c1d583010e3e17ec83d89eb146e292c1038b9107fa0ddc3de8bd50b3a18245b74a4b840e2f8251bc3fb2af927ae2fd871f060219cc1d58a371d0227ac3048dbd06ee39d24f5d3770152279c69e45fb87f6128412d8a33060219cc1fd84a104b6068c37983cb146e0fbc10f836513d61d5c7308cc726ee062449181f1052e268407880f50bf606ac8f44a3787f6128412d820118bd28ce1038bc293cf0eac5194935a8ea0d7a1f5c3cb0b9253241f5493387220ba61cc831b05d122be5f081fd18f922860f781c08eeb0b0c57f426d860e09bc3ae425b9c8e09b4385825b0e5d1bde183826f12691bae062891b0eea05f43e8466b827e077221dd33900390e061d793ba858f089c917425b9bea09b42258e7d04b60b1c385866b18be4d3c24b42c784b60c0c9a783d708762f0c1d683fd0f7a4cfc62f86eb1b7a34f43d787a1267e1a64475823f058a1734163838101aa0d240ae81f28dd71e3c2e688eb1a7910ee0fe8b6f29c221ec3e2836f14f50dde1eb933484b739f41eb825b060610ec1bb8f4f07fa1ef43df933f0dd61bdc10b8f170e8b39d46de86e129111bde9c38bf9168619cc056828706de307a375d3870c922fe45a18673015a0a1c1b28c1e86ef0c0c9bb8cc71c7a04cc1bb80a902460dac37b86eb02fa2052375cbf927a6307a21dc49706060f5c9bb8e3d015210ec38786eb07f910ee3df938719b210ec6c346f799521bdc512870e8def32a46b0843b8ce60a1a12dc25b08760f5c9bb8cc71c7a546409980a90dee22144998a371e2e1d141d48a4a8def30345fc8c1f0756)) (q (ReplayFast.packedGroup 6 0x29e236cc4e10db10a561b6820d0406179c4f68295187129de53b87d3151533462e78b05115e263c5514bf598d604445fa4ccb8aa22c1a517cadf145e2bb2661ccc3040607fc5334cc3950608245a04cab8f3a0eda652c10d021602242674ca190922c4264fc08f1499326664c8c64965f2cbc5a24c9b951208245a3477d8efa2a1a3adc26b05ea1d6c0884c998d32318264ac26b05e2536a642cc3b04162cf263ec4e118992cbe5978111168d31de2d385a318d928e633883b91471282e5058cfc8a2f1074017851694170dbc5054901812a2402362c5550b4e138c5ee85ef0d8a321262cc55b17b9313e2a8855b1a4d31263958c9497db1cac5b94bdd8b4e04442718ddc941733f40038bdd1556282c4608b5a97bb001c5ee8aa7040a29ca5eec20d1a2d2d6e1018209166127b646081c292df2d2c1808b70907727b43d6400792de001a126cac7052a35f2003c00706e209323a1c4f1107509361268743000e09349c18b5a97ab0be47874b5b96f6082455f4835843e20d409d81f11ef6041a366c6cd0645001e12680071acd25be12680070e4e359a126c36f0499257ea538cc4849b25bc003872715c21c9c5ad824d12bd2d6e39384bf12bd2c9e2718dd88d8f0be432a86c692df0dbc4b7490f9cde243c66a4915994e36fc48a8dc094d715446f84a5f88221f4c6d14a4b87c22e8c5a78b9911db0bd447649b78aaa17ba4b7c00712de0db44db4a3395f252e454b49b7936e2b82517ca9307c22ba44bc88ec936f053c4608b9a9367173c45785ee935b10445e242218b8e520c11081e0934f044456b498b8fa62b324b7c00704120db4570496595260444574490390c620ea47cd5111be522be2ab85511635001e0038cfd000e22bc481820b11f251540bb83f70bca3e442fc8d7916f636246c289210dd617fc27085cf1b16326ca7e84c10aa2360a481c8af000e23e41058d791b1a2dec1e986eb1936362417988ec8dd70f9445587c90266161c37548f9915e1d7c003820b16f523b62e886990ce63902457c007041a2afa3a1c14f157d0ad60749038800f001c4578743056a23b23a1c8f90416240c126874314ad240e0a78aaa91f304d410e48ed84162daa457c007041623045b54897935a2ec23cdc5d11791001e003836f0f360874126873112e909364ae824c910f0bcc4b2485385e60bec679442989e203a448d84cf08511fee2e78b088ec70624a4840078ff61d8c003934f104d1e663988798800f1d8c1b78006906317bc5e08551177d001e9a7820b0ba209441b28731043a29845178a6b14ce169427086990ea6001c3338551204e29923b1c7631c7a209c1b18e3d04162d5409a83ab10611e661058a6e8ec71d8c10587990e6208745828aa314de2cac59083ab114e19cc9bb8b1b0152154444b4799841635d45e44763841617443b18731043a214c1b2895926ee199c054888707561e64a7c8b1d1b7e3e1c3cb48878ba22a5454f84e10ea5214e2e88a6114aa29ac270867a8ec735d43b147fb86de1fea418cbc10e722e2a3fdc20b041a1fec5968a6f0b4e0ebc25f88a711822cac5908b1b160a13842e785511bba26da3fdc20b041a1fec5878831075e17441068af927762c32418c3af07a6034453582fb10461042417c9f51781209e1058bc88ff70dbc1068b0f152e08343cd853d15f11e6e46089768ec7083453142b5a6a24eb405f80b5056904d609a8145026a060404781c08e7f1b843e987fb0ec51ce617b83768de32d843e98b4c8db337744c546d5a866012402181048d9f4e0c1a4869f8d1a48b230fc5e1002723dc009459d8bc223b4a4f43278bb205ac3708352851716d437683b1015a0a2ca5c886110d61ecc3a4832687e316fc443435f8c36035c267428b8cee02b414594b886930efc80d4285811e06fc39c42239fa60a120ecd43514bd020646e86d302524dca016cd87092e39fc73e82ef005a0c2c0409383061234f45e18cd9031f0ecc1358807044e19c495040cfa8ba180c9ba402d9bea361c1668081031e03440c78307005a020406783d707a63afc5b78d591e0a081c55840cf87520bbc2898a3305de0ff43df88630f7a125c397830728aa0b54928815d01aa03940ec947f0cce13b41a48ab1162a0b0c067822315a90d260ae8f0503ee10cc13941d994d23c140ec42739a8e0b0c6e241d996de0b0c5c8418f805a0204177830d0c1218bc1d4818f19b219c41398bc30bee048c19483fd06f60f5c83d81d921760d7a194c7bf270e1ea437f42738c5e081c24681d987ae41ec3248b26831f0ea474f8e9907ae0ddc2898dcf1d1e192410f818f164500b61d4808105de0ca49f1802d060e292c3de933f04e6034462f88af03fa53845b7402d805a0ca49f1808105de144c0ec402d85de020419493e304e600b42468bc28653020419480d10cb50ca604082ef06520ea41be837b07aa2fe463c859d0ce20a143cd879d0f5621a41968807024617dc5a1432981020bbc289832903b30d245fc81d919c10d2604085c705de0ea41fe87bf0f524e1c13986710c3d0ca6194836b038509ce289827286530ea404082ef1d960ff428987bd0f5e0ca418380d118be07f45b78b91179a08fc188834902ba05ac41b8bd486530bbc765851301020ca45fc8ce104022a743b4802c86530c341fa82ef1d960ea41fe87bf0f524e1c28986f50102) (q (ReplayFast.packedGroup 6 0xdda10bc0c329ca099c1058371042d1bc66a88ce907c223b474d44a3878a3612212c72b1d0d085e2518dfb042e23e41e286f11bc632cc45986ef1b36109468b4217842e37ca378c007042e35aa251c6f1078a359c09486ef09f215442e781c50e96378c65984a3246d1d2e2f788191bc632cc3bd92368de315442e783c51bde32fc6b992370ef620642f784e11c2d099e1b882668dc74cfc2b743678fd2225c2f7426784ce25bc133886485930ec45b488111731099e06182170c922f042a8879b29ca225c2f7881710424cfc3e286f113ea2e545d38be507a21c3a061c8ef01861c9c061874b0e56099c1b38e7310721874371950f01aa39bc47588770f4a0b2466a46e39ce620e430e87a31cdd0d9e13386e3000e20e41b38882921f23ac7414883825218740e2888307c2243c2a886a10e2e21cc43188dd1b962694674490f8c3a07144878e77025213e41308e82921f23ac439886311ba39e466e89191b81220e44185511cf5220e743826109f239ea3d1c8eb10ee1e944878db884cf1b8c00388390f464944a2a872b01ca07dc0478d3904ce282462747a38dc634e439586e3000e20e46a183670c3a099c2a88d4b1a1a1a8444188dc84cf04a46a082671a751d2e06186e3000e1d2c3d192511e0a1cac06a8bbf16aa2f1c46e88610f422e2c5acc3d919291e8e37188390e562f244d6887310c61e8c5e78b5702222f423d1cbc9135a21dc3d2887310c6001c3d1950f01aa23745af82c917c51e8e417887310c623745e3474b96d61b8e371881501da0c240be8177099e0412061c0c3000e1d2c5ac820b0f4617e45e98df08f47030c3a5800716b2082c68b87a31be254445e9c20b02522f2e6fc8df3171b154413347a3841637c400388f504162f4ca8583cf2a1a03540e28b8d196607140038bcb0f4632546cd4bd39be207145c68a5f19652f2e43189a511ba36925c6ce191b4e32fc37688dd07b21c36188870c96b32e6c3a580c3000e2dac5df8b5507a60bcc2898bc695eb0bcc99542dda2020b72479c55112fd1d2e06188f304161c7c3a54a778b9e37ca52fcd9b1be626947bf474b93ba1d2ca8780d51a2e37ec1f089510e2e21dc3d28cb3059237da3a5c9dd000e071468b874b2a1a542c06a83cf1bf6254438b887310ee1e9453b474b9bf6345c4ee81c5136621cc43b88790ef61e943f48a5f244e02a43a580d514ef32cc4d282c91b451d2e51b8af509b61d2a52fccb5134a36724d9c9dd14be269e4758e7691e71c7c47949778b9e2f02479c0c311e625bea8780d5179215bc43b87a516d62f141648b5491e7030c432cb9b000e20c61d4917b179215b4411856f935a2daa2b6c2f712dd030e1e282170dc618bc40a80ed0c9202e40ae817d02ee07dc26780c3020e041426d82ef0ada082c2b78d691c0a37f46ce85eb862241722b7c61d0ade17ac40b874b8bde4f6caa345eba67e26a22b7c3c51ae6369c6f08cbf062204a41d882270e964f6a2b6c61d078a20c45cd881710424cfc3e286f1075615b41eb83fc8adb2f945ca8b8507a200721e2c3c50b52168c2d2836f0ade23041e285a90b4616941b7856f0ada179c1b681c28adf1cc453088a715f515b61b6832506de0a54304862f10ca229c1e285eb0b5215bc2b6836512ee2e1c52e8ba70a7e2e7a432c36f078a230419282950bd6168c2d4856f0ada299410688f30c5e18241b08bd3179614fc5c647118e621aa21e2c36f16b20874398836d1a02179c1e28a71150e2a0c53e81c309c2173c45384a70bde130440b8a89267e0d9438f8a76878b0dbc5ac8731064a0a541b683c50e221aa64bb8ae0878b0dbc5ac873106da2b84192836f052a20545ac821d1d56108c2c187310c5e0db42f38977078a01bc03d807d0d521cba3f2c21d0e62206443187e5134e26ca354c325052a108c2c1862f12ee0f0c0f088a70bce1d5ca6e815527521aa408082a909262192061c0c309e202440834b5986de0db4460897712c115862b0855515c926a64d48df28de31bc45ac4d2796a2082c6574d2598fe138462b49e988aa3c0a1a7c34f0fa5269e40b8819267e218c67987d3134e2b624d9cb2b165a2a8c4f489b2880b101485f42e981720ba2691cb3d041229fa4a3c3b90df6334c62a88690cee46444a3488387ba220a4c1c3b91305341e704898f1bcd3406102820306da0dbc5704ca58172329407584cf292e008267dc16b0e7d33de2718ba899a7266c62a474d99ce1d34674495392a6334a504c4f106fd271e2a88c5a915f5254249407580ea4042371c81502fa05dc211858f0c9203b41f9808f03ee1b8c504481f9bde1f4c6cc4633938e2e22169c6f507ea3c4c1e0830701920b4ca7b889485a70f041378307019202e467182b10c660b4c01047e595fa2c7ca5c8a9a89cf22bc3f244a79502154454140b984ea039c24d80b9014d0ba62788c29021a043c07584ce85a703ac17440bd85a6091c05e4441aa82207c27384a7088118762e8861c9467218c519446788ce4c0a4fbc3f313ed33d602193de85530aa42718b0c99e72a443e98aa29317262c5764a3394662c3a504ca091fc9185e7b686170d621ad49904617a6521aec991441f81da0fcc0e6830704de0f0430b80c91d76107a671c30704de0f04aa4495f80fa257a4ecc275249d0a56003836d0529092e12581da852b0a544ec82951322) (ReplayFast.packedGroup 6 0xd2e40d81d8844b206c36d8b6c83b318245e0416d800e18242514055817200ec02a86db19d5015601d80b902da076402a416d90361b6c5ed40b98076206c05c82b7000e05b4112834b041632cc3958cdc86972d7c3958b4f04570ea439c42258076206c05c83d9056e001c188816d0fa621cc3778e63038a0ec4133803f13fe292a0b6ccdf0076206c05c816d03b30adc00383b106220f6401f820b084a16a40e28def1c2e02b433984e1076e29ec3cf857f097905b640d8bc88173015406180b9169631241058c868173015406180b902da015410580c3140a345a0b6c3b117da225c5b340c381720c443e988750f621b841ee881502ba0d3205cc3c5000e19ac1b88b7b0416359a02ac03b00aa357c39594b71a42082c5ba40558cd62f241b8816c807f0f1401d805501861b6c6dd81d90ebe0f1401d803f000e015405c80c30db639ec1f086a10bfa21cc66b8863134a04440e28bd683b300ec36d80c3007e34ea0bfcb8b038a14bc1058a5e818705fc06183c5007600fc003805501720ed43af81d9044a00ec37d83c500aa2452112c03b0ebe0f1401f80550172001c1da80c302fe07640e285cf0b4e0c443e9887310c6269438186670e6a08ac2aa8225069508ae660861119b507662e7852f0b4e20bc439887910c61fa438186670e6a2f1467b8111136e2d420bfc03b078a00fc02a80b9000e0ed40618a010b9e169c43988630e06199c39a8d3f0ce21b14644417d8416369a0b6c20b1bf5030e1e2803b00aa370c01d83c500aa02e4061803f000e05b466f83d9062207141da86ed04d61ecc43081111d0905b63af8bc8818700ec01f8d4280ab16fc3c7950f06ea05fc2c780e506be035c0ec802103de023c02a40b9807602e4061803f000e1d7c0b6817d045617444878873083a071428b89a51b9620e46d2451799d220e465e441d974a20e45ec422b8ef239ea0bec3c5033e214c74385d110be243a0b6c03b007e02e406180070ebe05b46e087d310e62f1c0e289a519b905b605c8e86818700fc6a040b9807600fc003875f0e56030c05c86db0d4234ec0b68b8f0416367a0b6c61d062205b47068cb7173e38241d881c5053505b61ec83a91cf617f443d820b0f8a221c9f540b9807600fc35380070ebe02e40b6817d0b522e2a0bec5cf1b8636a42aa86111b7d05b60b685730aea16a40be8ba706ce2bfc5a7417d87b20c441d4888706ee4fac2a38b6082db173c0b6817d197e32ec65781c98aaa18420bec17d0aaa37620bec26b076237ec4a89061122505b62e7816d02fa1554693417d8416349c5b0861116b905b61d482f306ee209a0b4c3a906ed02e601d803f000e1d7c68b80b904162d2a061c095084e13c424a40b98f46082c5b8403f8846205405c858d02fa05dc1f8403b818600ec1fb85e51f2251540bb9251123604fc2ff956d007e24840b48e7102da37c429e8cd482db030c3af803f1c8505a6061866b1a7200fe01d80c30e4e00fc00385f9124205a469d8df31cf22bd466b4169818600eca2a817724a2246c04783f70bca3e442ff8727007e001c49085cf0aa205a40b684db061a043a0b6c5a30bde25fc4108cdd1bf21f144b841698aa2173c061803b28aa05dc928891b011e0fdc2f28f910bfe1c9c01f80070ebe3c144908169191a35044c78d3e82d315442e78d15132634d44bf851309b6291a01fc62f0077030c442803b19aa39ac061803b007e0dac33580070ebe0ec40b48e7302da1dec430416d87c205b447694b91d2905b6a0a8e55022224e20b4c7a500761cac6f8403f8cd634e201dc7a5018619ac442861d0ebe00ec66b80070aa232cc3958cc919ba336c270897e80771e94061866b000e221430e875f0076220c01f8e7b02562374430933f134d04ae3788e5c807f22143958df280771e94061836b007600fc055c3711b3500fe27c85510b4619ac00388850c3a1d7c0e981e50346219447787d30e7e21cc43b816d02d21fcc43189a5041e23740e487891426392c382822b025610740558517007d23be7268e87131e3a12432c5510b46221430e875f0e5637ec3e988790fd226342f7403b81860dac3358d090f4a030c3358d17077e0fa401d8d430e7e057443f947b027e246a3d2c0c30f4a3354335875f110a23bc6a28e4f10ca14f474548ef86d619ac003875f11de21946dc82f307520ddc74b853d1cad23be1d48d4d1a16225e17e83768f4b030c44287a519ae19ac646836b194e19ac00383a90e72337a3d2c0c30cd6001c44287a511062194179932b1cf1220e33588851a751e961b5866b000e1d7c3d28865110636bc29e8dc091070bcc1d4837726563a1a432c66b000e4ddc054881184d60bcc1d489710f7e4e1c79f89588f4b0dac33580071a7e1e8e1d483011a860ddc684466b8846205407685830b1e05f40bb85ff0e3619ac0104779907237ea1b3cba70fa62e1a10bc08f1235030e10b80c306ce082c3938df08e9709ac1ec828a86cf2efc061c2170bf2030c1b3820b0e961c9c6f9474b8c5e001c92880d51e0a1d2c3938cb31a2e366c91b83d90ef21e8464a474b8e4e001c094855109f2098438f8dec86cf085c31785f9018653945e0897706ce1c9c5cd43678aa20d9c5aa8b6b0a7a1c7c5e34367800e0fec5a982c906ce1f0a10bc74b0416085c1b88df08ef74cfc3e98db88e97085c5df426785e6)))) (q (q (ReplayFast.packedGroup 6 0x21cc3399387050d0b260c3835e85370ec4113910a84c3061c0bc8de2830f0814164820506f60b7401d83c518320a6c04a81870382048c1b58261297219dc43388690f561e7437f4261875630cc24783d106220bf45fb832c830f00ec0ec837505ba0dec0bd81850bfe53f41308c6d297221b43e2818684c30f1401d82dd18320984a5c88670f560cba130c37b04c10a6e1e2803b03b205e41ba82dd06f630642d283ab134612f40068089030a3c5421c81c102460dac119829b18da30b433b851c8537169420d855b24720a6c24744bd85ba13741ba81d9078a12f405f80b50e3222040e080ff0ede528a25ec37b03b20b742d283ab007653f425e8c6d0cee0bf4113837da8060df44c241878756061c2ae8c2c897b0764a7e837506f60b742d2817900760f1420d855b0ade15d4a7e88191042218c3e284d112e2304425e89ab293d15be2ad82dd08360dd41bd85a502f200ec0c3856f0aeb22242bb8c630ae72314a5c456f875600ec1e288191042218c3e284d11866157617e85188a3b0bf41e8940286f708140ec8cc726ee1c641ba80b5296e0b740bc803b078a0dea219c5a509ba106c2ad8433103217bc2bc85770c5510ce3f187f30af90dee9bb80a9198e048c3ab83cb0b921c7c212836b06720dec4d18433185a0bf483b8bac886713742f3841b0ab613dc9714425998e04cca8c888e86f70eac6128c1b0ba20bf41fe87c30fd22224212432f8da60eac17e8227065e0dec28942dd840a0b721bac20503b214740a18791015200ec1ba82dd0e3e10cc63f899b0cee27e4428443383b214741b581430f2202a41e2803b06ea0b7460c871f02f20eac180867310a210cc6198287144a14622a3c719198d1476102851d0076317228ec3750076271c38f81790d1a0b742e7803b11260f1428e84e11a4a31ac4cd8c210dda1b4c33b84f910c2219c3fa905b101514762608c628a330f441fe42dd82f20b7228bc6711cd112f61d58c8307ae12f2268d4b90efe224460b44bd85fa0ff2247c22718450dd60ec85e706ea52dc39744338222334a1bac205007605e4219889306ea21ac3f4848e86eb224c1d58374886708140bc803b03b2224c219848f98c2316caa68c7d0bde154462e443398c220843e28819270e4ddc05483ab06022564333828906fa1c3a212cf2b13450a6e36988dd27e214720bcc1d91aea1da40bc8e03007625f42fb81330246033406385c7078a10946fc8df10536359c36988dd10ce1fd421985ed0a3a1064268849b0042022403c848f09472c9c6fb443383b21da40bc8df1007625f44de851713450a6e26d84f1134626f414d442582f200ec0ec897d0e820e2c2fb8133019a35d40638769146e10944d184db053637e44de8df084c300ec6314179840a00ec5f981d900761da46ba820518ee1d041c583a70bee04cc09180cd018e0f14130843302f2316c43387f518321b4c25185770bd21462251c03b03b21da406685f70266272462d80c7094612f44d1451783b203342fb81331392031c25ec30d1201128e62c8c608867081463142618076081463b83c5146e10944d184db18c605e443587e918b6156c9ed857704c23062212d24f149a041a20ecc99180d05e61e2817886eb0f14631817982221c045fa86d31841035e0bc80d686bf00ec61d412b83a204aa1a5c4fb0b390b7601d8c4c859300ec5f9429b878a35a46b88d6f18b2325a112c159039e509a0ecc03b02fb05f40bfc205190905f65cd81ff190905b6884832b226104ae2df859f09360fc2061c7bd267e15bc5e4403f828e10cc294403b807e18bc01d881b078a51540bb83f71e0a494437a81cd0e4e1c7c05cc3cd05ba331202ac55517b900fe06180b900aa00fc01d86db10360dac6d88dcd171e1744095817e818705b402a80c30b9e02e401f836b02fa36bc0bfc007076a34249dd8dbe82fb32b46db8d13015a1d6c6ea416d80aa02e401f803b0df6206c1b58b950c66280c43040c3818604ae32480b906e2082c6cd40c3817204ac01d40b980761b6c01f80550172030c003881b178205b42e883b502fa333464793bb19cd05f61ee85d1038a001c1da831102fa52e4430933f0d421c5a0becd2f0536396a0b6c1c519d6397c3a58d52818702e401d881b03b2082c1af40b980aa030c00383b50b4e02e43e9887310c61c0c1ee83110df605b4a5c89ce82db01543768007076a00ec40d803f10c605b40e283850df6255c1358cc882db05b4a5c908f16b905b65a981111771030e06180b981720dc46fd40b980aa1bec01f803b10360fec1d780b9000e05b43e9837710e621ec10588630f8a05f417b855c82fb0b245a9416d84162d845de853d16e902e601d80550b4e00fc40d80c304160f441d786fb16c22ef45f289b101570c04a01405580aa02ac10580b9007605b41b5881b069620c205cc055017205f410580ab86d602aa0bec03b06d6206c5a6817d17261cac5c3417d8076206c1fd812b000e0dac0bf8b648257206c3248b8a8173015401d881b06d6375c5ca872b02f9015601d80b900aa04ac28b872b0db632da095c20b0076206c5aa4055807e02e402a85d102da0c4401d83b1044a0714105835f06ea0a6c36d812b0e5638221bac6db140e346a1afc60906e237ca112c0b90076206c112841d0e561b6c5cf42258172015401d881b069608944b886e30f79) (q (ReplayFast.packedGroup 6 0x157438f8dfb0076002c2ae836b0e3e0c1c0b68d1713ba030c4c685a9136621e43f4857e82db00ec183836b04c21c7c1ec89dd0792263417786db2772199c68b81ed1c2e38246d189511461026601d8261131a05b40ea84c70bf229dc04c422592a237ea0eac03b131a0c1c17783c90e3e27740ea94392a1654342818393079e03cc07b891b0662013c15986671bee345c0f6cdfb12a2211a0eac71f018616a41b5855513ba26342ba85ee82db179c01d84f70062098419281cd131a0c1c061836b03da131c928945507ee301412c80e501d205dc0f78cc522020c8c002800102da075484d8265236907b61b586db039a0f2411293b9057e0a4c15184fd020e0e9407280e903da2282005c03b00161bdc2bc400b801615e401d826124a251542fc871f01ca03a40bb81f70212023c08784db0aba29dc118803f1202156c14dcdf114ee030c094829b07e22e346ed455b9bbe38544de8e00846329dc26d945503ee257c2f384f7042f10b404ccdf90afa25fc6f8400b8af200ec00580c90186074c1308325120200c410b861d0aba345c6fd803b0186074c13083250062085c2d48dd91bee1554308400b818600ec005832504c2156a005c0c30ab61a9c01d8261013202541b5855d0016542ca8686db06620e441c380e9024624946f88449046237e43558d9a846314043eb82308017179c397855d13ba26341b580c30b52002c2bb857f8bde15f65358df28aef15f440b400b80760f242ae93b90cce345c6fd89dd131a002c6fb40998186074c01d8031042e026430e855d06d6030c2d4857d102e15da2bed33f1a2e26cc6fd4225811e4ee42e08af30a4614a42c684ff037222c210bd4392a1a089428182168af3156c06143d9916634841ec8da68aef17bc2aacdd90aaa37ca2bac817267e15d2112d4392a1654342f186db066216142ca8503070e0e4c07482250212456a2bac9a91bf5157610580c28ab7082c61d43ff92a2345a198c18103810c9e0fb839a857f170429383ff0a450a1e1d482f727d507ae7bb810482ff1a6418881c720ca0c9c15f878481870dc401d8287018605fc9a780c50f6a0f1c0ed939f02460cc46b3855d03d6380470a86ab0aed07ae01d934f018a1ed413688ab078e076c0998d670246378c68b83df09c2174c2d085870b06161401d939f0f9237e4847886110d61e0c3f485ef1be2156c5e589a30a923cac0ae81eb0fa115760618c3b066305fc01d80c5078e076c091939f0f6a4d3c06182050aba15d463f8c6b11ba1b4c43387ab066215de1b58dbe8aeb00ec9a780c50f6a09b49cf83c703b6048c2ae82050aea0bec1e9820518c6144c62d45759812304446e86d310ce1eac1b58331180115be17d932a8abb081460c42c3875e501a117c6f5060e0fd42198f13045e27243338681126600ac9aa417f973605fc061c03b0dd62e6c01d86eb178a00ec37580c31e0a1bdc13082c30e3e2f1c5b5853f941e21b43e282fb05322e2a161d25128aa057406a8f0500761bac37b8261050e2da45c482fb05320b0c3de40c380761bac0618bc48a3b283c28cc86d0f8a0072061c03b0dee1bac13083a916d60bec06193ea89c70bec0b443f189c626f2196c6f50bc213ec41b817b030a04ae09583f0850f00ec0688b9b007603440bf84a100760344143832d24a2515407281f7007e2e6c01d80d104c21bdc5e28b6b05f64cac5df434f8dc20d3a0b7c16f0ef913762d886d889a716fc269408187660202268d0830cc912f62ea853e804f09b401344bb8dd62672197c017065d0a661d48518800b001414c44a58cd627f2247c6e7089510ce0608ce2884b25ec2254221877e08821edc91708950dee5058cfe852b0c9414a411f823e1b320a7c1a3029d0dd60d1873086bf1bcc33e434d839e227a0c8c18b03210cbe00f871a803713cc00d432d850e0b7637d84c6850f0a1c1058de30537082c1288df8850f2ec45e3825184a200ea130c6f7000d01562e7805483bf11044d141d983b25104140911683b3496c2d992c4830f04a4a254179844e0bfc367403b86e200ea0b5c129171900ee01d81871965057e2e785d3187d00ee0ec803b1e2a061c13083c502be37c41b594b910ce1eac6b386d30536366a0afc287030e37e201dc28702f21a340ec8261030e00ec1e282dd02860dac0ef8791074e02a4a1a815f1c1635ac4b38e0882bf02a419682c9065e35bc70a8da329720f6c0b58311044e2184434925b23261ebc3f385ed069a12ec0af9262865f02a4270832f0a9e1064294432f9ae2089c17f8a50865b3054621896718890b761438261030e05e401d83c5065e0b7461f8dfd1c1635ac70485d30772341c270854f0a1e2f2a16ec1871be2173c0c38261050e169401d83c50aa213e416e81c7065a35bc70a85730dda52e42608c4b10c10cbe0c38df3030e37c42e7818704c20a1c2d2803b078a154427c82dd038e0cb46b78e1507621bb425284c0865b061c1308287131e37e216ecc43131e3112164c67713c50a1e0ec93770152331c0919519296e0f141f58261030e00ec05a82c9038e0a1c1b588810e3e10944d184dd086635a47028d9d07620c4437783e3044e0004196810101ea1e9c99f87b30bfa09ac3498d191e5e0b9a143c287030e0dac6cd4287859207649bb80a9296e0f141308187050e1c7c6fd42879be633ec3e98d691c02) (ReplayFast.packedGroup 6 0xea42708673044e09841be8a8883db00ec0698307078a030c04c821d06ea179c1338423102a07b42e68987157e0dd4247821d03f20dd4247821d160e2c242a8823a84cf00ec0698307078a030c1778375013229f453c8a8b150e29c453a85a50ce60ea41eb84e1044e500c5448261a6ee0fac52741ed860e087c40a8955091e05741198abf04c2089c00081011059034e061803b05de026410e837502da034c1e781ed14fa2a0c53c84a714e62a1c2e783a9091107b604c821d06ea24843fd848f03da07e61638afc83db02641ba848f1242087418f83cb076a026410e837507ca12ec09182970d26056c58e8b8d162d034e04c837502da030c01d821d079e10940698a7d094e29cc545954d055d034e1778099043a0dd406981ed03f22bf457d8b030b9e1544247897e83f3026419183a9043a0dd40fc82670bda17a42738b1926220a6e0ea8b1c84cf0264128c375043a1fec247823b85362c3a0fccaad155e2acc55a85510b9e13720f6c09901a60c8c1d48375084a0bbc10e93772a32268405480b503f208ec3fd848f1556099c2f784e703da094458e426794762082069c09905de08741ba83e5269e048c13380d2879f030c01d93fb06190c7e1ba8b0e81a72b9458f8b13063e144a03aca6d04162baa01dc07501a600ec04c83d9013208741e78423102a12942c189fb12aa520c1e2941e879f02641ba816d0e4e02643958375091e08743fd842506d2274c3f285ef09ce2c641da81d5155e2c749dd8a0c83ab087458c83b506ea0b1c2a88b1727762ab201dc09906ea29fc0698075013208741ba87fb03aa1cac1b68a5915822b1c55e8ac31592154401d41d581320dd4247821d0ff6109419283cf0c5e03b4395836904ee1f940ea868d161a17bc163855115322cfc4ef43cf813208741ba83e90bce0f3c391925128aa0394074841707960fa40e683bd0a6215ea20bc5cb0bca1bd40e6845513d2249c20b84d5086d034e0698448891313745449377269e02a44888a70889302641ecc37514fd0abe3fe8a8681a701d404c821d01a618bc21180ed102a160c06189f1115625541e2941f198e131a069c075013208741ba816d0186034c9289455124203a415783cb96120dd4247821d0ff60b1c5878ccb05350abe49083e5097604541578296858f0dd457d88f316050abe2ff83e5078e232434d876c852f179483940d381320dd410e8b0901320dd40b680d3052e02641ba8af9013208741ba87fb084a2c3c157829b15562a5c5838ae1146a13e42578572855f02641ba8cca853725fc2608a98852f02641ba83e50246099e587824f971a2c1a069c099052a08741ba8e6126ee331c9a780a90ff6123c191824f0476034c5578b1d1642094633d8a9a81a70dd411d848f01a6199c4ac424f87961bcc1f78923052e2562069c37503da034a11dcaa915be204454a41ed843a0dd42f383950aa2139c1d48aad1532099c56940d38f7621e43cf8cf3131653e4555407581320dd40f6825114fe02641ba862f084620542c68583091e034c9fd88a72abe271405480bf00ea01ec037886f28c208ec4ac852308320a6c1278a8f152a2a841da854e85372c04594895b153d034e04c837501a60db455f40d38846160c2c6881501da026410e85e7064a1b5413b836912aa3aac06982af020a13dc244852484ef0da44fd425183da02641ba8a7f0c5e131c211858f0b06205407683f30c5e073404c821d04a20f14061821f065e0f2c66387f1025e09dc03a886f0d164ee20f6c099043a0dd40b681ed14fa2a0c5438a730b9e0a6c3958a89076a4eec3938a8a853702641ba81ed14e62a1c53e85e7038629e49fd83d314e223b4545871f0a7a2a220f6c09906ea05b414a821d0bce0a6c24787fb07b24fecaaf89c50c2602a40f680e90bca13dc07f947b0d4e01f43958349092210645558409160a22a458082c7152910261f883b512b6153c54f43f195422ca43348b2c87b30a6c39383cf81320dd410e872b04620f6442483cf10e62c7c58e8a0d10c6423a1ecc375091e2c145958a6f165a285c1dd82f902b50f3e04c8375109221cc4318369079e285c1ec8a31159d0f668478b0e879f0dd458642bf86ea2124519887284630264118429b8132087414d86f524a217941fb80e501d21c442e1821f025e54fc493429b8536131c04c93fb064608741ba937701520afc557881115350afe9bb80a9079602649fd8323043e0dd42e793b90cce0afc5958ab713ce2a8a191c375145e2a9a15fc48f155625e43a9816915ad0a6e04c821d06ea085c15f83e106460f2441488ed098e0a6c549820b14a90f26572820b14cd0a6e1e4809906ea0a6c10b432394c2082c56f429b8b9e0afc1ba848f2772199c14d8ae0857f0dd43cc8aec8537082c4b9426195462a6c2f58a9084a309bc347840884630dd4555421794ae082c55341ed81d251ec037810c83ab08741ba8b0882db0a540038a7481871c4404cc3710017002c0ff80c2807716a441d400b8af200ec04c800b04c215740b6925128aa17e416a825901ca07dc01f837f053637da0b6c251098d02662ae8c3b0076002c2ae898d060e098404c809502da075492894550bf203944af832714ee085a0eac4c702db002c2ae8099012a00ec18383c90e3e1a9c0b6950b2a1a25241988391072603cc22485010fae1f34427891a82db))) (q (ReplayFast.packedGroup 6 0x1cac56c8b2d156a2ca458f806101aa1fda06ec007041207e2061c1d300eb179c0e1872b0439001e126809906660b74003807516f600ec0f683c480eb001c53180c30c122f0403a907f06d22e2a061ca630406348a003ca630406030c003825081872dac531832500ea030c1da800b029e0a542d389ad10e6218c46e87030cce03745e082f106ea2f3c0888b5681bb26b443b87470192555426c8f2709da555c26d84f1179e2eac34c86c6818708c406e865916d6002c3cd83b5029e169c0bc89ad0c2217bc4398ba901862efa192c3b514c6080c005814f052a2d6c1928cc300162d242e885a70df62d14475887310c61cec3818b2f0b7e13ec33385272aae0a94aaa43258406002c5a4836906490dd62df874486670ccc16ec24d00160b72154c38703e909361268bc70e560aa2192c20313e50aa6126809912c10936199820f1bf108ee3048ac28463155c0694217878e289a0bfca7f02fb18245844179902e4cfc10489ac82bf0e3c12640c389b6240a03acbc90017002c06180750e4e179c04c89ed007501d60058075018718bc00340758132002c03a8205041a29d203ac09900161c9c60a82031575002e00580c30e4e08ea005c0c30e4e1bd40af81cd0bca002c01d842301a6085c1e48cc50e3e5444154807502fa05e410582fb265629920bcc179159905f67ed849928ee193435241798622297403a904915c5002e393800a82bf030c393817c8187057c04c803b018e08342fb820f01a2030c2f2842328aa034c928866d022a01445848cc5019e10a479388e70a89030e0bf815e80ab0264061803b171a01540bc81411345057e19280990076031c2e3815f0bc2004c1188921084651549288cc501a217dc0c580cf100a10a426b88e728ed004e2f081cb0dea3f6c24d801284631c9c4b181f882bf00ec0638099064a1c9c2f3815f0bca0fdc49088cf084651549288f9101a20e542fb895f022a507c0ce88050086013c14b80cf0852558416a81d9088232ba0afc03b018e0264393815f06ea1c7c11880d10282268c25185610b4e17bc40c886312ca080c6218bdd17dd0dd601d80990e4e083c2fb812304620dd41018c3f171a30f21bac179171a2b92118c23115d50d4e06986ed022209ac4309115161254445684333a70600ea191c31115a50c7e0378198860b50d48ca81dc85e30fa48a742c78762089c19942bf910253b401042af8e82070a10ec21d1376326a154c829041208345d1429b83fe348a133c2f1047e483a0f8c451231201e40f84261a4ae1144127c0790209037606982091789034e04c80d3000e2afc01d841f0789034e01d809901a6037413088cf0bee048c127426184c2037404c89e481bb037401d938305ba034a06ec26101a60ed437683250b9e026406e81c502d6099c21188150b1a160c14d81f904ee0da41578a9705522b42157c0990f962c6a154cf8902210a6e40a815d01da0fcc5748b2b06120da456b831107ba1f4c370835310e608f45f0838484cf034c13080dd038a0ed42d3803b0132099c5708b1115563284439886302221c0c54b8667077a0c2c1b480c905622b44134906484cf026458640dd8132298a069c03b0132037406980990e562c3a130c09912e9094604c85e703860db4599424d8e820e1c2fb80c7106908ee104820d173508c6101820d188908761018c9a841f35d401d41f981322b820f6c0c90609075614a816d03fe29620bfc099132105e6540820515c503766ba8b0e81a7026435440c395d60814544403d94e20814549403b807a1c9c061803d0076174c0f28099043a0dd40698a0d19862c8458f8b1d0cde0374184836d13822b0c0bc8a9a81bb0a5455789bf1585034e061803d06ea026410780d306120da41b689c10d1a05fc5658ab900c603720bfc03b06ea02640bf8b05107a2b3a0bfc03d0692030c01d8375013205fc5958aa3132e05e20bfc68d06ea07e441e899713b62a42069c20f01320dd406183db0076174c14a80d3157a2b2c5638a0b07c61384a7088ed10f22a3c3f493fb0bde154456040d381320dd4061803d0076034c5548b0516062c041da817f06d22b3a069c20f018600f41ba809901a607545958b2d156e2a8c668899f0eb50756061803b0ba6071c1ba80990dde0f8c0ea83b503da08c49dd8ad7153e1c344cc4231951a292455241ed86d200f20eacab5154223b459440d3841e030c01e803b06ea02641b493fb018a034cab6812303aa2cb45c68b1a83ab0dd41ed85d303da3da4270887903aa2b72107c03b01320dd44da41f986ea093441e8ad683db2b5c67d8b1681a72adc5528cfb1559030e395803d813200ec102837515c100ee1ba809900760bbc06183fb06160c241e2816d01a6074c1078789271600f453e8a73150e29c4270826b044e09844c28a88807b1c9c04c837506161cac1ed848f06120bbc555803d160a2c044548a9513062c0a01ec09906ea0c2c184848f043a1cac55587fb007a0fc412883b509ce4eec14d403d81320dd410e830b078a1cac24787fb06920c24284955f138a02a408080f301fa2aac204800128f6106401e807d0551034e01d80c30e4e0bbc185830901320dd40698aa9160a1cac15f40d381320dd4247821d0ff61cac11883f1161a298c50b88fe818700ec17783750132030c0698307078a07b43178a7d14f22a1c5388a750b4a) (q (ReplayFast.packedGroup 6 0x2d0a1f9c00718a50fc60038c2e87d7001c60f43e3800e31021f0c00718f10f760038ae687b7001c70843d9800e37a21e7c00719390f2e0038d7a8793001c56243c5800e363a1dbc0071ad90eb60038d908757001c56a43a9800e2c8a1c2c00714d10e0e0038b248703001c654437d800e2fe21bac007199d0d560038cb886a7001c6704333800e2e82193c007176d0c960038b7e8647001c5e642f3800e34c2178c00716dd0b760038d1c859b001c585429b800e31ea14ac0071cc90a2e0038ea0850f001c678427b800e38ea139cba304022d12134cdf90402081c5a3425b8bb613ba128cda7170e36646d18c271b4a17644e140e1870e03820e2c5bd1279056e26f815a81bb16d437681c501b9093605c80228213001c7658007091a19e205cc007007e002c32d403f800e002c24b8e7f000e0944a2a895f001609346c38007075e5154317925101ca0c9c04780d502ee05742f283f71f223c1475f802d01720424087830307fa144c3de825b085a00fc27b425b800e09ca05cc00728aa18bc92881771e0a0fdc0e686f5092e02e2128c00700160d52126c00b0457001c73e420f825a07260038bc282d3001c166412d83fa0442005c7250e52002c0e48169045609341078c83244222e46af812d1cd1083e180880710da1f1410788b9184a0a641b58c34841f201c43687c510d21e74338830104a2083c14c836b1b6d09466128d8124420edc681424d801607f40e4422b838a0eac7518d950dda07f4640836b244222e48bd8dd51aba399c18882f304d602b433b914882d3002c0e4822b02d207f41268c75244222e46a88e5d025b02b40964169849a0c046c5816906d63702126c3d7091908c66959221189908ae1158e9b03fa31cc91088b91a9e14f472d422b83fa08ac9108c60845707f4741822b046222e46304231846234cc1b58a491a2108c61eb81c5075609ec179826b128e0a2c118422b98420dac45c8d63149235f20e4cbc917822f141808b7b02d20dac5c5400b801607243948e7b1cee08ac0fe82511b0a39e469d856f1cd508ae1d685b703fa09341158251a4423172115c6a10455093645c8c5c845708ac26d8e791a760e0c722422ba81e17d463a8c51181617349dd41c98e52072210ed18908a2495c9fc81c08393002c10e81c904563a1c910836b22f622e41d685b5049a34dc3378a5a849b48841b5917b1172393417d9406845707f463241c9843a002c0e4822b07ae0dac910843b04773da4500422b83920eb46c588b92442175467e93bb1af107260e481fd17e6032446c86671832318c115947e839307f460c81c904570f5c28c41c9989a283c63141298b6a04a427c81c8843b002c10e822b1d0908c6910836b1a661ce46da422ba4420eb469f836b0e7236fa10ec00b01af07f4630400b80161ca41b592211172035c5eb8b7d17b22db429f8bb481af22e4910836b0e52035c910821d170a2f9c5de853f16e908762ea821d075208ac1188a0f277621847c38b6484632e4c2718b7284572e242718b68843b2e0c5bc838116c5035e5f28b811b7e08ac5b8400b97822cf4394821d16f6002c5e4883d16aa13cc2dc85f50b1e0324105830711b23294480801113aa035c5c5400b978a2f242eb83d500162daa10ecb7b178e2ec41ea851d1789083e18080ad10a1083603c94a6841716e432e40dd825213e446e886110d61e4c3a480dd244d08260038c9d19de144c670420584b60a3c1028a2308e64baa102c47f2a65080e0039399197107fe0038e2283f304cc0bd81c083db48240f3917e83ab1f241e3933703b6227433f41c98da6146a0bfc3d1096d05f644d88dd211e38020bcc0071b0d05be0038e6c82db001c66c416b800e1c9c6fa414f800e36f2096c67313cd04460038c5e80eb001c03a40dd8b5a1b4c25484ab0a361b5a069c6710cde32c2061c0071cfd002e34c800b0e2d02660038d3c80eb089c65440558e5237e201ec1172a9500ee0038e80804737d4003c0070416083404c8a63004600ec04c8007041a0814460803d02da08ec53a403d80460264003820d040a05fc01d8055007a03440118099000e08345558b09152e0bcc1c7932b160d015604c8991000d00f61078099000e0834587402380760264003820d040a0fec2f380d3150e070c460820f018e17dc0688a750246015401e400b90f61f1414340078016026400382090046034c0be40238132001c0e9829a8017001c10480991556008c04c80070412034c0618b092a22002c0e981d5038a2124439807515ae269454f407580460264003820900ea030c0e981d5077607141a98a968187001c10480991556037418583bd06d200ec064800b0132001c10481d303aa0a5403a83bb0dda07141f0884910e6218ca3f88dd0cce555415884d904d23c9c1c295570645008e04c800703a605bc04c800703a6030c66181ff041229cc06e800b03aa0a5401d8075082221cc431947f11ba201c3338a810046555427d85bf1159030e00381ff04120264539800b03a6075401d8075077616a40b5816f1502104406188731346218c3a1400b80160264003820903a626e40698b212a222b6c57683e9156e075403a83bb038a2cac3538353142e2a8c185812d17a9030e2e781c880eb001c04c820903a6030c03a860901a60f243958b1e8187001c04c820901860374069800b06d2) (ReplayFast.packedGroup 6 0x230422545ef89f6140c0ab45e982d203b40bb82cd0bd205e42f781c9043e54440b78659084517be10380228bd325742ea45c7860615a617f83548993171c1aa82fb0a49109607c925087d3013c33640ed8b5205dc2b48609102a0da44aa944901d907c61e782870a62109483f838081db15a42f4802d0b5203b408684f7020a132430483e903e211042d345698b520fa42f4802d0b4e15a435385ef0bf64adc96681f100c24b1c240847b21aa03e496045ef8d4e15a401685ef0bf70be404c45efa59a11a496345ed840e14c22f5c0ab029d17a61b685a88bcf081c16644ef87b613bc10383828bab008c16685d3840e07222e8c2fb05e2173e10385188b8f0bd418082dc86cf4c3c35d930a82ef0d9c2d385c711ce1c9ca2a817724a2039464f862f0b9d051692880e50eb217e40a2813f0499173e1b78563005a17022e3c37106ce16a624b872e86cf0d9c2d485cb0ba250942e781012316171a2e7c5cb0b9d174607d85cf8ec2171a2e5d50d287203ec2c2940e8b530d9c45c85c90b52023c21c922125f238e42d384bd05f61c9435385cf0b96495ca8687d71235172e2e592b122b2116c07c92ba8b9f4ab49388699047e370a2e5c46f08ba4abc93992b701f20b048af45c990361b6c2e3c36f001516a62d38367097a0bec2d488b90c724be49108a1d27960a7c93645c19dce1704958848125651706235846d25850d9e39288b906ce1cb425e9221044a1a9c2d487291bf21a34069932c86cf22e439285a70b521cb425e8225172e4be42e08843108a4cfc4318de30e5237e41b3908f0f5a04d45bb45c18b4e16a439684bd044a170436085c70cde01522e3c72d1bc5170626f8de286cf378c26f866f0d82211443187ad06ce2e7a2dfc8b90895169e2d381fe815719c41dc83d1015516ce31c85df0b7a1c6409f891b0f1916a632a85a78e5a376425e88b907a60bec3948e271c360ebc2d2c66f29e513e675688e8897b1cb4118d221097a34e42ef823109e650c2118c5a50896169c39284f9244207942d48d3b04621ca46a08a0f10c24cfc11d821f0b7d16a69108d428a2b177c21e44f9a442345c2d284bd09f2488422588e1155913e691084f9040e34e4910857116d513e6a1e8d38897b169425e84f90a2a16a422545158a2a169c91085be8a2b12f427c9511244212fc3948d091a8220ac67e44f9a44234ea25ec7250b4e16cc27c85a524422aac6a185530cb212f467e8d090a2a16fe1038b6a8b6748840f285b30462350427988fa8b67169c9108d430b4a1284225855309f212f49108d411a120fbc103876b16d516a62dc84f32875169e9108d168b4b1c949108d431172169497c92211a1248842d385b31a76221409a8b6b19fa0c4482485a88b6748843968d1725f208ec4398863141e16a63948d408b4f48842d386db10361cb41b7800b1a2d169e9108d388b4b079411845a38ce205b22cec66f1991163e2d683228b1302ec0e445819b120eb42c083c4817b02f4176457f8612026228bd34128fd12ae3018ff08947128c64986771a65128e338866f1915107e4a9841f0ce6145a20fc9af1ccd0efe5a98671177509ee4ca8bf10ce2315a110c9d718a907865ae89b1177106760b181651861036e8b381e723d502ee05d80db07d2178c0fa818b1f2201841df891b0bfe01040ce81e0817709ec1df83e901b6178c0fa80bb03c216240ed818b00c220e4110844b0ff2544430581cb0c1212fc48d830b0972013c48e86070e4e15ac7d681710c9606dc85b427b87d2036c2f181f503160184020891a84f3468c0d890d2833b161406d82210bc61fe4a88860b077e1574346836d203625b4463404180860104ab640db86d2163c0ce947b10fe03a438c80da833b163c05a80bf13a64e0c305849703ee036c7e092510b06520c08a81b9033a01ec13c810106da2cfc2ae868d118d09e624b810d06121a9c2b5855d0d1a4a7c2b2814e81b74e0c225858f016a02fc4e9860b01da03a407a80db01e2246c2bf82790c0a10fc3938495040a15ac20f827b09561c54251458f87d20efc0ed81e10b063f040fa80e5002a04fc4aa457f87d20efc0e5857f1f8207d408d8015074a1624a41457f87d20efc2c185911246520a2bbc0b906e503061e083a50e6625ac06085768afb0b7411f84a88af3241c49486b70d7e4cb21f0c29b08120f843d683f2882708e4209457787123e0a142c1bd050915d61d794028ae711d49be87c6800f001c77e456f800e42422b5c007211915a600385fa8acb001c4e84563800e300a016c0070059125e00384968897001c22544e5800e139202fc00700bd15860038ee88abb001c676455b800e41ea2abc0071f6515560038eca8aa3001c79a454f800e3afa29fc0071b8d14f60038a848a63001c54e4525800e324228dc007181914660038ab08a03001c6ab44fd800e2902277c00717bd13b60038e4689d7001c2b244e7800e15a2271c00709d51386003856289bb001c2b544d7800e343a26ac0071721131e0038d608983001c6d944ab800e36aa254c0071b41129e0038dd0894b001c6e944a3800e38b224dc0071ca112660038c68891f001c58a4489800e3712224c0071bfd10ee0038d46885b001c7484429800e3a4a212c00719c9108e0038e74883f001c7194417800e31c2208c0071c0d084600382108427001c1094409800e))))) (q (q (q (ReplayFast.packedGroup 6 0x144029800f04a22e5c0148307061616442c985dd0bb61edc01982a5101a0a440be8292852300a40cd805706b60a42149c293215606b487c4293835606dc8e78265240105f620e8201044900ce07e817d11b20a8414985db00660c1c3db85dd0b26164402a805100a605440078b9700520c2c40683a508ae0fe41ac8653054506a63378de282fb1ca40078307172e00a418582ef042505462c2913a80ab0c1c02987250d4e1ca40d4815101fa023407b8943008e003c1288b9700520c2c1778373053a473415384851852194c1908269054605f402a42a38c52236214ec047053a16142db85b9289a30a421c429d808e17d42c68527289a30a421c827393aa236212bc17d04d201566fb8b9b03f6015461c4213aaa605f45cd41a982a203f4029808d01ee250c007830706161c941b286a707f238e4109829d120a21040d442138782011ca43833f05660c6418d87370c6230a403988cb05bd0546029800f04a200a4183830b109a05441e0872501be0d94a1d85db07f216142c589050a8a0cfc03e93a482a3213426c837301e70d74094405389e613d414f8101020609445cb802900a6213402885072392147c16f85b70c0a17c4018858705660e341e0859f02a2007c22a405389e613d40808103001e09445cb8029060e014c16f8603087216dc579829f0be200c40798ef7025103ce28f94330b0e22d2029c29f00a202cc4928128801f00a40e685df00a6040407d84f309ea216c0f99425053e0e4c10983ef09a22bcc2db800f12aa13ec1af94ac80a7177c5cb802900a650c42fa825700a2303c265936b01e607d212bc3070bbe014c128827307820d9419f839103ea216ca52825684e7177c029825100520c2c1b983ef03ea216c1ae825781ee04a2079c0f30425014e31a80532832503a128c0290b7e0c2c0148a44847714cc29a920a84270e1c79d41a18bb24eea0c3c273040e07ec62141839bca36646f787151bcd05f62258269040e08041d78b3b166210345a2415b977a2ed45d98715171104a6438948c800b25ac002402986de00a206ec1fd18c501563d68861267e30ec68b94e11bf500a60c1815b093a00a427a8b9700aa0c1c18582ef0e4a1ca406e852f0bb625241b5943b28fa1684094917b02fa0684603417d8b4205f42948c6282fb0ebc411817d0a26500c62d866f29c2395a0bec3af280619bc6bc41298d4e11640d18df9044a04a4128823f252e139c401878b0426359c11f817d062224ac430412996ce346467c81871a09037624e8725172e0c1c18580b9044a08ec185849d0e522e5c05c8df9030601540948c3b1ace37c45cd80dd1bc504a611d80290616127427a8729172e02e46fc87250306023402a80c910824e443338419025230ec6b38df1173623d42d78646825335cc7028ba70252237211dc30b093a2e5c05c8df28307056c24e8029172e0154183830b25f222e443e85850b761c941b79439007e37e46f9818311364db440f418397361eb4430933f047637ea0adc49d00522e5c185815b10fa1614a1c836f007e37da06ec5d701b9056e1858df7093a2e5c0c1402980520c2c6fb836f061600a41158b970172172c0c14029805200b43da815b02ee083a0adc0290616008a014c3ff0caa0c1c0bb83ff005201540ad82a30e4a1a9c99190fd0a2e11ac979930b0f0e3b5c932825725350a8e392841c82b70ffc5cb82ef05460ecc26f815b0e5214a60fe8bc682b70ebc0ad44df85462e5c26f87250d3207f45e444df85460c1c5cb81a087670a8c183802900aa05dc1d98b9709bd145e23a847721f9137e0bb952a85470c1c014805502ee0ecc1858de3172e0c2c1ff82ef1736195439482a31bf10ffe0bb89a2876713cc0648841287e041c61b89d48547137c3378516826f155416e83df07c5047e0fe81c880ab00a4183830b023e05240a38137028600b40dd859900aa51f427980c9108250fc2ee85db0f6e041c14e842701720dac3b394e9291a268c151822587fe089469042a3904a286a02ac11f0292050c1858529017237dc08f8149028600b40dd8147026e1664294830b017230ec08f8149028600b40dd8147026e1664294805507660bbc185830701721c942e482250d4e00a41b5872904a237e411f866f0c2619546ec84f50926041c76b82a3253d184e3618dfa8b930c2c05c8de287670c2c08f8143029214a405c83070616345a02ac30b023e050c0a48529017200b42db830701f6345c185802d017217d42e685dd1bee378c6b38b9b1bf60ecc9dd80548b33246c9b54529823e06ec0a48899005906860fe8b6a830731840fe8bc4823f14a408f849d030610f208fc30b0a52047c008800d093a00a40e0859906d655440d0459982ee17246fb4587873e2602294c5b70939047e24e811f03071634293411f8a4e0dbc01481c1023a50c408080fb0b2a250c010807b030607dc27d859928fa18440f1830706160bbc05c811f1bf21c946ec83f91bc614a40028af3118e02c437e866f1b12310c70b8da3107a161a308c729092d182e2db84ff0a4d00a60df80288b0f382468d8e0d09be4c42014c0fd01ee040c24e8059061600a2046c587285100a604a808f01120dbc0de80290bfa02e492b808c8bfb19fca1d408d9bb2023461d449d86de00b2138c271016e029c24e893e8197022404780ff01f2032c64f45fba8ce) (ReplayFast.packedGroup 6 0x30403d835101ae31340fe8de281af04b439684330dea0fd478989c904de0014171822f05a60f0413880c100f60d4406b80dd1bf1035e096872d08661bd41fa8f13139209bc00282e3045e0b4c1e08271018201ec1a88f9901ae19bc015889526c6554a06bc0d71bed04b621986f507ea3c4c4e4826f000a0b8c11782d3078209c4060807b06a20a841b6812d00450a8621986f507ea3c4c4e4822f05a6189434e89cd0391030634280c0853b135411f82f0852f0ebc1dc835480eb01d426342938ade0f12148c55d0d3d0a3e04a845300c90a1650c84528427468435c91a280ef06b48f4405381120a12007c00f00ee014c10990e484b32bc49154257a59e1acc96b4253879e52e41e54251844e4592126c30905d20324008840683af4b2c35792cc831736241138bfa828b0f241c1853113de0ea2092c3ed25a903b61f68934819f00bc14d4087876e0f6c224882b095100fe37786ed051500ee8909107223e446c2878572805f049401d8207059a0dbc017403b839200bc0b488c1114e00ec2d685b1093500ee0178169031600ec07684c9007e0f4c04385eb075e125c5aa88c10aba53cc1ba4087805e062c01d8497019e021c5aa40cf83ae05a4338803f07a60ebc01d80ed0316132414b8693019e1c0c51f8860819f125c01d8297056a00bc4ae80ed031605a42d6850506461d8c26780cf09a613c42f4403f82d200bc0c580ed0076125c292803f05e2230417985b10156135c043c95d0e5d00fe076818b0a4a05a424680ed005e153c1b185ce805f00ec076818b0992125c016802f007e0514298852506aa0f4c103820916aa0e5c1c780e501d21574346812f010e468a0a2c03b004605140b48671007e00ec01780ed03161324108951104a2131c05585ad0b620f1412683ca84a354442a783b903a6500c28985b108760bcc126c57102bd05160b48671007e00ec076818b09920f7428c81d3079100fe017803b092e17e4397402f82d200fc01d80ed03161324017824d028a084416e83b7031e0cca108c671040e0bc419281d387a609ac1ab8970828b14641c283dd07a61232017c169007e19c401781d7007603b40c584c9092e1d7c2fb94550cda255414b80cf028a0b3201fc02f03ae00ec076818b0992125c292835507a600fc4678208807f0d5401f85ed16a900be01d84970e5e00ec076818b0992125c2ae868d005e05160168087234619b402190d3036e4b12043c02d03664b12017c49703161a342ae802d007603b426481e5089605dc04a824d08b2434c0e982110f161d4439783f70bca3c140a2945512be3e4412991a3256a49ec017806b010d08b61e08005045a2854155418b8316075e01d85a88317075c0028497039a1bd41fb825104ae515425d83c7018a09640c584bf123a181c662425783ae00ec12b844b0bf209de1b7824c84af05a407681d7024a068c128854f0ba214141d794030cde081c1934251824a075c07681691e0a112c1288257056a0014a2a83e5078e03140c4876c84af081c12b425987d20f9212bc3af0a0a0bc419382fb147909460eb8497052e1a6c076945c83af00ec01180050192075c2f380d10391075e4808176824b00ec01140ed8076125c317872e8077125c061803b0e4e0da4076827702d900ee05d803b039103b62c4803b01321a9c2b5816d029e001417c84b90aca49f201dc03b01da053a01dc125013200ec92880d5247a1e845ac403b813209ac17a83bb0ad600ec162923c824b1824317842324a600ea076c80710d61d242da83bb04a215fc04c83610c5e2054324817901da0624166812505d2075c05684ec84a35444211880710c24cfc7b487270075092e04a84f5021d084e03b846521e9082e0009543241a42f203bc00f00a611ec23190e680a711fc23e8466805316b4a03400f8c7a526c240846b25f90016007802d078200a41858005055e112c011820102210016007802d0782125c014830706160bbc1058c0524a2515406a80e501d2057412584ef000a0f7428c83af0eea0d941d54005860e082c007802d0616494407481cd07ee039400283c1180a092c1b2807704b20b54a4681290cda014424a828f00a5082e007830b0b5106462e98022801f00a4183830b172e094400780330e4a08941038bc5097a1a645e4400f8e4a003a0c1c4f30415003e00785df04a22e5c014830b0065056e0fd8b9a80ab2ec40fd8207187100ceaa98b3d04022e6a007c3070d4e003c128803300aa4ba4081815a80ab00cc18386a7001e094402a815ba1c206dc977405589b600cc18386a7001e09445cb830b02b60154029415b81ee03f401983070d4e003c128808d25de250c0d981ad185246b408a91f280ab4bcc23d92ee806700cc08183070d4e09445cb802900aa4c5c0d981ad286246dc67a91fe80ab0c1c3538251172e0c2c02a805308de11c49914055806603dc07e8103060e1a9c0078251172e00a418582ef087a0244046947d0e52250c614821326d606240c88ea70d3601540c1820702b5015625684af226d00ce18386a7001e09445cb830b0066136c02a849500a50156237847321f100ce18382510d4e00cc87981b7262d00ce18386a704a22e5c18584f50066014e4d185a7175e081c6ef40338a2e43e423c9322801f09445cb8029060e0c2c177800f00a600cc2fa947d0b761c9412b403380aa)) (q (ReplayFast.packedGroup 6 0xe842c3416b89e650fa0b4c6111399057e2388f948257420c27c4127826616ca05cc3fb017104263b4815e81db08c40174087818a085a028c4bd005d00a60028684804f16f442b8043103900962e0824c800f1c94003401388de0932003c7270542004c0e1836b0e4e004c15081c30e4e008c003805106960a840098169045600a401281fd004d00962aa8025081100a6014817880a31c9c014801302d208ac150802302f20c5c2aa851c804f009c084402583fa0092013c18f07e100962958322802705a4003949f0d2608ac34e83f50542125c014802d0e4e004c012802704da0a5c028855d010e02fc047813f021e077426d85a1014e15a49a140a7852e08ac2aa8a530631021e014802d000e0fd400987270542527c34e8169004a009c02885e10dea021c05380e70cc62724440867f11ad029e171839904ea0afc0448f2b05d5021e2f08f45125d014606380cd0bee1d04099838b139207aa013c22b092e009c02880d11399014602881790aaa021c1c084b70911021e415816e80a30f24298848f02fe0eaa013c08707b900962f08f15289e23dc9d5861e802705a40038029005a1c9c1b5802507ba0edc0138449293e187c13a80e7014e1784a27818d0025009e36988dd024e42ec433830f0f5628441638354804b00a40168007014e0dac115949f0d3a17847a283f50542125c01388e3004a01442fb893b0aba1a3422585ff03b607741c585850026151407393b318520c0c13c40a7832a03ac12380ec80a3014447b87ee80a3465424b802d00a2152c2a493b30a0617bc174842f0d1a18da028c18d06ba014401089c92941014624b804300a218dc34682e90faa077a009c5ff020a042c49b94770a8a029c2c28c290d460772003c497018604ac014802d0bc2004c38e8007078e031445588c90b0a24c2003c029042208ac0ea82a102d6001c10482fb03fa0c942898322841307f41784013805204ac0098211044605ac1508727041108a62d685b5064508261c983af000e00b42b1875d07fa08243df8863062e0324070866722ae51fc2c7422380260dac0a742118052004c1b5816b0e4e3c541088209029d0846009832d1e2a0a843938316841308bc1158a0f10da1f1417d829902f107561508110831f0a8401483eb06221264355904902460754204401382d60ebc15080070052063c1f5853d0a3608ac17d820727d6144c20487bf0932218c0098a0f07e5063e39382a1025605ac0e1820101a2112a095c2a1092e00a4393818f06d604dc10482f7033e04ac28082290a4a500c338822a825700a424b8209033e0bdc39382a1031e0dac09b85e10dea0ff43df886302da08441d6825302561602108c26b0e4e0a841b5813700520ff43de8949092e00b4108829b0aa2129c0e38fc3222908460e9822a84131c9c150818f06d604dc24b802907b612a41f182dd06aa0edc0e38311044608aa0c7c2a1092e00a4393830b128a1a4c11580c30ac60a5c10483e305ba0d541db820307be063c338826b130a0ccca6783d9002623742244209845600a404c82090792074c29842098542001c393829707fa1efc431822b092e00a410483cf04a61604009821084131c9c14b83fd0f7e218c50784970052074c103820916aa004c1ba430b80521c9c1b942f785fa0bdc292402986ca0dbc39284970e4e08ac017830b0aaa030c1d7830d07863f3c157844b04020c0c24c802907e50c661158a0f0aba1cf424d430d8e4a08ac017872706de070a185c72502d50a0661b828102a50c26002830c860f157c126412b89f623dca27817b0255026e04d85350a6647b211dc23b240214e499342f3a3c2026c29b92b885ab47e498185372619088613d822083af15e449481d712521acc35c92d080ff194403f85db272d0b4e27d94770b3d06660378f7b10ba0662162c9c905cd046608c811d056907fe81581fe856b07040ff42b3836206cc87c42ab898a11540528104835706ac0db81ad215506ae90281ab21f10a0600f801901dd08161028495049909fe2ca85031286008213ec19b0ac247a201ac03504fa444c13f912c84fb09f41409248810b0214126400f8926003c12642a788820932149c41b0499074e33881d284af13eca56424d9346169c712421388a2005c00c890883ff2134225415d987e07ec5cf414582ba05141ae94b3115e003c0ff85db02a225b20cbd551087105160ae835d00f606f41538fe1093e180c0cb896d0b06176c2f19445274647343dc814506da149c21f88010385051630183730472520c0a28527129905160168497202e0934255822b0c2e24a42bc814504ae084c2888292832f0d7403d815d054e06f408e8609032d09c601781c282bb530c0ae82ab092609c42d382ab092609c44d1415d82ba1c94115415d8556124c138835d047a057471a8dad069e38fa155c35d037a0a9c0cd82a3a4420a86017822a84e30d7422c86f9001d08be16e82f1017207f42fc851a845316d417885ad0b6210ec3b482f284470be41da86ed04d6089c9e0412d9f5a190c32581e7238904969c780e081bb08a436886750445035e0bc822702d90306169822f07ea10cc37a8f131392189434e89cd04de00141e0827101820494096872d01ae2ec45cd8bc5178e2e2c1d783d10606169206bc12d0e5a10cc37a83f51e262724137800505c608bc16983c104e2) (q (ReplayFast.packedGroup 6 0xbc49bd830c843700ec914848510aa489210cc03b09ea00ec03284872452125c27880f901fe112c115802f035a06cc8e39187022a0c7c614947712860a42101c1ad238d07d60d99186807748a401d9225047648aa0f5c04703e900ee0f5922924ae114c9158603053200ec91188990a9907ae0f58001126e48bc914922b0532488c285922d0d5a08aa01dc1eb000224dc91792290532488c285922d0d5a00ec11541f585be180c229403b83d60004279852d245248ac14c9223007646220f5c2032451079e0db922883cb4fd418741c78a1a236c9bd82f0837f2bc427241bd86b60cda0cbd2570ece0432090c20107e500fe09080051992044c07687d9032e00b4177870f0aea1efc3e085ad270e1ea43a3803f1c8616f40a88527145235e20cbc02d05de229c2fd814f8aea16b41008c5a8243044c15b8308823f21f40bb41138e5a00b206ec2db020d033e06780dd057a0ae48ef40dda27a0aec8a040cfa3b247ac160913e814f23dc9d9406d880a3eb40db81ad0c96429201fc4db09ea06f2016c02d06ca00fc03680a705420f8a053c00500da029c08985ad023e0bbc11580a7092e00bc13d85550ae9029e24b80cf045501b601f8023007e001408f84970226030c0f28509092e029a01fc11f092e00142bf822b005e04840a74037832e0ee4135803f07be071c2d5818f147252e44c2881309fa129406e8861299e00dc3d0821b0f661a5c0364197894e2ce4145418f8f2e1e7499f886929c252e4145414f8456063c1f083f308120df46558868824300140b68113000a125c08f855d01860bbc2bf826b045616b41dc870310d21e7440988f1006e071c37683df10c21ecc3d0821901ba533c34a8697029e01b65ac8313062a01b208fc497018608ac08f8671000a05b208fc1bf023e00140cb8121005e044c2d6870310c24cfc0f3835506fa5384393828683cf06fc08f802f03ce155c1ef872707c5079e08f8197000a04840df8113004616b438182b70e4e15aca6741bf832e00bc107411f823e00bc088411f837e065c08f41bf8afe008a0dec2c70d91065e460802c82430eec1dc8b54822700b41b78197045600bc089822b005e04820cbc36d005905560178497085a0d4c24c84290772068451c849b270608a2089c113091d048601688a70385044e2248201093102b61c9905701c101961b8800a8077011c0cb400b8c2201641b5806504a60dbc01d800b012a04840fa81bd037e37e40568151019628b403882c702aa044c92b8194822735ac188811282ab23f450f8d9e82272e7c8248dfc8197385c7048d89188620f46d140ad80b20dac032825306de00ec005808f012a04840fa81bd037e03fc07c81132a7e182c64f80cb0dba378c6fb82250d4e02b45cd411381f203fc0818df900e2044c0f5815501a60b1c0f341eb824a09bc0f541e7a4ae08fc173886f032a1d940f3423f9ee6065434d81e7a9c630fa089d257020637e471c86a71bee08946f1866f03ce4da4163824102e2084408941e78c2e4cb414c92f6815b37e4337868d196602b489b41559c922f146c48cbb0f023802032c72500b100ee0038059037a17f40328121012a01640df808f032e176c04481f5037a040c07c87d5274e2fac146867f129e032c01d8be9083a0bdc95682992599036e1e082b0807706f402c80950bfa03e407f8103193e04840df808f032e14bc044825303460a342a5828f01960b743ea860302aa08dc01d80db044a05c40f6829904c6097490840db83fa15b201dc23f0076036c11281fd16aa3f2c14181e723d10bde20e83090d4e2fa496342dd93921b72090c1f504a601640de809528fa176c92b812105ba0dbc05c42dda8fa176c61f8c43058e0652090c05928fa176c2ee858d0112023c04a85b904a606f40df836b06de15dc2938273024236246d18e09107a385a139c27302d5048626780f101fa04841c883991eee1a9c11282c703d9099e95492b304224b0a12ad2a704764a8a129c05900a706fc2de93370712215c07f80b502a2014a0fac059037a06fc2ef81f507224dac04780f912360544090412587260e1c092405986d60dc402c4241a5664a2c12a924680eb05c438381db0026044a02cc07500b2008c1b780b9000e16a2089d2872552095491d407580460dbc03a8497037a06fc18d819f022609041e783ad05fa0ff43df886304a617dc0fe8324848306f404a807506de044c016876f02da089c17e823fa452471c0f3914501f20004101c1db2455044e151811080eb06f40df81a306de38e424b876f005a080c18d82f7047e129c03a84d7098e48a48c391c7241e044c12082670a5e05cc3b887ff0a2613aa133d48b0a7d08fe17b819f04ce0f3c292823f232e483c195927e84cf0c6c1338227075a0dec376823f04d647647df83fd068a1ef2133d1c7241e0d1c919420389520d5416e820304cd0c6e2aa94550ab50c6622c8656862f1164273430f88b2138a186c45908410c2e22c84e085e3116426e42eb88b2111a174c45908890b5622c8442849b11dc12642c78caa093215fc47904990a6623a824c852f11c412642758ab2093212cc46d0499091e235824c847711a4126423188ca0932117c4630499088e230824c842f117c126421188ba0932104c45b0499077e240824c83b711ec126419584760b520c7c0bb022105fe857825882df) (ReplayFast.packedGroup 6 0x23649c387a90cce1bfa05ec00503ea2fcc177802d000a1bec044819f06ee031c08080bd11b1040600581f518b6196460c40bd800a1bec255802d0e820e2c1c385bd09e64f142fb81f505de053409d93a9183230ac0e98c07139602f2055c01d03ea044c002802d0c2202ac5f78b371bf216f44608859187204049e28c4714920d9461340ab803a07d4177836502360ebc05588a700362cd41bb8b488157184400581f5000a00b41778c5b0b5a02ac460872504420ce40a740ab968a2d540558b34823714bc0fa80df06ca18440058005168e30cc46088a702ca08843468c5b0aa6480a06ecc6f001d023e227800e803b002c0fa8113040e30ea00dc7250059002e00d802d001603743928b11011e0f5c27980c710822c3433385f7024617ec0028a97003a2afa06ec1f5003629fc00d8a6303fa023e0898ae100370dbc00d408983ea044c61d401b805a002c2798113003602541bf8309011217dc0638133139228da044c01b012a00b42798495084e00b400d947d0b22164c04a85b909e650ec1bf81130612001439483cd011228dc24a941b017237e4046935b0e4a07d4047861b0172044c01687291bf202540fa8005001e530c2a180cb0416231c35786710d7232dc6518bef197e4a6c998834315ed023e0e0836b27f2032c0079495294e082c46386af0ce21ae40f68bee81130b3c16b89c9074a248c08d81c0803700b427981510226006c07b80fd011e0224184827313b207bc516401b805a16e4279943b003602e439281f502260014102800f0dbe4e9c3b38107099a080c18480dd01961ca46fc8671196e328c5f78c97107a32fa101c00f274e231a005c44b06d6002a07dc2a715e6094a06ec7772312490a029d2ef25c2091c870400b805a112c00580dd09ea040407d8052832719cc3a64053805a215c8c5838b074e0e1c9bb94fd0a0e014c08983090e4a001434681f505de0914153822903ca088420f93a707a20bb434983fd2672533206ec44b005a002c02985fb0b7a07d400282ef287605442fa85dd060a064c394868d040a003ca1b843f00fe180c9cb807d0382048c463822903ca0884031841f07a220f40cf83fd06221d3412887be8017112c06e800b005a13d4a1d85bb02a20254002868d040608dc24a8215118d002e016872901ba112c016800b04ab176caa884fb03761522005c1130016001434682550406091212ac11300160014346843905a2003430193b30406094e12982550476096487b4255a1d2077c98242378bb625b206ec44b01ba0864016823704aa2334002868d020607d4089836f0aee07941298725058e032a12ac005046e1a34089810306de15dc0f2824484a743ec9908247261108de0fa8065032608140078c1d05bd037622582370c0600b427a8095000a03740074237822607d401684f5012a064c002823706de1ca4346857709260794a4a88c68327064c46a820481bb4e5ca5780dc848b091487b90df053243ea122c24525da077c9784245857e093499042418ce2167211fce4924be3a0a101c1f5000a080a114cdbf0c5a36ba10dc21b21d243dc10890de8437086c976824725bd086e126822326090866394802c841f05fc978420383ca078611081fd03c107d615181130611079e302843108a907860f08b550ce60efa0f2c113000a034e6fc80d3197619c41648e48837f316c0fd8201173906f68418071021d06be01185d51e0a083a0bfc29904224c220b9c1fb0221045e30a81170af5059e39682cc803b0ca400e415fa19e088c95340d7848e0844864409f84ce01a612a821705324ac2030cb1d1536017e17f82270001016e06b800080af55b4aaf81568077191435b803a807302842618454800730dc16f4001800242b4914922b03be015c9128039238e06bca4583170ffe20243b88755000242b4914922b03be016c0d789eb1f5a000ca4a8341291605ca02bc001215a00e48e39229035e017c919403b83ca0ba201cc001215a48a47d68039246652cc02f9224807300040f390ac800348a401d821900ae00e4242922b244a18fc03083410002471c0a2920f246601ac17587db0fda55ac36592308003027c01d8039090a4894915863f00ae0864000922900d21f6c3ee93b710660c2c91885090c46253418c86310d7248b204fc4a102be01841a0803b00721214912922b0c7e015c10c8001028a483c919806b05d606fc3ed87df0fda1e5437282450e160adc353406180c248a40fa8061034600e4023803b090a24b47cb809f02be01bc0dc93a32866507c2f185c305a5057e03082032451027e0309229040601840d1803b00721214912922b0c7e015c10c922900de05140dc93a3022a483c03582eb0fb64edc1858509097e4ffa030c03b00721214912922b0c7e015c91483170ffe4fa416a4039843200ec914892d1f2e00e4887808b012a03c4004815f035a06cc8e39187028a04549078c290bfe12cc04f8fc7037a50f49d189f700c215f4103829c82bf112c12d82cc807300ec10c848b01520864085803b012a022c9149223007200042578229230e010c02b922b1f4a057c3e7817f0d724edc106864d245a0c5c9d4945d035a19b44e491c7031a4e8a02bc219000200ec914852f0012024404a80f1221e086c9118039095e08a48c38057238e14d491294c3041a48ac907817f0c82059a114c50f0366)))) (q (q (ReplayFast.packedGroup 6 0x201bc2a100460da400081a300b6125c9c1868d000a00dc13e822b0e4e0db417f81f0806f125c01193830d1a00141b4805b0002068c1b68349006e0164020806102e206b40d98095283e4714903826323d10256002919d234609748df40618002068ca4a8f2f29aa507ca41405980b60a8402c88c711a23cba02cc05b0002001413c8c6704c610aa01bc0370046125c002836d06924e0c346805b054227142e184fb268a03ac2918059021a13dc241854b11a2231a02cc07300de152a011c0590045016e24b80c30b4608aa01bc05900460004150810901320da49c1816d04561c9c0ea803709822ce414a403783aa125c115816d0e4e0da401b84a700c2129201bc005092e4e0c2ae868d045605b417a872706d200040d182a1031e05848f4944500b6229c01b815480b708ac17a826b0002068c24b812301520a2440983b107590166150811104020006166813900020344066884b01ba03f4002823300b5000602c8497024a1a342ae809501ba08ac00280fd2596434c30b92d3058e09940e38001042a4aaa092c095027203743da80c511561f242c18005024a1c742d440958272001424b809504da1ed41e380c511921f2477c860d0825025606e822b000a125c2ae868d01fa4b2c163809506de434c132825f000249ec1b58334827304e4166837104ed04e600385a901bb0dc416640c1818216a206bc0dd0272035c951413981ba035c12690ca8267001408640e9892e0f74074841082430a8409041278b620b0c115411b800a011c08d4123aada557ca0f411b809a043a089c5c301fe53f40ee814d012d04260b981c8820f09bc45182e28207001416240ed81da004c14c92bc81db4a940ed92a881d311241db865907b502ee1008c5b082e19641f5409ba54e233495840878e4e1c942b1405780ae0a8203dc09b05e5015e02b800509e6031c3a081090ebe17dc08783870d22010c30c405780ae0a842ef85bd024e215c99b80bf016a07dc15440578542015c22581c50272052c002801d097e246c2cc80ab033201ec08684f504ea0cf485f40778426183c2274057889602ec02b82a10bbe16f403b808726ee215c3c680e901ca04bc1b99511015603b46c4823f1cde239474140ed85f203b2043c0bb054202fc205837280ef02ec1508077081e0dca03bc2a101760dcca1280e5070e22fc0029511043e1c4c0c480bf004e043c27a87670049015e5cb82a0805f01dc017864f093d00be07f893700ee01bc0818095012213d4278844b00ae08ac017800525964c8404381b3237e4e8ca11840329aa0d844454057812a13c422584f5045600bc048806f126e03fc07c800500ae4b140d991a3022a4e8ca118c2929aa51dc19781c306c21b5202bc22b005e021c12e92950366467408a93a306c2015ca194103926e03da03bc937020603dc327809509ea13c47b9844b06d2001404380772589040e07b809509e2112c0819207035a4c82081c0050206477412e91e8820706b4962825d25290406002810e810f08ac07e8563010e09c207ec5c7045503de07b817f041e08ec96f40f7a5da4c8410b930481bf0e1c93540dd82be4ac205ec5f311a502ae396801a80c30ee40d0401b9be6006c2798e4501560f5c73b801b09e616f4455872900c2064c5778e7881571c9473d401b803650c42ef858d286e02f458440618602335a00dc0050036031c2fb810f008609cc00d8005018e043c46085bd1156092c3b0877318ba08040308ac280371c947228e7b0e5239e42de88ab1cee1ca434687250ec2180440785cd000a283c430933f0e2e1a4c0eb400ba3160e1c2de81dd0bbe246c4528618800b001400d800b03ea02ac05ec20118b902ae00d8113000a37ca016c15d0402081c5a040058016068c0fa8113005a00142de8032811f02449ef40058432023c01685db000a51f405582411c9619cc66e40ab805a176c2fa8103000a0864a3e868d0016319c047802d0bb617d427a82c6811f044c6fb8219000e00b42ed81f5000a0bbca3e8e83011e320420f83d5020d023e1eb823f020d02269bb868c803b16f445e401b803a00b400d80fd10b2022200ec00500361844047868d001600740b1852f03ea02ac10081b703ca037c85440ab8036023c005801d02c614bc00286110d1a002c0fa80df240608040f2408f80362304044c00b034607d408980328037044c184800b003a086410081630a5e02ac04480bd01ba006c00581a3000a1a34255808f0e82031c2fb8141275203dc1c3838b029a51a417640dd805a14bc00581f50202037427a8275010a43da06ec1a3023606cc0db90a101ba42a208dc1a3240643dc0d891bb01bb04ec06e4101805a16f4297800b03ea03dc07e810310ae023409d88c3065e480c6148274817b00b433381e5018e2362047c02d000a1a3425584f3018e050404740898112044c6b340898226002c00e8219007e022432c800a8157002c00e8201003a002c089815a8113044c6f8403f840237e200ec01d03ea0864631401d803a07d459e86fb015607d400282ef011202f411081010e160f5c0838aef007d041e5778e48820307d400d8c64817b022401685bd0a5e002c0fa800505de13cc06385f7278a02f46128c8117fe074c32c8c1318b6272c1828621020d02f601685f70246031c00286fb0112067c17783d7017a336c6c483fd0f7e) (q (ReplayFast.packedGroup 6 0x1a340ae869b000e03fc03280f900de112c0cc80771f8e047413f8045045a02b49a381bf093e0c1c0b8411d823603e406280650cce00ac00f81990c22037c02d401f8212007c08e950301790316308811b02121a340ae8007018a019407c844b03e600ca062c6110236037c0848667000a00ac8e180c5017a04640958437056a147c011412b8c22152c06fc66700561a340ae869b08a6113c9d98077001a01f40ff81c106de037a08fc0330895046e30880050d361c2408d40ad870e02b208dc0a502362bca083c2d100e210e430184e9001d0296052811e81a7088410080d28207088c87c40e3a60e014c12690ea81c30d9c35a86b12611037634c8b6a81970a6435a92f681834a648be82c1265902c635f86bd2641029605881db014902c6058822f00264b72058c0b125c902e600981db25e212c489440b184224bf2052c11f04760a6496c4077828204e412b404f835e0274086404b801a10e4032818501ba000403c817f00324e9c00293f902ba01dc0278103009625a42e2404b8096091203bc00d0465013e0a080650032061406e800101821ba49fc815d0396003421c807902fe0dac03b890b1f56013a03bc401007e0fe2027c245000a4e9c025c611025a0882020c00100ca013c9d3800500961f5402093b302ba07dc0fc8f15019a17fc0cf816302aa0914069813f02063eb4936830300c7128c6ad404f800a032a020c04b00020504032836b000a4ecc30680cd00c605ec0c08541008201dc09c804f014a041418e803903a202f2052c74f0736029405e404f800a2fac073874f073a02f2025c00100ca00149d393b30c06033411c82350096013c08280e1066202c2020c18102f6000403e8065000a01049d393b30c06033411c82350096041407080b1820e30da020d3b30c060334168824500ee001c308804080ef0014515406380025254032800501ba02e4283824501be01240718007000a1844020806301a60a8c0bb80b124da24344f0404183c2034a01ec0b900020374095836f089e1834307845102fe003400c800504c228840ac86e9039603f40ae804100ee3bac09b8007007902e6032800101ba051c1228143029207ac05c8611000e37e40d48df6828f141c0f588cc825700040328005021a043c1028079013a07bc0de40df843a05640a081190a91032e0a781bd040902de12986170d761ac4985824721f90006308816d00ca008c14f800f000a07ec09581390212001c05b802b01f6094c46a8147086a0134a5687650d36127c3438105123a08b427d8661070e02e41728c37000237da05bc005025604e42b3829f0cce038c07a8067009a02dc0f380cb01ba147c290816f071a1faa065c0050cce037c0af80e3016e06ec5fe888103d202e401f8df90352032a0fdc00700ca1a34129816d01a608fc0bb81e082db0194011815d00ae05b40cf94fd1e2a0daca5b833b0156094c1108063045200fc41e841e83ef151c9bb41f597d207f417e8b5483e307c40fa931704764c020fac1db04624c1a0f8d323261608bc98d40c38532030a0f6d16305324572040cd891746020470040ed81da4b0a08fc11f25c64b6c11892ea823f047c97d82172625047e10482972605000608f8000817b02f4000400b8016000200dc01b000102ae0558000803b007400041eb84aa000203fc07f0001079612d8000804f009c0004199833200020eeca2d00010756139800083a717f400041c9901e00020e3c5fb000107162cc800082d705ac000415182a20002046c08d0001070e28a8000835f092c00041a7a8fa00020d0c8b90001060e0c18000833f14ec0004193908200020c8c8d90001063e446800082ff18e40004179848600020b9c7b7000105b6a33800082d350ec0004165a31600020b1d18f0001057e42d800082bb2e5c000415ba6d600020aac8570001053ea1e8000829b5094000414ba81e00020a0c5db000104e62db8000826f177400041278e420002092c5df0001048e27a8000824313cc00041178bea0002088c5f3000104262f8800081fb16f400040e98b72000202fc05f1619037603281c081a3034495382bf219d03460ef829921910336308869a818b197c15540c3800213cc002893703d64aac35692ac81330834086405f81320004225800511822e5c2dc8305152e017c55f40bb800213cc002810f021a003ca3e820500f2176c26694a703ad0266000844b1172059c5214061800216dc456405b834e000202cc001009218ec08a8199287a50ec2de93de808300042c8859b0746165c27a80bc807f1c94000403780e6529a011c491054d001e3968001806e010401183bd00020f9c1b4805b039603149c1803f2ad9000604c8497018600040ea8023270601840e440018046001c01b80010456075402c81c906d24fec05d83b5019a0684252882b0851033600084c11056126a05dc04102f101860fd8000807f045c0b44007808200dc00081a30542018439381af000e00fc9fd80bb01d100fe39380010542125c01f829a812b1934043c0c127650186393800103460dcc020c037008226241b6809500c200040d182a1000a125c3978007010e0d9406185610336479409b8395024e0482020c36d008103060028073049d02a60378104812b0db401b83c10002068c15082ae80c30db40608037806e016e0e48059800207ec0ea40418322) (ReplayFast.packedGroup 6 0x17c01a80f68017000c014812102460014082800b001a004406b801f0049004600080290242048c002801104c21d3c30686830081003600580030246001400686030c62004400b400d8002048409182d92a7e048409182d9000200a400282df001a024c02088cd0242002c0018123000a03cc02f801f00ee046c129400b8052001408281210246002c17080f300be008c02a81210cc60004091843510de3be44e48137039e0062011c00b0045009610d86b100a500060918001274e01840178121004a0b440148005004e4b2c89092a90022022493c92c3096a193407c806503da4b34142805f05820c1c696402780020184017812302420094168800300520014005861702120444018801104c218341a6803900ca017c0138fc7007a1ac40d991be807b06cc8e04039848a1ac4979824d21f900060308123024200941688003000a008c07b800100be00d601c8035000e184401e402f8246048401282d1003e048c024804d005e0912026c0030d76048c002800b00d101260018123000a012435686bb255a0a6430b40498006048c00280f7048a185c06580c2804b00fc4378603000604840918005003e004401280398c2e03dc04f86b10d76038410892f2804b01c400bc0b70049000e00b80030242048c01c8045808e0b7c01f886e8073000c0058123024200a400281050cc6005c079805f053e0b8404281291f5a192c0b88507025642ca01ac2a3084a1a9a00bc0390006002e01481230129000e090812300920a7c0018007000a0044079805f002e00d41518df7040e002c02b93d724da2dc2005c121024600a4023807100162f1201ac003002203cc02f812102460a7c0038029000a061c0ae8155008a4ddc0b2819f025e00f41c380d904a603e401a8cbb04022fea01ac253006a076411d813d018234fa00cc4ff0179002e0aa813b0015005e079805f0242048c0038029001a10e400b851f02aa061c0068019000a071448d80a8802f048c090800d0872005c16f81e701e6017c0038067021202f2024c003002200e600380290242048c000802300be03e402481230242000402f8007005200e40228186802300a409180868007000c09193a7024203343018001002200e416882d905be05e4023805c8073048c090800100be001c014806d01ed00460918003274e0484000805f0c06001c0148df700220b4401180f9040e05340b28bc48023048c9d38121000205e4008802305b20b7c7be82b4802304e40928121024603e40f980430332004416f883e8007001c0148123000a013415b803900be000c07c9159060e06b40678063009305346fb81650091018e037805f000e048c0c381130165000e02682b70072017c09080cd0c0600a40918005020a018c0e6800300f9018e32981210c1a00a400281050d06013415b803900be180c724812304c201041688089015a39ba020c14109f602f201cc121019a180c0038029024600140d1800100ca09842268105008204d40e38c3701de0b7c051808901b607d401c404d809a0484014800502460004130844d06de0102026c121019a180c00380290246017c02680f900c60a8c07580e700fa0b4448f818680fb001c0148123048a01b60c393770079018e07c8121019a180c00380290246347c0368245040e2dc40ae937700c501b607c81210246015616c829f0251013600282e71a7d00a608480288073001c6fb4029805203fc02680230072183409080a102460e74227807d0519014e07180530422040a025cdf70093081c5e2403d8242034c0ae8055030e19bc1344029807a017c0308029009a03fc07a8121024600141228023009246243bb8a2102b606ac003817d023e049c09640498246013407f8023274e048408c824500be03d400284fb0a82056c15a804902a6055c0ae82b527aa0cf403680d2807b01840148121024600f427d836f0096010201ec04d01fe008c090812323120dac01e40618242048c00f4029824602f40158667024602f40e5804d01fe0484002802300520b6c04d4029800a0e7c0918007071a072c0e680ff024200a4156807d023e524c2a480610439026e0ba808900464e9ca964067839a072c0c3404d824604848418005014e03cc02f80670c0a00e408e8109009a00c40ef8259036240d429091ae809b048c03381212106001405380f300be03fc02680fb023a180c302803901361aec14f812b026104b60ae80d28257001c091823b04ea06cc7618ec52132148409281410156061a08ec0ff0246048400280a72106019c302803901e6017c04290f51d9e3b440d9909f02121482053c0670c0a00e4301833b053e420c9d988cd028213ec05e81cb071a0e7c15682da8137026c86892c3048e029c959409b8832026c867823b2196029e9d988cd00fa0504a27409b83be096404d92b10282029a08dc6930c2e02dc35692b3048e4342079c1210246000206ec0dd1791006e00d802c81bf331c0f1868c81a3066448d831e8087230c0dc804307de06241bc40c5a5521adc97940b398b6080470040ad860e0a4c94282bb25dd022606892a925860934868405d81660ad2022c15d0111007e30886670236037c062801f008a000401180fb089601748e480f312a901de15991c1237a077c85140458cce00ac00f861101be01dc7568022803f199c002802b0236031400f86110212))) (q (ReplayFast.packedGroup 6 0x2408680eb021e0274001802302a2017c1b2800f040a06d426c8021002200540c694c502510046016801e8017001c000800d0046017c0058141039200ca005c02300be001c002800100120434075810f001a000c0cd800f040a06d442694af0c061834005818703ae02ec012400b800a0004086810f013a04bc00840098c22002c011805f001a001c00d80090006022c9cb860d0c06530c000808d004e001401781d7030e03f40ae88bd060a05c42a9818f0165002e011800303ca112c00081410392003400c4009800200240a8805a8013001c011805f0016005c001808b001a0004002801b003a03f40ae88bd060a122c0048155118601ec35f801280131844000800501e2506c00481d719b6089c6c4401d801a008c019400b802e001400e92b326161adc005800301160034011805f030e03f40ae88bd060a3624923818b044e080465d400b802e0074985800525661adc006802302ce0da40cd800b23f10076003800d003a230c011805f001a00040028033006a075c009401d8046005c015805f001a006c0018005003a00a48f3920923b601ac01d4029802e00a407e815d060a001401b40298046017c0068001000a061c0eb8029059600de29a8170803b008c02f80030116003400e8032805700dc003802300be000c04593cb0056003400d817d266214e41ae9208806f00dc003802300be00340cd8195003500de1b4800d0046017c00d8249093e065201ac0fd0bee037a018c001000a00dc04c402f8d0e060c344401f87da1f82009cc61040237da006c1a100ae0a8c00181c30046112c003803f002600340178031003e089417c80030046001401a401f8062015c01f8003002600bc011844b001a0a8c0e1800505f6007c01ad2c7035a06dc8f5808f21a9007e103801e8063015c009802f0046112c00682a3006a081c01f80070046112c002822505f200c201ac057007e004c01780230896001c00682a3000a007c01882fb173500c68d281b3258d00be011844b000e012a006c2a30019004e01f8012802f00bc00b81ad000600042458017005e001495d9313034a00c48d94017802e000401791fb0366460c001800523c6122c8fe8031854a189a00bc001000a051401892bb002e4a32018c02f036600c40008005006a0434087863b213500d6000808d0006008c0028091006a045402c8c2901a2042c16e80e50282053c0e48280806b00040a28005233e466412e91b480630004041800e805f008c02f402da98601fc2a4402b826e41ca014c02923ce1acc8f540298d6e1afc9044027890a011c0118096804b18443434023800e00140008065000606bc086804f040a003c0da80790042008c008836f06d600942bb817b03a500960008065040a0dbc26c8003000a0434007836b115e18440d781b5004600446bb80071bf2082c7d688c70c961af40404023800600140008065009e0434007807902a207bc0ee401f81ba2f12009c2a30d4d004600080fd018e05a445b94ae801b014469f400b833a37240b08c728007001c00580030026237c00f895902ba0004083813902960044032844b001a008c11880d32629008e0699320801b002c001801311be007c4ac800d02ba000408380110272052c032844b24ae034c982401f8002002c00981070272052c0018065089600660038032802300040058013020e04e40a5800300ca112c00680108027004c0d0800d0006019402f801184ea02ac00380108027000c00692570016011c032800500264ac49819469015d004e00c80010006004c07880c70192002c19d81a1000a007c98992c30162493200fc00100060034032800504624aec98a86bb04ba4a344a5956300110066001806500bd004e00280010016000c02381d50326042c0d08065000e017c019800300ca017c00080070c2200fc0d0800d24ae002c0ae85f72842272c0be81f0802309d4016400d8006002c0a0800d034e01c2006c001029d000e005800102020034001800e801b04e40749082801700340008005040a029400580110026076c8b680f1229a05ac062801f01723922008c00b00020814032805f014a01cc0d9948f0031002e00080a5040a0034002800b257645d498980f1229a05ac98b801f0d6a008a005c001040a0034005801101e205ac0124011a2f20a5c8b5400d80220032012c01f0162008a008c011000202940398065242500360068001047a001403a4023882a392200bc25d2625004606a8016801b035400680110046004c0ed9286804700049418299251d00460088016803346a414c91b4802301940008005293a51a2006c001001a22ec0068011052e4e9c9494017800204ca008c00d274e4a12006c0010149002e000800501da0a5c95340038002001408b8141032d000600081390052048c002800b00060984032814109f6513c4a0944880070004005800d01e6017c002850b0246000c08480310022185c0d981ad003200ac011823b237e005c903402381c24ad200cc011001600342858003000a006407093a125650066000800b001a03cc02f80030a1600140088617024606b4018810904760064837803d002e482200cc1230006002c006850b000a004430b823b000203cc02f81ad036600c408486b11ff246848f380178a4251dc0214011801a048c09080450015003600580030242048c002801f00ca) (q (ReplayFast.packedGroup 2 0x34001808b0002001c0a88005016a04bc0ee4005801600240008003000e03f40b48031000a043c08581550122072409b817310de272c006c43f0915002e004800702ba031c6ba8191284205aa003c00700390026003802300be00140008009021a043c04e800d00160e6c01f817d0355002e00580050002) (ReplayFast.packedGroup 1 0x2300be0024000800701fa05a4018800f001200040038003039204dc4378005017e002c07e81690062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37916 : (runProg 6 (evenMask 217) (s37916,get4 s37916 0) p37916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h72 h80 h84 h92 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s37916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,Z6480,(R u1 Z3 1)⟩,⟨(R u16 Z783 16),(R (R Z4625 u39 39) u103 103),(R (R Z7377 u108 108) u116 116),(R u16 Z783 16)⟩,⟨(R u128 (R u92 Z1639 92) 128),Z5223,(R u128 (R u92 Z1639 92) 128),(R u128 (R u92 Z1639 92) 128)⟩,⟨(R u49 Z2505 49),(R Z5734 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z139,Z4050,(R Z6680 u122 122),Z139⟩,⟨Z1111,Z4930,(R Z7576 u123 123),Z1111⟩,⟨Z1838,(R Z5309 u120 120),Z1838,Z1838⟩,⟨Z2778,(R (R Z5831 u39 39) u103 103),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z395 72),Z4210,(R Z6876 u123 123),(R u72 Z395 72)⟩,⟨Z1216,(R Z5025 u120 120),Z7772,Z1216⟩,⟨(R u109 Z2121 109),(R Z5517 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3181 u64 64),(R Z6074 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z545,(R Z4455 u120 120),(R Z7165 u123 123),Z545⟩,⟨(R u29 Z1477 29),(R Z5123 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),Z5624,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3458,(R Z6272 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,Z6552,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4649,(R Z7499 u123 123),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,(R Z5243 u120 120),Z1734,Z1734⟩,⟨(R u49 Z2523 49),(R (R Z5762 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4090 u39 39) u103 103),Z6759,(R u65 Z227 65)⟩,⟨Z1136,Z4964,(R Z7625 u123 123),Z1136⟩,⟨Z1924,Z5441,Z1924,Z1924⟩,⟨(R (R Z2834 u103 103) u120 120),Z5868,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z455,(R Z4238 u120 120),(R Z6976 u116 116),Z455⟩,⟨(R u93 Z1299 93),Z5046,(R (R Z7818 u108 108) u116 116),(R u93 Z1299 93)⟩,⟨Z2180,Z5541,Z2180,Z2180⟩,⟨(R u128 Z3293 128),Z6130,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z564,Z4515,(R Z7232 u116 116),Z564⟩,⟨(R u93 Z1497 93),Z5143,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z5658,Z2329,Z2329⟩,⟨Z3536,Z6366,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z6588,(R u65 Z62 65)⟩,⟨(R u20 Z942 20),Z4705,(R Z7529 u123 123),(R u20 Z942 20)⟩,⟨Z1765,Z5263,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z5788,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z285 72),Z4130,(R Z6812 u116 116),(R u72 Z285 72)⟩,⟨Z1167,Z4984,Z7663,Z1167⟩,⟨Z1950,(R (R Z5465 u39 39) u103 103),Z1950,Z1950⟩,⟨(R Z2861 u64 64),Z5992,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z497,(R (R Z4339 u39 39) u103 103),Z7064,Z497⟩,⟨Z1360,Z5067,Z1360,Z1360⟩,⟨Z2230,(R (R Z5564 u39 39) u103 103),Z2230,Z2230⟩,⟨Z3327,Z6178,Z3327,Z3327⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4550,(R Z7279 u116 116),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3617,Z6402,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R Z6637 u108 108),(R u1 Z99 1)⟩,⟨(R u20 Z1001 20),Z4912,(R (R Z7550 u108 108) u123 123),(R u20 Z1001 20)⟩,⟨Z1822,(R (R (R Z5288 u39 39) u103 103) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R Z5807 u120 120),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4167,Z6844,(R (R Z325 u8 8) u39 39)⟩,⟨Z1193,(R (R Z5004 u39 39) u103 103),Z7737,Z1193⟩,⟨Z2044,Z5489,Z2044,Z2044⟩,⟨Z3018,(R Z6024 u123 123),Z3018,Z3018⟩⟩,⟨⟨Z518,(R (R Z4392 u39 39) u103 103),(R Z7111 u108 108),Z518⟩,⟨(R u92 Z1440 92),Z5101,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2260,Z5593,Z2260,Z2260⟩,⟨Z3382,(R Z6212 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4591 u39 39) u103 103),Z7334,(R Z721 u80 80)⟩,⟨(R u29 Z1568 29),Z5186,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z5716,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3671,(R Z6438 u122 122),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,Z6533,(R u1 Z12 1)⟩,⟨(R u16 Z790 16),(R (R Z4631 u39 39) u103 103),(R Z7384 u116 116),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5228,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R Z5739 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4055,(R Z6696 u123 123),(R u72 Z172 72)⟩,⟨Z1119,Z4935,(R Z7598 u108 108),Z1119⟩,⟨Z1857,Z5421,Z1857,Z1857⟩,⟨(R Z2782 u120 120),(R Z5839 u120 120),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z402 72),Z4220,Z6909,(R u72 Z402 72)⟩,⟨(R u72 Z1235 72),(R (R Z5030 u39 39) u103 103),(R Z7782 u116 116),(R u72 Z1235 72)⟩,⟨Z2136,(R (R Z5524 u39 39) u103 103),Z2136,Z2136⟩,⟨(R Z3209 u122 122),Z6082,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z550,Z4470,Z7205,Z550⟩,⟨(R u93 Z1485 93),Z5129,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3470,(R Z6282 u122 122),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R Z6560 u122 122),(R u65 Z34 65)⟩,⟨(R u20 Z896 20),(R Z4658 u120 120),(R Z7505 u108 108),(R u20 Z896 20)⟩,⟨Z1751,Z5249,Z1751,Z1751⟩,⟨(R u49 Z2527 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z4095,Z6774,Z247⟩,⟨Z1140,Z4970,(R Z7646 u116 116),Z1140⟩,⟨Z1931,Z5449,Z1931,Z1931⟩,⟨(R (R Z2838 u103 103) u120 120),Z5956,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z4251,(R Z6995 u116 116),Z478⟩,⟨Z1316,(R Z5052 u120 120),(R Z7823 u108 108),Z1316⟩,⟨(R (R Z2186 u108 108) u122 122),Z5546,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6136,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z569,(R (R Z4522 u39 39) u103 103),Z7249,Z569⟩,⟨(R u29 Z1501 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),(R (R Z5664 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3564,(R Z6376 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R Z6606 u116 116),(R u65 Z66 65)⟩,⟨Z980,(R Z4715 u120 120),Z7534,Z980⟩,⟨Z1799,(R (R Z5269 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R (R (R Z5792 u39 39) u103 103) u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z289 72),Z4138,Z6819,(R u72 Z289 72)⟩,⟨Z1172,Z4989,(R (R Z7671 u108 108) u123 123),Z1172⟩,⟨Z1963,(R (R Z5473 u39 39) u103 103),Z1963,Z1963⟩,⟨(R Z2866 u64 64),(R Z6001 u108 108),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z501,Z4347,Z7086,Z501⟩,⟨(R Z1381 u28 28),Z5072,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z5568 u120 120),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3337,Z6186,Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4559 u39 39) u103 103),Z7310,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),(R Z5694 u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3632,Z6412,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R (R Z6648 u108 108) u123 123),(R u1 Z103 1)⟩,⟨Z1042,Z4916,(R (R Z7555 u116 116) u123 123),Z1042⟩,⟨Z1826,Z5293,Z1826,Z1826⟩,⟨Z2736,Z5816,Z2736,Z2736⟩⟩,⟨⟨(R u72 Z331 72),(R Z4175 u120 120),Z6851,(R u72 Z331 72)⟩,⟨Z1198,(R Z5008 u120 120),Z7744,Z1198⟩,⟨(R (R Z2053 u8 8) u39 39),Z5497,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z3024 u60 60),Z6046,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z528,(R Z4406 u120 120),Z7128,Z528⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5106,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R Z2267 u60 60),Z5601,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3390,(R Z6226 u123 123),Z3390,Z3390⟩⟩,⟨⟨Z741,Z4598,Z7338,Z741⟩,⟨(R u93 Z1582 93),Z5208,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u16 Z2442 16),Z5720,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3677,Z6454,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,Z6538,(R u65 Z21 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R (R (R Z4636 u39 39) u103 103) u120 120),Z7491,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5233,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z5745,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4071,(R Z6742 u116 116),(R u72 Z180 72)⟩,⟨Z1124,Z4954,Z7607,Z1124⟩,⟨(R (R Z1868 u108 108) u116 116),Z5426,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2786 u120 120),Z5845,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z406,Z4227,Z6949,Z406⟩,⟨(R u29 Z1255 29),(R (R Z5035 u39 39) u103 103),(R Z7789 u123 123),(R u29 Z1255 29)⟩,⟨Z2152,(R Z5528 u120 120),Z2152,Z2152⟩,⟨(R Z3232 u64 64),(R Z6092 u122 122),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z556,(R (R Z4484 u39 39) u103 103),(R Z7209 u116 116),Z556⟩,⟨(R u93 Z1489 93),Z5133,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z5645,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3501,Z6350,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,Z6572,(R u1 Z38 1)⟩,⟨Z928,(R Z4679 u120 120),(R Z7509 u122 122),Z928⟩,⟨Z1755,(R Z5254 u120 120),Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z5772,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4103,(R Z6799 u108 108),(R Z269 u8 8)⟩,⟨Z1145,Z4974,(R Z7653 u108 108),Z1145⟩,⟨Z1940,Z5455,Z1940,Z1940⟩,⟨Z2844,Z5966,Z2844,Z2844⟩⟩,⟨⟨Z485,Z4323,(R Z7013 u122 122),Z485⟩,⟨(R Z1330 u28 28),Z5059,(R (R Z7838 u116 116) u123 123),(R Z1330 u28 28)⟩,⟨Z2196,Z5554,Z2196,Z2196⟩,⟨Z3317,(R Z6146 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z576 16),Z4531,(R Z7259 u116 116),(R u16 Z576 16)⟩,⟨(R u29 Z1505 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z5674,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3575,(R Z6380 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3850,Z6616,(R u65 Z70 65)⟩,⟨(R Z986 u84 84),Z4731,(R Z7540 u116 116),(R Z986 u84 84)⟩,⟨(R Z1813 u103 103),Z5279,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2617 113),Z5797,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z293,Z4148,(R Z6823 u116 116),Z293⟩,⟨Z1179,(R (R Z4994 u39 39) u103 103),Z7678,Z1179⟩,⟨Z1972,(R Z5477 u120 120),Z1972,Z1972⟩,⟨Z2963,(R Z6008 u116 116),Z2963,Z2963⟩⟩,⟨⟨Z506,(R Z4355 u120 120),Z7090,Z506⟩,⟨(R Z1385 u28 28),Z5092,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2243,Z5575,Z2243,Z2243⟩,⟨Z3353,Z6196,Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4566,(R Z7314 u116 116),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5176,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z5700,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3639,Z6420,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R Z6660 u116 116),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z4922,Z7568,(R u93 Z1076 93)⟩,⟨Z1830,Z5298,Z1830,Z1830⟩,⟨Z2749,(R (R Z5821 u39 39) u103 103),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z380 72),Z4186,Z6858,(R u72 Z380 72)⟩,⟨(R u20 Z1202 20),Z5014,(R Z7754 u116 116),(R u20 Z1202 20)⟩,⟨(R u72 Z2069 72),Z5502,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6052,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z534,Z4427,(R Z7138 u108 108),Z534⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z5111 u120 120),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2299 45),Z5606,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3422,Z6248,Z3422,Z3422⟩⟩,⟨⟨(R Z771 u80 80),(R Z4607 u120 120),(R Z7356 u116 116),(R Z771 u80 80)⟩,⟨(R u93 Z1592 93),Z5213,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u128 Z2469 128),(R (R Z5725 u39 39) u103 103),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3707,Z6462,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z6544 u108 108),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4644 u39 39) u103 103),(R Z7495 u116 116),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R (R Z5239 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z5752,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z4080,Z6755,Z194⟩,⟨Z1132,Z4959,(R Z7618 u116 116),Z1132⟩,⟨(R u109 Z1905 109),Z5434,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,(R Z5853 u120 120),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z441 65),Z4232,(R Z6953 u116 116),(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),Z5040,(R Z7803 u116 116),(R u93 Z1286 93)⟩,⟨Z2159,Z5535,Z2159,Z2159⟩,⟨Z3237,Z6114,Z3237,Z3237⟩⟩,⟨⟨Z560,(R Z4498 u120 120),Z7219,Z560⟩,⟨(R u93 Z1493 93),Z5139,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z5654,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3528,Z6355,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z6578 u116 116),(R u1 Z42 1)⟩,⟨(R Z933 u84 84),(R Z4694 u120 120),(R Z7524 u108 108),(R Z933 u84 84)⟩,⟨Z1760,Z5259,Z1760,Z1760⟩,⟨Z2575,Z5781,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z277 72),Z4114,(R Z6803 u122 122),(R u72 Z277 72)⟩,⟨Z1154,Z4979,(R Z7658 u123 123),Z1154⟩,⟨Z1946,Z5459,Z1946,Z1946⟩,⟨Z2852,Z5980,Z2852,Z2852⟩⟩,⟨⟨Z491,Z4334,(R Z7029 u123 123),Z491⟩,⟨(R u92 Z1344 92),Z5063,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2209,(R (R Z5559 u39 39) u103 103),Z2209,Z2209⟩,⟨Z3323,Z6156,Z3323,Z3323⟩⟩,⟨⟨Z593,(R Z4538 u120 120),(R (R Z7272 u108 108) u116 116),Z593⟩,⟨(R u29 Z1509 29),(R Z5161 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),(R (R Z5680 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3596,(R Z6392 u122 122),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3857,(R (R Z6632 u108 108) u116 116),(R u1 Z89 1)⟩,⟨(R u20 Z993 20),Z4908,(R (R Z7546 u108 108) u116 116),(R u20 Z993 20)⟩,⟨Z1818,Z5284,Z1818,Z1818⟩,⟨(R u49 Z2682 49),Z5802,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z317,(R (R Z4160 u39 39) u103 103),Z6840,Z317⟩,⟨Z1184,Z5000,Z7733,Z1184⟩,⟨Z1976,(R (R Z5483 u39 39) u103 103),Z1976,Z1976⟩,⟨(R Z2970 u60 60),Z6016,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z510,Z4370,(R Z7100 u108 108),Z510⟩,⟨(R u92 Z1391 92),Z5096,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2251,Z5580,Z2251,Z2251⟩,⟨Z3373,Z6204,Z3373,Z3373⟩⟩,⟨⟨Z714,(R Z4573 u120 120),Z7320,Z714⟩,⟨(R u29 Z1564 29),Z5181,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),(R (R Z5709 u39 39) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3645,(R Z6428 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R (R Z6668 u116 116) u123 123),(R u65 Z127 65)⟩,⟨Z1091,Z4926,(R Z7572 u116 116),Z1091⟩,⟨Z1834,(R Z5303 u120 120),Z1834,Z1834⟩,⟨Z2756,(R (R Z5826 u39 39) u103 103),Z2756,Z2756⟩⟩,⟨⟨(R u72 Z386 72),Z4198,(R Z6865 u108 108),(R u72 Z386 72)⟩,⟨(R u20 Z1208 20),(R (R Z5021 u39 39) u103 103),(R Z7761 u123 123),(R u20 Z1208 20)⟩,⟨(R u45 Z2084 45),Z5510,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6066,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,Z4447,(R (R Z7152 u108 108) u116 116),Z541⟩,⟨(R u29 Z1472 29),Z5118,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),(R (R Z5617 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3451,Z6264,Z3451,Z3451⟩⟩,⟨⟨Z776,Z4619,(R Z7364 u116 116),Z776⟩,⟨Z1604,Z5217,Z1604,Z1604⟩,⟨(R u49 Z2491 49),(R (R Z5730 u39 39) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3718,(R Z6470 u116 116),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R Z6484 u122 122),(R u1 Z5 1)⟩,⟨(R u16 Z784 16),(R (R Z4627 u39 39) u103 103),(R Z7378 u108 108),(R u16 Z784 16)⟩,⟨(R u128 (R u92 Z1645 92) 128),Z5224,(R u128 (R u92 Z1645 92) 128),(R u128 (R u92 Z1645 92) 128)⟩,⟨(R u113 Z2506 113),Z5736,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z141,Z4051,(R Z6682 u123 123),Z141⟩,⟨Z1114,Z4931,Z7589,Z1114⟩,⟨Z1845,Z5312,Z1845,Z1845⟩,⟨Z2779,(R (R (R Z5833 u39 39) u103 103) u120 120),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z398 72),Z4211,Z6887,(R u72 Z398 72)⟩,⟨(R u20 Z1219 20),Z5027,(R (R Z7776 u108 108) u116 116),(R u20 Z1219 20)⟩,⟨(R u109 Z2122 109),Z5520,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3182 u64 64),(R Z6076 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z546,Z4462,Z7180,Z546⟩,⟨(R u29 Z1478 29),Z5125,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2313 109),(R (R Z5625 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,Z6274,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,Z6554,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4651,Z7502,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5245,Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R (R Z5763 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4091 u39 39) u103 103),Z6760,(R u65 Z232 65)⟩,⟨Z1137,Z4965,Z7643,Z1137⟩,⟨Z1925,Z5443,Z1925,Z1925⟩,⟨(R Z2835 u120 120),(R Z5871 u120 120),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z459,Z4246,Z6977,Z459⟩,⟨Z1304,(R Z5047 u120 120),(R (R Z7819 u108 108) u116 116),Z1304⟩,⟨(R (R Z2183 u108 108) u122 122),Z5542,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u128 Z3294 128),Z6131,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z565,Z4516,Z7233,Z565⟩,⟨(R u93 Z1498 93),(R Z5144 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),(R Z5659 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3538,Z6368,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R Z6592 u122 122),(R u65 Z63 65)⟩,⟨(R u20 Z944 20),Z4706,Z7531,(R u20 Z944 20)⟩,⟨(R Z1786 u39 39),(R Z5264 u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z5789 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z286 72),Z4132,Z6813,(R u72 Z286 72)⟩,⟨Z1169,Z4985,(R (R Z7667 u108 108) u116 116),Z1169⟩,⟨Z1954,Z5466,Z1954,Z1954⟩,⟨(R Z2862 u64 64),Z5994,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z498,(R (R Z4340 u39 39) u103 103),Z7082,Z498⟩,⟨Z1375,Z5068,Z1375,Z1375⟩,⟨Z2233,(R (R Z5565 u39 39) u103 103),Z2233,Z2233⟩,⟨Z3333,Z6180,Z3333,Z3333⟩⟩,⟨⟨Z618,Z4551,(R Z7285 u123 123),Z618⟩,⟨(R u93 Z1532 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3618,Z6403,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R Z6640 u108 108),(R u1 Z100 1)⟩,⟨(R u20 Z1002 20),(R (R Z4913 u39 39) u103 103),(R Z7552 u116 116),(R u20 Z1002 20)⟩,⟨Z1823,(R (R Z5290 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2719 113),Z5809,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z326 u39 39),Z4170,Z6848,(R Z326 u39 39)⟩,⟨Z1195,Z5005,(R Z7741 u108 108),Z1195⟩,⟨Z2047,(R Z5490 u120 120),Z2047,Z2047⟩,⟨(R Z3021 u60 60),Z6034,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z519,Z4396,(R Z7112 u116 116),Z519⟩,⟨(R u92 Z1442 92),Z5102,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R Z2263 u60 60),(R Z5594 u120 120),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3384,Z6214,Z3384,Z3384⟩⟩,⟨⟨Z722,(R (R Z4592 u39 39) u103 103),Z7335,Z722⟩,⟨(R u29 Z1569 29),(R Z5188 u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3672,(R Z6440 u122 122),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z6534,(R u1 Z18 1)⟩,⟨(R u16 Z793 16),(R (R Z4632 u39 39) u103 103),(R (R Z7386 u116 116) u123 123),(R u16 Z793 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5229,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z5741,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4056,Z6717,(R u72 Z174 72)⟩,⟨Z1120,Z4936,(R Z7599 u116 116),Z1120⟩,⟨(R (R Z1865 u108 108) u116 116),Z5422,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2783 u120 120),Z5841,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z4222 u39 39) u103 103),Z6918,(R (R u72 Z403 72) u80 80)⟩,⟨(R u72 Z1241 72),(R (R Z5031 u39 39) u103 103),(R Z7783 u116 116),(R u72 Z1241 72)⟩,⟨Z2138,Z5525,Z2138,Z2138⟩,⟨Z3211,Z6084,Z3211,Z3211⟩⟩,⟨⟨Z551,Z4478,Z7206,Z551⟩,⟨(R u93 Z1486 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R (R Z5630 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3471,(R Z6284 u122 122),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3793,(R Z6562 u123 123),Z35⟩,⟨Z900,(R Z4659 u120 120),(R Z7506 u116 116),Z900⟩,⟨Z1752,(R (R Z5250 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2528 49),Z5768,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z266,Z4096,Z6775,Z266⟩,⟨Z1142,(R (R Z4971 u39 39) u103 103),Z7647,Z1142⟩,⟨Z1934,Z5452,Z1934,Z1934⟩,⟨(R Z2839 u103 103),Z5958,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z479,Z4314,(R Z7003 u116 116),Z479⟩,⟨Z1327,(R Z5053 u120 120),(R (R Z7825 u108 108) u123 123),Z1327⟩,⟨(R Z2187 u122 122),(R (R Z5551 u39 39) u103 103),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6138,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4523 u39 39) u103 103),(R Z7251 u116 116),(R u16 Z570 16)⟩,⟨(R u29 Z1502 29),Z5150,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z5667,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3566,(R Z6377 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,(R Z6608 u116 116),(R u65 Z67 65)⟩,⟨(R Z983 u84 84),(R Z4718 u120 120),Z7535,(R Z983 u84 84)⟩,⟨Z1800,Z5271,Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R (R Z5794 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z290,Z4142,Z6820,Z290⟩,⟨Z1173,Z4990,(R Z7673 u116 116),Z1173⟩,⟨Z1967,Z5474,Z1967,Z1967⟩,⟨(R u49 Z2895 49),(R Z6002 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z502,Z4350,Z7087,Z502⟩,⟨(R Z1382 u28 28),Z5088,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5570,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3339,Z6188,Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4560 u39 39) u103 103),Z7311,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z5172,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2381,Z5696,Z2381,Z2381⟩,⟨Z3633,Z6414,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R Z6654 u116 116),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R Z4917 u120 120),(R Z7558 u122 122),(R u29 Z1044 29)⟩,⟨Z1827,(R Z5294 u120 120),Z1827,Z1827⟩,⟨Z2737,(R (R Z5817 u39 39) u103 103),Z2737,Z2737⟩⟩,⟨⟨(R u72 Z332 72),(R Z4176 u120 120),Z6852,(R u72 Z332 72)⟩,⟨Z1199,Z5010,(R (R Z7748 u108 108) u116 116),Z1199⟩,⟨(R (R Z2055 u8 8) u39 39),Z5498,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z3105,Z6047,Z3105,Z3105⟩⟩,⟨⟨Z531,Z4414,(R Z7130 u108 108),Z531⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5107 u39 39) u103 103),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R Z2268 u60 60),Z5602,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3412,Z6238,Z3412,Z3412⟩⟩,⟨⟨Z750,Z4599,Z7339,Z750⟩,⟨(R u93 Z1583 93),Z5209,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2448 16),(R Z5721 u120 120),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3689,Z6456,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z6540,(R u65 Z22 65)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z4641 u39 39) u103 103),Z7492,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5234,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z5746,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z182,Z4075,Z6748,Z182⟩,⟨Z1125,Z4955,(R (R Z7612 u108 108) u116 116),Z1125⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5427 u120 120),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2787,Z5846,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4228,Z6950,(R u1 Z408 1)⟩,⟨(R u29 Z1266 29),Z5036,(R (R Z7797 u108 108) u116 116),(R u29 Z1266 29)⟩,⟨Z2156,Z5531,Z2156,Z2156⟩,⟨(R Z3233 u64 64),(R Z6094 u123 123),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z557,Z4487,Z7210,Z557⟩,⟨(R u93 Z1490 93),Z5136,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R Z5648 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3505,Z6352,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R Z6573 u108 108),(R u1 Z39 1)⟩,⟨(R Z930 u84 84),(R Z4680 u120 120),(R Z7510 u123 123),(R Z930 u84 84)⟩,⟨Z1756,Z5256,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z5774,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4104,(R Z6800 u116 116),(R Z270 u8 8)⟩,⟨Z1146,(R Z4975 u120 120),(R Z7654 u116 116),Z1146⟩,⟨Z1941,(R (R Z5456 u39 39) u103 103),Z1941,Z1941⟩,⟨Z2846,Z5974,Z2846,Z2846⟩⟩,⟨⟨Z486,Z4326,(R (R Z7016 u108 108) u116 116),Z486⟩,⟨(R Z1333 u28 28),Z5060,(R Z7844 u123 123),(R Z1333 u28 28)⟩,⟨Z2197,(R Z5555 u120 120),Z2197,Z2197⟩,⟨Z3318,(R Z6148 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z578 16),Z4534,(R Z7265 u108 108),(R u16 Z578 16)⟩,⟨(R u29 Z1506 29),Z5158,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z5675,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3589,Z6382,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R Z6620 u122 122),(R u65 Z71 65)⟩,⟨Z988,Z4904,Z7542,Z988⟩,⟨(R Z1814 u103 103),Z5280,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2626 u116 116) u123 123),(R Z5798 u120 120),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z298,Z4156,Z6824,Z298⟩,⟨Z1180,Z4995,(R Z7679 u122 122),Z1180⟩,⟨Z1973,Z5480,Z1973,Z1973⟩,⟨Z2965,Z6010,Z2965,Z2965⟩⟩,⟨⟨Z507,Z4362,Z7091,Z507⟩,⟨Z1386,Z5093,Z1386,Z1386⟩,⟨Z2246,Z5576,Z2246,Z2246⟩,⟨Z3355,Z6198,Z3355,Z3355⟩⟩,⟨⟨Z671,Z4568,Z7315,Z671⟩,⟨(R u29 Z1555 29),Z5177,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z5701,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3641,(R Z6422 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R (R Z6662 u116 116) u122 122),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z4923,Z7569,(R u93 Z1077 93)⟩,⟨Z1831,(R Z5299 u120 120),Z1831,Z1831⟩,⟨Z2750,(R (R Z5822 u39 39) u103 103),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z382 72),Z4187,Z6859,(R u72 Z382 72)⟩,⟨Z1203,Z5015,(R Z7755 u116 116),Z1203⟩,⟨(R u72 Z2071 72),(R Z5504 u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6054,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z536,Z4435,(R Z7139 u116 116),Z536⟩,⟨(R u92 (R Z1460 u84 84) 92),Z5113,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u45 Z2300 45),Z5607,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3424,Z6254,Z3424,Z3424⟩⟩,⟨⟨(R Z772 u80 80),Z4614,Z7358,(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 Z2475 128),(R (R Z5726 u39 39) u103 103),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3708,Z6464,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R Z6546 u116 116),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4646 u39 39) u103 103),Z7496,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,Z5240,Z1723,Z1723⟩,⟨(R u113 Z2519 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4083,Z6756,(R u1 Z195 1)⟩,⟨Z1133,Z4960,(R Z7619 u116 116),Z1133⟩,⟨(R u109 Z1906 109),(R (R Z5435 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2810 u39 39),(R Z5858 u120 120),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z446 65),Z4234,Z6972,(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),Z5041,(R Z7804 u116 116),(R u93 Z1287 93)⟩,⟨Z2161,Z5536,Z2161,Z2161⟩,⟨(R u128 Z3246 128),Z6120,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z561,Z4506,(R Z7221 u116 116),Z561⟩,⟨(R u93 Z1494 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3530,Z6356,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3814,(R Z6580 u116 116),(R u1 Z44 1)⟩,⟨Z934,(R Z4696 u120 120),(R Z7525 u116 116),Z934⟩,⟨Z1761,(R (R Z5260 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z5782,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z4119,Z6806,Z281⟩,⟨Z1155,Z4980,(R Z7660 u108 108),Z1155⟩,⟨Z1947,(R Z5460 u120 120),Z1947,Z1947⟩,⟨Z2853,Z5982,Z2853,Z2853⟩⟩,⟨⟨Z492,Z4335,Z7054,Z492⟩,⟨(R u92 Z1345 92),Z5064,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2210,(R (R Z5560 u39 39) u103 103),Z2210,Z2210⟩,⟨Z3324,(R Z6158 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u92 Z594 92),(R Z4539 u120 120),(R Z7273 u108 108),(R u92 Z594 92)⟩,⟨(R u29 Z1510 29),Z5163,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3613,(R Z6394 u123 123),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R Z6633 u108 108),(R u1 Z90 1)⟩,⟨(R u20 Z995 20),Z4909,(R Z7547 u108 108),(R u20 Z995 20)⟩,⟨Z1819,(R (R Z5285 u39 39) u103 103),Z1819,Z1819⟩,⟨Z2705,(R Z5803 u120 120),Z2705,Z2705⟩⟩,⟨⟨(R Z321 u8 8),Z4164,(R Z6841 u108 108),(R Z321 u8 8)⟩,⟨Z1187,Z5001,(R Z7734 u108 108),Z1187⟩,⟨Z2030,(R (R (R Z5484 u39 39) u103 103) u120 120),Z2030,Z2030⟩,⟨(R Z2972 u60 60),(R Z6018 u122 122),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z511,Z4374,(R Z7101 u116 116),Z511⟩,⟨(R u92 Z1392 92),Z5097,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2253,(R Z5582 u120 120),Z2253,Z2253⟩,⟨Z3375,(R Z6206 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z718 u80 80),(R Z4576 u120 120),(R Z7326 u116 116),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),Z5182,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z5711,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3647,Z6430,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,Z6674,(R u65 Z128 65)⟩,⟨Z1095,Z4927,Z7573,Z1095⟩,⟨Z1835,Z5305,Z1835,Z1835⟩,⟨Z2757,(R (R Z5827 u39 39) u103 103),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z389 72),Z4202,(R Z6869 u116 116),(R u72 Z389 72)⟩,⟨Z1210,Z5022,(R Z7769 u108 108),Z1210⟩,⟨(R u109 Z2110 109),Z5512,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3158,Z6068,Z3158,Z3158⟩⟩,⟨⟨Z542,Z4450,(R Z7154 u108 108),Z542⟩,⟨(R u29 Z1473 29),(R (R Z5119 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),Z5620,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3452,(R Z6266 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4622 u39 39) u103 103),(R Z7370 u108 108),(R u16 Z778 16)⟩,⟨Z1606,(R Z5218 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2492 49),(R (R Z5731 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3719,(R Z6472 u116 116),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R Z6486 u123 123),(R u1 Z6 1)⟩,⟨(R u16 Z787 16),(R (R Z4628 u39 39) u103 103),(R Z7379 u108 108),(R u16 Z787 16)⟩,⟨(R u128 (R u92 Z1650 92) 128),Z5226,(R u128 (R u92 Z1650 92) 128),(R u128 (R u92 Z1650 92) 128)⟩,⟨(R u113 Z2507 113),Z5737,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u20 Z161 20),Z4052,(R Z6684 u123 123),(R u20 Z161 20)⟩,⟨Z1117,Z4932,(R Z7590 u108 108),Z1117⟩,⟨Z1848,Z5419,Z1848,Z1848⟩,⟨Z2780,(R (R (R Z5834 u39 39) u103 103) u120 120),Z2780,Z2780⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4212,Z6903,(R (R u72 Z400 72) u80 80)⟩,⟨Z1229,Z5028,(R Z7777 u108 108),Z1229⟩,⟨(R u109 Z2128 109),Z5521,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3183,(R Z6078 u116 116),Z3183,Z3183⟩⟩,⟨⟨Z547,Z4466,(R Z7181 u108 108),Z547⟩,⟨(R u29 Z1483 29),Z5126,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3465,Z6276,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,Z6556,(R u65 Z31 65)⟩,⟨Z883,Z4652,Z7503,Z883⟩,⟨Z1736,Z5246,Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4092 u39 39) u103 103),Z6765,(R u65 Z233 65)⟩,⟨Z1138,Z4967,Z7644,Z1138⟩,⟨Z1928,Z5445,Z1928,Z1928⟩,⟨(R (R Z2836 u103 103) u120 120),Z5922,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z471,Z4247,Z6992,Z471⟩,⟨Z1307,Z5049,(R (R (R Z7820 u108 108) u116 116) u122 122),Z1307⟩,⟨(R Z2184 u108 108),(R (R Z5543 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6132,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u16 Z566 16),Z4518,Z7234,(R u16 Z566 16)⟩,⟨(R u93 Z1499 93),Z5146,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z5661,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3540,Z6370,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R Z6596 u123 123),(R u65 Z64 65)⟩,⟨Z962,Z4707,(R Z7532 u108 108),Z962⟩,⟨(R Z1788 u39 39),Z5266,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),(R (R Z5790 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4134,Z6814,(R u72 Z287 72)⟩,⟨Z1170,Z4986,(R Z7668 u108 108),Z1170⟩,⟨Z1960,Z5468,Z1960,Z1960⟩,⟨(R Z2864 u64 64),Z5996,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z499,Z4343,Z7083,Z499⟩,⟨Z1376,(R Z5069 u120 120),Z1376,Z1376⟩,⟨(R (R Z2236 u108 108) u123 123),Z5566,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3334,Z6182,Z3334,Z3334⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4554,Z7307,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R (R (R Z5168 u39 39) u103 103) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z5688,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3619,Z6404,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R (R Z6642 u108 108) u122 122),(R u1 Z101 1)⟩,⟨(R u20 Z1005 20),Z4914,(R Z7553 u116 116),(R u20 Z1005 20)⟩,⟨Z1824,(R (R Z5291 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2720 113),Z5810,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4172,(R Z6849 u108 108),(R u72 Z328 72)⟩,⟨Z1196,Z5006,(R Z7742 u116 116),Z1196⟩,⟨(R Z2051 u39 39),Z5494,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z3022 u60 60),Z6038,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z522,Z4402,Z7113,Z522⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5103,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R Z2265 u60 60),Z5599,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3385,(R Z6222 u122 122),Z3385,Z3385⟩⟩,⟨⟨Z724,Z4595,(R Z7336 u108 108),Z724⟩,⟨(R u93 Z1580 93),(R Z5189 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),Z5718,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3674,(R Z6442 u123 123),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z6535,(R u65 Z19 65)⟩,⟨(R u16 Z796 16),(R (R (R Z4634 u39 39) u103 103) u120 120),(R Z7390 u123 123),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5230,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z5742,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,Z4062,Z6735,Z176⟩,⟨Z1121,Z4952,(R Z7605 u108 108),Z1121⟩,⟨(R Z1866 u108 108),(R (R Z5423 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2784 u120 120),Z5842,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (R Z4223 u39 39) u103 103),Z6946,(R (R u72 Z404 72) u80 80)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z5032 u39 39) u103 103) u120 120),(R (R Z7785 u116 116) u123 123),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2150,Z5526,Z2150,Z2150⟩,⟨Z3228,Z6088,Z3228,Z3228⟩⟩,⟨⟨Z554,Z4479,Z7207,Z554⟩,⟨(R u93 Z1487 93),Z5131,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3472,(R Z6286 u123 123),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R Z6564 u123 123),(R u1 Z36 1)⟩,⟨Z926,Z4667,Z7507,Z926⟩,⟨Z1753,Z5251,Z1753,Z1753⟩,⟨(R u49 Z2530 49),Z5769,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z4099,Z6794,Z267⟩,⟨Z1143,Z4972,Z7648,Z1143⟩,⟨Z1936,Z5453,Z1936,Z1936⟩,⟨Z2841,Z5962,Z2841,Z2841⟩⟩,⟨⟨Z481,Z4318,Z7004,Z481⟩,⟨(R Z1328 u28 28),Z5056,(R Z7833 u116 116),(R Z1328 u28 28)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5552,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6140,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4524 u39 39) u103 103),Z7253,(R u16 Z572 16)⟩,⟨(R u29 Z1503 29),Z5152,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2335 45),(R Z5668 u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3570,(R Z6378 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,Z6610,(R u65 Z68 65)⟩,⟨(R Z984 u84 84),(R Z4720 u120 120),(R Z7537 u123 123),(R Z984 u84 84)⟩,⟨Z1811,(R (R Z5277 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2613 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z4146,Z6821,Z291⟩,⟨Z1175,Z4991,(R Z7674 u116 116),Z1175⟩,⟨Z1969,Z5475,Z1969,Z1969⟩,⟨(R u113 Z2939 113),(R Z6004 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z503,Z4351,(R Z7088 u108 108),Z503⟩,⟨(R Z1383 u28 28),Z5090,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5571,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3351,Z6193,Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4561,Z7312,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1552,Z5173,Z1552,Z1552⟩,⟨Z2382,Z5697,Z2382,Z2382⟩,⟨Z3635,Z6416,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R Z6656 u116 116),(R u65 Z115 65)⟩,⟨(R u29 Z1057 29),Z4919,(R Z7559 u123 123),(R u29 Z1057 29)⟩,⟨Z1828,Z5296,Z1828,Z1828⟩,⟨Z2742,(R (R Z5818 u39 39) u103 103),Z2742,Z2742⟩⟩,⟨⟨(R u72 Z334 72),Z4182,(R Z6856 u108 108),(R u72 Z334 72)⟩,⟨Z1200,Z5011,(R Z7749 u108 108),Z1200⟩,⟨(R Z2056 u8 8),(R Z5499 u120 120),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6048,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z532,Z4418,(R Z7131 u116 116),Z532⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5109,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2297 45),Z5603,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3413,Z6242,Z3413,Z3413⟩⟩,⟨⟨Z767,Z4603,(R Z7341 u123 123),Z767⟩,⟨(R u93 Z1590 93),Z5210,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2453 16),Z5723,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3691,Z6458,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z6541 u108 108),(R u65 Z23 65)⟩,⟨(R u16 (R Z803 u8 8) 16),(R (R Z4642 u39 39) u103 103),Z7493,(R u16 (R Z803 u8 8) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5236,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5748 u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4078,Z6750,(R u72 Z185 72)⟩,⟨Z1128,Z4957,(R Z7613 u108 108),Z1128⟩,⟨(R (R Z1870 u108 108) u116 116),Z5429,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2791,(R Z5848 u120 120),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z434 65),Z4229,Z6951,(R u65 Z434 65)⟩,⟨(R u29 Z1267 29),Z5037,(R Z7798 u108 108),(R u29 Z1267 29)⟩,⟨Z2157,Z5533,Z2157,Z2157⟩,⟨(R Z3234 u64 64),Z6102,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z558,Z4494,(R Z7213 u123 123),Z558⟩,⟨(R u93 Z1491 93),Z5137,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R Z5649 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3506,Z6353,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R Z6574 u108 108),(R u1 Z40 1)⟩,⟨(R Z931 u84 84),Z4689,Z7522,(R Z931 u84 84)⟩,⟨Z1758,Z5257,Z1758,Z1758⟩,⟨(R u113 Z2558 113),(R Z5775 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4106 u120 120),Z6801,(R u72 Z275 72)⟩,⟨Z1147,Z4977,Z7655,Z1147⟩,⟨Z1943,Z5457,Z1943,Z1943⟩,⟨Z2847,Z5976,Z2847,Z2847⟩⟩,⟨⟨Z488,Z4327,(R Z7017 u108 108),Z488⟩,⟨(R u92 Z1335 92),Z5061,(R (R Z7846 u122 122) u123 123),(R u92 Z1335 92)⟩,⟨Z2198,Z5557,Z2198,Z2198⟩,⟨Z3319,Z6150,Z3319,Z3319⟩⟩,⟨⟨Z580,Z4535,(R Z7266 u116 116),Z580⟩,⟨(R u29 Z1507 29),Z5159,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),(R Z5676 u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3591,Z6384,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3855,(R Z6624 u123 123),Z87⟩,⟨(R u20 Z990 20),Z4906,(R Z7543 u122 122),(R u20 Z990 20)⟩,⟨Z1815,(R Z5281 u120 120),Z1815,Z1815⟩,⟨(R u20 Z2647 20),Z5800,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z300,(R (R Z4158 u39 39) u103 103),Z6825,Z300⟩,⟨Z1181,Z4997,(R Z7680 u123 123),Z1181⟩,⟨Z1974,(R (R Z5481 u39 39) u103 103),Z1974,Z1974⟩,⟨(R Z2967 u60 60),Z6012,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z508,Z4366,(R Z7093 u123 123),Z508⟩,⟨(R u92 Z1388 92),(R (R Z5094 u39 39) u103 103),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2247,(R Z5577 u120 120),Z2247,Z2247⟩,⟨Z3359,Z6200,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z682 16),Z4570,Z7316,(R u16 Z682 16)⟩,⟨(R u29 Z1556 29),Z5178,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R Z5704 u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3642,(R Z6424 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R (R Z6664 u116 116) u122 122),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z4924,Z7570,(R u93 Z1082 93)⟩,⟨Z1832,Z5301,Z1832,Z1832⟩,⟨Z2752,(R (R Z5823 u39 39) u103 103),Z2752,Z2752⟩⟩,⟨⟨(R u72 Z383 72),Z4194,(R (R Z6863 u108 108) u116 116),(R u72 Z383 72)⟩,⟨Z1205,Z5016,(R (R Z7757 u116 116) u123 123),Z1205⟩,⟨(R u72 Z2074 72),(R Z5505 u120 120),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6056,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z537,(R (R Z4438 u39 39) u103 103),(R Z7145 u108 108),Z537⟩,⟨(R u29 Z1470 29),Z5114,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),(R (R Z5609 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3427,Z6256,Z3427,Z3427⟩⟩,⟨⟨(R Z773 u80 80),Z4615,Z7362,(R Z773 u80 80)⟩,⟨(R u93 Z1594 93),Z5215,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5727 u39 39) u103 103),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3710,(R Z6466 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z6548 u116 116),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4647 u39 39) u103 103),Z7497,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,Z5241,Z1730,Z1730⟩,⟨(R u113 Z2521 113),Z5754,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4087,(R Z6757 u108 108),(R u65 Z221 65)⟩,⟨Z1134,Z4961,(R (R Z7620 u116 116) u122 122),Z1134⟩,⟨(R u109 Z1917 109),Z5438,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2828,(R Z5864 u120 120),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),Z4235,Z6973,(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),(R Z5043 u120 120),Z7808,(R u93 Z1292 93)⟩,⟨Z2162,Z5537,Z2162,Z2162⟩,⟨(R Z3263 u123 123),Z6122,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z562,Z4507,Z7222,Z562⟩,⟨(R u93 Z1495 93),Z5141,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z5656,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3531,Z6362,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,Z6582,(R u1 Z45 1)⟩,⟨Z936,Z4702,Z7527,Z936⟩,⟨Z1762,Z5261,Z1762,Z1762⟩,⟨(R u49 Z2577 49),(R Z5784 u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,Z4122,Z6810,Z282⟩,⟨Z1158,Z4982,(R Z7661 u116 116),Z1158⟩,⟨Z1948,Z5462,Z1948,Z1948⟩,⟨Z2856,Z5984,Z2856,Z2856⟩⟩,⟨⟨Z495,Z4336,Z7055,Z495⟩,⟨(R u92 Z1347 92),(R (R Z5065 u39 39) u103 103),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2211,(R (R Z5561 u39 39) u103 103),Z2211,Z2211⟩,⟨Z3325,(R Z6160 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u92 Z599 92),Z4546,(R Z7274 u108 108),(R u92 Z599 92)⟩,⟨(R u93 Z1528 93),Z5164,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3614,(R Z6396 u123 123),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R Z6634 u108 108),(R u1 Z91 1)⟩,⟨(R u20 Z996 20),Z4910,(R Z7548 u108 108),(R u20 Z996 20)⟩,⟨Z1820,(R (R Z5286 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2708 113),Z5805,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4165,(R Z6842 u116 116),(R (R Z322 u8 8) u39 39)⟩,⟨Z1190,Z5002,(R Z7735 u116 116),Z1190⟩,⟨Z2041,(R (R Z5486 u39 39) u103 103),Z2041,Z2041⟩,⟨Z3011,(R Z6020 u122 122),Z3011,Z3011⟩⟩,⟨⟨Z512,Z4378,Z7108,Z512⟩,⟨(R u92 Z1394 92),(R Z5098 u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2255,(R Z5583 u120 120),Z2255,Z2255⟩,⟨Z3376,(R Z6208 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z719 u80 80),Z4587,Z7327,(R Z719 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5183 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z5712,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3649,Z6432,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,Z6676,(R u65 Z129 65)⟩,⟨Z1107,Z4928,Z7574,Z1107⟩,⟨Z1836,Z5306,Z1836,Z1836⟩,⟨Z2769,(R (R (R Z5828 u39 39) u103 103) u120 120),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z391 72),Z4203,(R Z6870 u116 116),(R u72 Z391 72)⟩,⟨(R u20 Z1212 20),Z5023,(R Z7770 u116 116),(R u20 Z1212 20)⟩,⟨(R u109 Z2115 109),(R (R Z5513 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3176,Z6070,Z3176,Z3176⟩⟩,⟨⟨Z543,Z4451,(R Z7158 u116 116),Z543⟩,⟨(R u29 Z1474 29),Z5121,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R Z5621 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3454,(R Z6268 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4623 u39 39) u103 103),(R Z7371 u116 116),(R u16 Z780 16)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5220,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2496 49),Z5732,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3722,Z6474,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3730,(R Z6488 u123 123),(R u1 Z11 1)⟩,⟨(R u16 Z789 16),(R (R Z4630 u39 39) u103 103),(R Z7383 u116 116),(R u16 Z789 16)⟩,⟨Z1659,(R (R Z5227 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2508 113),Z5738,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z163 u8 8),Z4054,(R Z6692 u122 122),(R Z163 u8 8)⟩,⟨Z1118,(R Z4933 u120 120),(R Z7591 u116 116),Z1118⟩,⟨Z1851,Z5420,Z1851,Z1851⟩,⟨(R Z2781 u120 120),(R (R Z5837 u39 39) u103 103),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4219,Z6905,(R (R u72 Z401 72) u80 80)⟩,⟨(R u72 Z1230 72),(R (R Z5029 u39 39) u103 103),(R Z7778 u108 108),(R u72 Z1230 72)⟩,⟨Z2133,Z5523,Z2133,Z2133⟩,⟨(R u128 Z3198 128),(R Z6080 u116 116),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z548,Z4467,Z7203,Z548⟩,⟨(R u93 Z1484 93),Z5127,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3469,Z6278,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R Z6558 u122 122),(R u65 Z32 65)⟩,⟨(R u20 Z894 20),Z4655,Z7504,(R u20 Z894 20)⟩,⟨Z1749,Z5247,Z1749,Z1749⟩,⟨(R u49 Z2526 49),(R (R Z5766 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z4094,(R Z6772 u108 108),Z244⟩,⟨Z1139,Z4968,(R Z7645 u108 108),Z1139⟩,⟨Z1930,(R (R Z5446 u39 39) u103 103),Z1930,Z1930⟩,⟨(R (R Z2837 u103 103) u120 120),Z5954,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z475,Z4250,(R Z6994 u108 108),Z475⟩,⟨Z1315,Z5050,(R (R (R Z7821 u108 108) u116 116) u123 123),Z1315⟩,⟨(R (R Z2185 u108 108) u122 122),Z5545,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6134,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z567,Z4519,Z7248,Z567⟩,⟨Z1500,Z5147,Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z5662,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3563,(R Z6374 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R Z6604 u108 108),(R u65 Z65 65)⟩,⟨Z979,(R Z4714 u120 120),(R Z7533 u116 116),Z979⟩,⟨Z1789,Z5267,Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R (R Z5791 u39 39) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4136,(R Z6815 u122 122),(R u72 Z288 72)⟩,⟨Z1171,(R Z4987 u120 120),(R Z7669 u108 108),Z1171⟩,⟨Z1962,(R Z5469 u120 120),Z1962,Z1962⟩,⟨(R Z2865 u64 64),Z6000,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z500,Z4345,Z7085,Z500⟩,⟨Z1380,Z5071,Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z5567,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3335,Z6184,Z3335,Z3335⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4556,Z7308,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z5693,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3620,Z6410,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R (R Z6644 u108 108) u122 122),(R u1 Z102 1)⟩,⟨(R u20 Z1008 20),Z4915,(R (R Z7554 u116 116) u122 122),(R u20 Z1008 20)⟩,⟨Z1825,Z5292,Z1825,Z1825⟩,⟨Z2734,(R Z5813 u120 120),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z329 72),(R Z4174 u120 120),(R Z6850 u116 116),(R u72 Z329 72)⟩,⟨Z1197,Z5007,Z7743,Z1197⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5495 u120 120),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z3023 u60 60),Z6045,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z524,Z4403,Z7114,Z524⟩,⟨(R u92 Z1445 92),Z5104,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2266 u60 60),(R (R Z5600 u39 39) u103 103),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3386,(R Z6224 u122 122),Z3386,Z3386⟩⟩,⟨⟨(R u16 Z729 16),Z4596,(R Z7337 u116 116),(R u16 Z729 16)⟩,⟨(R u93 Z1581 93),Z5192,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z5719,Z2435,Z2435⟩,⟨Z3675,(R Z6444 u123 123),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,Z6536,(R u65 Z20 65)⟩,⟨(R u16 (R Z798 u8 8) 16),(R (R (R Z4635 u39 39) u103 103) u120 120),Z7489,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5231 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5743 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4063,Z6736,(R u72 Z178 72)⟩,⟨Z1122,Z4953,(R Z7606 u116 116),Z1122⟩,⟨(R Z1867 u116 116),Z5425,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2785,(R Z5843 u120 120),Z2785,Z2785⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R (R Z4224 u39 39) u103 103),Z6947,(R (R u72 Z405 72) u80 80)⟩,⟨Z1254,(R (R Z5034 u39 39) u103 103),Z7787,Z1254⟩,⟨Z2151,Z5527,Z2151,Z2151⟩,⟨Z3229,(R Z6090 u122 122),Z3229,Z3229⟩⟩,⟨⟨Z555,(R (R Z4483 u39 39) u103 103),(R Z7208 u108 108),Z555⟩,⟨(R u93 Z1488 93),Z5132,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z5633,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,(R Z6288 u123 123),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,Z6570,(R u1 Z37 1)⟩,⟨Z927,Z4671,Z7508,Z927⟩,⟨Z1754,Z5253,Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R Z5770 u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z268 u8 8),Z4102,Z6798,(R Z268 u8 8)⟩,⟨Z1144,Z4973,Z7652,Z1144⟩,⟨Z1937,Z5454,Z1937,Z1937⟩,⟨Z2843,Z5964,Z2843,Z2843⟩⟩,⟨⟨Z483,Z4319,(R Z7009 u108 108),Z483⟩,⟨(R Z1329 u28 28),Z5058,(R (R Z7835 u116 116) u123 123),(R Z1329 u28 28)⟩,⟨Z2189,Z5553,Z2189,Z2189⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z6142 u108 108),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z574,Z4527,(R Z7258 u108 108),Z574⟩,⟨(R u29 Z1504 29),(R Z5153 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2336 45),(R (R Z5672 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3572,(R Z6379 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,Z6612,(R u65 Z69 65)⟩,⟨(R Z985 u84 84),Z4730,(R Z7539 u108 108),(R Z985 u84 84)⟩,⟨(R Z1812 u103 103),Z5278,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),Z5796,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z4147,(R Z6822 u108 108),Z292⟩,⟨Z1177,Z4993,(R (R Z7675 u116 116) u122 122),Z1177⟩,⟨Z1971,Z5476,Z1971,Z1971⟩,⟨(R (R Z2942 u122 122) u123 123),(R Z6006 u116 116),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z504,(R Z4354 u120 120),(R Z7089 u116 116),Z504⟩,⟨(R Z1384 u28 28),Z5091,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2241 u123 123),(R Z5573 u120 120),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3352,Z6194,Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4564,(R Z7313 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R Z5174 u120 120),Z1553,Z1553⟩,⟨(R u45 Z2383 45),(R Z5698 u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3637,Z6418,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R Z6658 u116 116),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z4920,(R Z7562 u123 123),(R u93 Z1070 93)⟩,⟨Z1829,Z5297,Z1829,Z1829⟩,⟨Z2748,(R (R (R Z5819 u39 39) u103 103) u120 120),Z2748,Z2748⟩⟩,⟨⟨(R Z352 u103 103),Z4183,(R Z6857 u116 116),(R Z352 u103 103)⟩,⟨Z1201,(R (R Z5013 u39 39) u103 103),(R Z7750 u108 108),Z1201⟩,⟨Z2067,Z5501,Z2067,Z2067⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6050,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z533,Z4426,Z7137,Z533⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5110,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2298 45),(R Z5604 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3417,Z6246,Z3417,Z3417⟩⟩,⟨⟨Z770,(R Z4606 u120 120),Z7353,Z770⟩,⟨(R u93 Z1591 93),Z5211,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2456 u64 64),Z5724,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3696,Z6460,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R Z6542 u108 108),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4643 u39 39) u103 103),(R Z7494 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5238,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5749 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4079,Z6751,(R Z191 u84 84)⟩,⟨Z1131,(R (R Z4958 u39 39) u103 103),(R Z7614 u108 108),Z1131⟩,⟨(R u45 Z1879 45),Z5432,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2794,Z5852,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z440 65),Z4231,(R Z6952 u108 108),(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),(R Z5038 u120 120),(R Z7799 u108 108),(R u93 Z1281 93)⟩,⟨Z2158,(R (R Z5534 u39 39) u103 103),Z2158,Z2158⟩,⟨(R Z3235 u64 64),Z6106,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z559,Z4495,Z7215,Z559⟩,⟨(R u93 Z1492 93),Z5138,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z5653,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3527,Z6354,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R Z6576 u108 108),(R u1 Z41 1)⟩,⟨(R Z932 u84 84),Z4691,Z7523,(R Z932 u84 84)⟩,⟨Z1759,Z5258,Z1759,Z1759⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z5779 u120 120),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4107 u120 120),Z6802,(R u72 Z276 72)⟩,⟨Z1148,Z4978,Z7656,Z1148⟩,⟨Z1945,Z5458,Z1945,Z1945⟩,⟨Z2850,Z5978,Z2850,Z2850⟩⟩,⟨⟨Z489,Z4332,Z7027,Z489⟩,⟨(R u92 Z1336 92),Z5062,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2199,Z5558,Z2199,Z2199⟩,⟨Z3320,Z6154,Z3320,Z3320⟩⟩,⟨⟨(R u16 Z583 16),Z4536,Z7268,(R u16 Z583 16)⟩,⟨(R u29 Z1508 29),Z5160,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z5679,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3595,Z6386,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3856,(R (R Z6630 u108 108) u116 116),Z88⟩,⟨(R u20 Z992 20),Z4907,(R Z7544 u123 123),(R u20 Z992 20)⟩,⟨(R Z1817 u103 103),Z5283,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2649 u60 60),Z5801,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z314,(R (R Z4159 u39 39) u103 103),Z6839,Z314⟩,⟨Z1182,(R Z4998 u120 120),(R Z7682 u122 122),Z1182⟩,⟨Z1975,(R (R Z5482 u39 39) u103 103),Z1975,Z1975⟩,⟨(R Z2969 u60 60),Z6014,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z509,Z4367,Z7095,Z509⟩,⟨(R u92 Z1389 92),Z5095,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2249,Z5579,Z2249,Z2249⟩,⟨Z3372,Z6202,Z3372,Z3372⟩⟩,⟨⟨Z696,Z4572,(R Z7318 u123 123),Z696⟩,⟨(R u29 Z1557 29),(R Z5179 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),Z5707,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3644,(R Z6426 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R (R Z6666 u116 116) u123 123),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z4925,(R Z7571 u108 108),(R u93 Z1083 93)⟩,⟨Z1833,Z5302,Z1833,Z1833⟩,⟨Z2754,(R (R (R Z5824 u39 39) u103 103) u120 120),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z385 72),Z4195,(R Z6864 u108 108),(R u72 Z385 72)⟩,⟨(R u20 Z1206 20),(R Z5017 u120 120),Z7759,(R u20 Z1206 20)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5508,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6062,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z539,(R (R Z4439 u39 39) u103 103),(R Z7146 u116 116),Z539⟩,⟨(R u29 Z1471 29),Z5116,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),Z5612,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3430,Z6258,Z3430,Z3430⟩⟩,⟨⟨(R Z774 u80 80),Z4618,(R Z7363 u108 108),(R Z774 u80 80)⟩,⟨(R u93 Z1595 93),Z5216,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z5728 u39 39) u103 103) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3716,(R Z6468 u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,Z6550,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4648 u39 39) u103 103),(R Z7498 u122 122),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,Z5242,Z1733,Z1733⟩,⟨Z2522,(R Z5757 u120 120),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z4088,(R Z6758 u116 116),(R u65 Z226 65)⟩,⟨Z1135,(R Z4962 u120 120),Z7623,Z1135⟩,⟨(R Z1920 u103 103),(R Z5439 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2831,(R Z5865 u120 120),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z452 65),Z4236,(R Z6975 u108 108),(R u65 Z452 65)⟩,⟨(R u93 Z1293 93),Z5045,(R Z7810 u123 123),(R u93 Z1293 93)⟩,⟨Z2171,(R Z5538 u120 120),Z2171,Z2171⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6124,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z563,Z4510,Z7230,Z563⟩,⟨(R u93 Z1496 93),Z5142,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z5657,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3533,Z6364,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z61,Z3818,Z6584,Z61⟩,⟨(R u20 Z941 20),Z4703,(R Z7528 u122 122),(R u20 Z941 20)⟩,⟨Z1763,Z5262,Z1763,Z1763⟩,⟨(R u49 Z2578 49),(R Z5785 u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z284 72),Z4124,(R Z6811 u108 108),(R u72 Z284 72)⟩,⟨Z1160,(R (R Z4983 u39 39) u103 103),Z7662,Z1160⟩,⟨Z1949,Z5463,Z1949,Z1949⟩,⟨Z2859,Z5990,Z2859,Z2859⟩⟩,⟨⟨Z496,(R (R Z4338 u39 39) u103 103),Z7056,Z496⟩,⟨(R Z1358 u122 122),Z5066,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2212,(R (R (R Z5562 u39 39) u103 103) u120 120),Z2212,Z2212⟩,⟨Z3326,Z6170,Z3326,Z3326⟩⟩,⟨⟨(R u92 Z605 92),Z4547,(R Z7278 u116 116),(R u92 Z605 92)⟩,⟨(R u93 Z1529 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3615,Z6401,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R Z6636 u108 108),(R u1 Z92 1)⟩,⟨(R u20 Z999 20),Z4911,(R (R Z7549 u108 108) u122 122),(R u20 Z999 20)⟩,⟨Z1821,(R (R Z5287 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2713 113),Z5806,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4166,Z6843,(R (R Z323 u8 8) u39 39)⟩,⟨Z1192,Z5003,Z7736,Z1192⟩,⟨Z2042,(R (R Z5487 u39 39) u103 103),Z2042,Z2042⟩,⟨Z3012,(R Z6022 u123 123),Z3012,Z3012⟩⟩,⟨⟨Z513,(R (R Z4390 u39 39) u103 103),Z7109,Z513⟩,⟨(R Z1412 u123 123),Z5100,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2257,Z5586,Z2257,Z2257⟩,⟨Z3380,(R Z6210 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4590 u39 39) u103 103),Z7328,(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),Z5185,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),(R Z5713 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3651,Z6436,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3958 u120 120),(R Z6678 u122 122),(R u65 Z130 65)⟩,⟨Z1108,(R (R Z4929 u39 39) u103 103),(R Z7575 u122 122),Z1108⟩,⟨Z1837,(R Z5308 u120 120),Z1837,Z1837⟩,⟨Z2770,(R (R Z5830 u39 39) u103 103),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z392 72),Z4207,(R (R Z6871 u116 116) u122 122),(R u72 Z392 72)⟩,⟨(R u20 Z1214 20),Z5024,Z7771,(R u20 Z1214 20)⟩,⟨(R u109 Z2116 109),Z5516,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3180 u64 64),Z6072,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z544,(R Z4454 u120 120),(R Z7159 u116 116),Z544⟩,⟨(R u29 Z1475 29),Z5122,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2309 45),Z5623,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3456,(R Z6270 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4624 u39 39) u103 103),Z7373,(R u16 Z781 16)⟩,⟨(R u92 Z1637 92),Z5221,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2502 49),Z5733,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3725,Z6476,Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37916 ok37916)
